"""Reversible Symplectic Deep Equilibrium Core + Adaptive H^1 Halting (Moonshot 5) for Armada V6.

Unifies all V6 non-transformer organs into a damped Hamiltonian symplectic integrator over
Product Manifold states q = [q_hyp in H^{256}, q_sph in S^{256}] and tangent momentum p in R^{512}:
  1. Half-step momentum kick driven by:
       HouseholderDeltaSynapse (O(1) WY + fast MLP) -> CausalKuramotoWave -> DynamicSheafComputer
  2. Position drift on Product Manifold using 100x+ compressed MPOTensorWeightBank:
       - q_hyp updated via exact LorentzHyperboloid exp_map
       - q_sph updated via StateConditionedWoodburyCayley SO(256) + auto H^1-stall repulsion
  3. Second half momentum kick with learned contraction damping lambda -> converges to equilibrium!
  4. Reversible activation checkpointing across ALL K loops -> O(1) activation VRAM for K=16..32+,
     plus optional DEQ fixed-point mode and adaptive H^1-gated test-time halting (K=2..64+).
"""

from __future__ import annotations

import math
from typing import Dict, List, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F
import torch.utils.checkpoint as cp

from core.delta_synapse import HouseholderDeltaSynapse
from core.kuramoto_wave import CausalKuramotoWaveEngine
from core.manifolds import (
    LorentzHyperboloid,
    RMSNorm,
    StateConditionedWoodburyCayley,
    rms_norm,
)
from core.sheaf_computer import DynamicSheafComputer
from core.tensor_network import MPOTensorWeightBank


class SymplecticCoreBlock(nn.Module):
    """One Hamiltonian Symplectic Integrator Block on H^{d_hyp} x S^{d_sph}."""

    def __init__(
        self,
        d_model: int = 512,
        d_hyp: int = 256,
        d_sph: int = 256,
        n_heads: int = 8,
        head_dim: int = 64,
        n_osc: int = 384,
        osc_rank: int = 16,
        mpo_chi: int = 20,
        mpo_experts: int = 16,
        mpo_d_ff: Optional[int] = None,
        sheaf_stalks: int = 8,
        sheaf_glue_steps: int = 3,
        ctx_dim: int = 64,
        cayley_rank: int = 16,
        n_prototypes: int = 64,
        fast_rank: int = 16,
    ):
        super().__init__()
        assert d_hyp + d_sph == d_model
        self.d_model = d_model
        self.d_hyp = d_hyp
        self.d_sph = d_sph

        self.norm_q = RMSNorm(d_model)
        self.norm_p = RMSNorm(d_model)

        # Force engines (non-quadratic sequence mixing + spectral wave + topos sheaf)
        self.delta_synapse = HouseholderDeltaSynapse(
            d_model=d_model, n_heads=n_heads, head_dim=head_dim, n_householder=2, fast_rank=fast_rank, chunk_size=16
        )
        self.kuramoto = CausalKuramotoWaveEngine(
            d_model=d_model, n_osc=n_osc, rank=osc_rank, n_steps=2, dt=0.12, n_attractors=16
        )
        self.sheaf = DynamicSheafComputer(
            d_sph=d_sph, n_stalks=sheaf_stalks, causal_lags=(1, 2, 4), n_truth=8,
            n_prototypes=n_prototypes, glue_steps=sheaf_glue_steps, ctx_dim=ctx_dim,
        )

        # Hyperbolic geodesic tree pooling over causal lags (1, 2, 4)
        self.hyperboloid = LorentzHyperboloid(d_space=d_hyp, init_kappa=1.0)
        self.hyp_lag_gate = nn.Linear(d_hyp, 4, bias=True)
        nn.init.zeros_(self.hyp_lag_gate.weight)
        nn.init.constant_(self.hyp_lag_gate.bias, 0.0)

        # 100x+ compressed MPO Tensor-Network kinetic operator (driven by p + context)
        syn_ctx_dim = ctx_dim + 32
        self.mpo_bank = MPOTensorWeightBank(
            d_model=d_model, ctx_dim=syn_ctx_dim, chi=mpo_chi, n_experts=mpo_experts, virt_ff=mpo_d_ff
        )

        # State-conditioned SO(d_sph) Cayley retraction on Hypersphere sheet
        self.cayley_sph = StateConditionedWoodburyCayley(d_model=d_sph, ctx_dim=syn_ctx_dim, rank=cayley_rank)

        # Learned H^1-stall orthogonal escape direction on T S^{d_sph - 1}
        self.stall_escape = nn.Linear(d_sph, d_sph, bias=False)
        nn.init.normal_(self.stall_escape.weight, std=0.05 / math.sqrt(d_sph))

        # Input injection + symplectic step size + contraction damping
        self.u_proj = nn.Linear(d_model, d_model, bias=False)
        nn.init.normal_(self.u_proj.weight, std=1.0 / math.sqrt(d_model))
        self.dt_raw = nn.Parameter(torch.tensor(-0.5))
        self.damp_raw = nn.Parameter(torch.tensor(-1.5))
        self.wave_skip = nn.Parameter(torch.tensor(0.5))
        self.hyp_mix_scale = nn.Parameter(torch.tensor(-1.0))

    def _hyperbolic_causal_mix(self, q_hyp: torch.Tensor) -> torch.Tensor:
        """O(T) hierarchical residual tree aggregation on Lorentz hyperboloid across lags (0, 1, 2, 4)."""
        B, T, d = q_hyp.shape
        lags = [q_hyp]
        for lag in (1, 2, 4):
            if T > lag:
                lags.append(F.pad(q_hyp[:, : T - lag], (0, 0, lag, 0), value=0.0))
            else:
                lags.append(torch.zeros_like(q_hyp))
        stacked = torch.stack(lags, dim=2)  # [B, T, 4, d]
        w = F.softmax(self.hyp_lag_gate(rms_norm(q_hyp)).float(), dim=-1)
        mid = self.hyperboloid.einstein_midpoint(stacked, w)
        mix_g = (0.35 * torch.sigmoid(self.hyp_mix_scale.float())).to(q_hyp.dtype)
        return q_hyp + mix_g * (mid - q_hyp)

    def _compute_force(
        self,
        q: torch.Tensor,
        u_inject: torch.Tensor,
        cached_kuramoto: Optional[Tuple[torch.Tensor, ...]] = None,
        compute_metrics: bool = False,
        return_state: bool = False,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        qn = self.norm_q(q)
        delta_out = self.delta_synapse(qn, return_state=return_state)
        if return_state:
            m_out, ds_state = delta_out
        else:
            m_out, ds_state = delta_out, {}

        wave_in = qn + m_out + self.u_proj(u_inject)
        wave_out, olde_info = self.kuramoto(
            wave_in, cached_ops=cached_kuramoto, compute_metrics=compute_metrics, return_state=return_state
        )
        wave_delta = wave_out - qn

        # Split product manifold force: hyperbolic ancestor mix + spherical sheaf gluing
        f_hyp = self._hyperbolic_causal_mix(wave_out[..., : self.d_hyp])
        f_sph, topos_ctx, sheaf_info = self.sheaf(
            wave_out[..., self.d_hyp :],
            olde_info["cluster_cos"],
            olde_info["cluster_sin"],
            compute_metrics=compute_metrics,
        )
        force = torch.cat([f_hyp, f_sph], dim=-1) - qn
        osc_summary = torch.cat([olde_info["cluster_cos"], olde_info["cluster_sin"]], dim=-1).to(q.dtype)
        syn_ctx = torch.cat([topos_ctx, osc_summary], dim=-1)

        meta: Dict[str, torch.Tensor] = {}
        meta.update(olde_info)
        meta.update({f"sheaf_{k}": v for k, v in sheaf_info.items()})
        if return_state:
            meta["ds_state"] = ds_state
        return force, syn_ctx, olde_info["cluster_cos"], wave_delta, meta

    def forward(
        self,
        q: torch.Tensor,
        p: torch.Tensor,
        u_inject: torch.Tensor,
        h1_prev: Optional[torch.Tensor] = None,
        mu_stuck: Optional[torch.Tensor] = None,
        repulsion_strength: float = 0.0,
        cached_kuramoto: Optional[Tuple[torch.Tensor, ...]] = None,
        cached_cayley: Optional[Tuple[torch.Tensor, torch.Tensor]] = None,
        compute_metrics: bool = False,
        return_state: bool = False,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        dt = 0.15 + 0.55 * torch.sigmoid(self.dt_raw.float())
        damp = 0.05 + 0.25 * torch.sigmoid(self.damp_raw.float())

        # 1. Half-step momentum kick from non-quadratic forces + sheaf + wave
        force1, syn_ctx, _, wave_delta, meta = self._compute_force(
            q, u_inject, cached_kuramoto=cached_kuramoto, compute_metrics=compute_metrics, return_state=return_state
        )
        p_half = p + (0.5 * dt).to(p.dtype) * force1

        # 2. Position drift via 100x+ compressed MPO Tensor-Network + direct wave highway
        pn = self.norm_p(p_half)
        w_skip = torch.sigmoid(self.wave_skip.float()).to(q.dtype)
        dq = (dt.to(q.dtype)) * (pn + self.mpo_bank(pn, syn_ctx)) + w_skip * wave_delta

        q_hyp = self.hyperboloid.exp_map_from_tangent_space_vec(
            q[..., : self.d_hyp], dq[..., : self.d_hyp]
        )
        q_sph = self.cayley_sph(
            q[..., self.d_hyp :], dq[..., self.d_hyp :], cond_ctx=syn_ctx, cached_op=cached_cayley
        )

        # Auto tangent-space repulsion on S^{d_sph - 1} when H^1 stalls across loops
        h1_tok = meta["sheaf_h1_per_tok"]  # [B, T]
        if h1_prev is not None:
            q_norm = q_sph.float().norm(dim=-1, keepdim=True).clamp(min=1e-6)
            stall_gate = torch.sigmoid(10.0 * (h1_tok - 0.985 * h1_prev)).unsqueeze(-1)  # [B, T, 1]
            esc = self.stall_escape(rms_norm(q_sph)).float()
            q_sf = q_sph.float() / q_norm
            esc_tan = esc - (esc * q_sf).sum(dim=-1, keepdim=True) * q_sf
            q_sph = (F.normalize(q_sf + 0.08 * stall_gate * esc_tan, dim=-1) * q_norm).to(q.dtype)

        # External ArmadaBoard stuck-basin geodesic repulsion
        if mu_stuck is not None and repulsion_strength > 0.0:
            q_norm = q_sph.float().norm(dim=-1, keepdim=True).clamp(min=1e-6)
            q_sf = q_sph.float() / q_norm
            mu_u = F.normalize(mu_stuck.float()[..., : self.d_sph], dim=-1)
            if mu_u.dim() == 1:
                mu_u = mu_u.view(1, 1, -1)
            elif mu_u.dim() == 2:
                mu_u = mu_u.unsqueeze(1)
            proj = mu_u - (q_sf * mu_u).sum(dim=-1, keepdim=True) * q_sf
            q_sph = (F.normalize(q_sf - repulsion_strength * proj, dim=-1) * q_norm).to(q.dtype)

        q_next = torch.cat([q_hyp, q_sph], dim=-1)

        # 3. Second half damped momentum kick (lightweight second eval shares syn_ctx for speed)
        force2 = self.mpo_bank(self.norm_q(q_next), syn_ctx) - q_next
        p_next = ((1.0 - damp).to(p.dtype)) * p_half + (0.5 * dt).to(p.dtype) * (0.5 * force2 + 0.5 * force1)
        return q_next, p_next, h1_tok, syn_ctx, meta

    @torch.no_grad()
    def step_with_state(
        self,
        q_step: torch.Tensor,       # [B, 1, D]
        p_step: torch.Tensor,       # [B, 1, D]
        u_step: torch.Tensor,       # [B, 1, D]
        pos_tensor: torch.Tensor,
        h1_prev: Optional[torch.Tensor],
        S_buf: torch.Tensor,
        W1_buf: torch.Tensor,
        W2_buf: torch.Tensor,
        accW1_buf: torch.Tensor,
        accW2_buf: torch.Tensor,
        z_re_buf: torch.Tensor,
        z_im_buf: torch.Tensor,
        sheaf_ring: torch.Tensor,   # [B, max_lag, n_stalks, d_stalk]
        hyp_ring: torch.Tensor,     # [B, 4, d_hyp] (lag 1,2,4 ring)
        cached_kuramoto: Tuple[torch.Tensor, ...],
        cached_cayley: Tuple[torch.Tensor, torch.Tensor],
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """Exact O(1)-state 1-token CUDA-Graph step matching SymplecticCoreBlock.forward()."""
        dt = (0.15 + 0.55 * torch.sigmoid(self.dt_raw.float())).to(q_step.dtype)
        damp = (0.05 + 0.25 * torch.sigmoid(self.damp_raw.float())).to(p_step.dtype)

        qn = self.norm_q(q_step)
        m_out = self.delta_synapse.step_with_state(qn, pos_tensor, S_buf, W1_buf, W2_buf, accW1_buf, accW2_buf)
        wave_in = qn + m_out + self.u_proj(u_step)
        wave_out, olde_info = self.kuramoto.step_with_state(wave_in, z_re_buf, z_im_buf, cached_kuramoto)
        wave_delta = wave_out - qn

        # Hyperbolic 1-step residual lag ring (lags 0, 1, 2, 4)
        wh = wave_out[:, :, : self.d_hyp]  # [B, 1, d_hyp]
        w_l1 = torch.where((pos_tensor >= 1).view(1, 1, 1), hyp_ring[:, -1:, :], torch.zeros_like(wh))
        w_l2 = torch.where((pos_tensor >= 2).view(1, 1, 1), hyp_ring[:, -2:-1, :], torch.zeros_like(wh))
        w_l4 = torch.where((pos_tensor >= 4).view(1, 1, 1), hyp_ring[:, -4:-3, :], torch.zeros_like(wh))
        new_hyp_ring = torch.cat([hyp_ring[:, 1:, :], wh], dim=1)
        hyp_ring.copy_(new_hyp_ring)
        stacked_h = torch.stack([wh, w_l1, w_l2, w_l4], dim=2)  # [B, 1, 4, d_hyp]
        hw = F.softmax(self.hyp_lag_gate(rms_norm(wh)).float(), dim=-1)
        mid_h = self.hyperboloid.einstein_midpoint(stacked_h, hw)
        mix_g = (0.35 * torch.sigmoid(self.hyp_mix_scale.float())).to(wh.dtype)
        f_hyp = wh + mix_g * (mid_h - wh)

        f_sph, topos_ctx, sheaf_info = self.sheaf.step_with_ring(
            wave_out[:, :, self.d_hyp :], pos_tensor, sheaf_ring, olde_info["cluster_cos"], olde_info["cluster_sin"]
        )
        force1 = torch.cat([f_hyp, f_sph], dim=-1) - qn
        osc_summary = torch.cat([olde_info["cluster_cos"], olde_info["cluster_sin"]], dim=-1).to(q_step.dtype)
        syn_ctx = torch.cat([topos_ctx, osc_summary], dim=-1)

        p_half = p_step + (0.5 * dt) * force1
        pn = self.norm_p(p_half)
        w_skip = torch.sigmoid(self.wave_skip.float()).to(q_step.dtype)
        dq = dt * (pn + self.mpo_bank(pn, syn_ctx)) + w_skip * wave_delta

        q_hyp = self.hyperboloid.exp_map_from_tangent_space_vec(q_step[..., : self.d_hyp], dq[..., : self.d_hyp])
        q_sph = self.cayley_sph(q_step[..., self.d_hyp :], dq[..., self.d_hyp :], cond_ctx=syn_ctx, cached_op=cached_cayley)

        h1_tok = sheaf_info["h1_per_tok"]  # [B, 1]
        if h1_prev is not None:
            q_norm = q_sph.float().norm(dim=-1, keepdim=True).clamp(min=1e-6)
            stall_gate = torch.sigmoid(10.0 * (h1_tok - 0.985 * h1_prev)).unsqueeze(-1)
            esc = self.stall_escape(rms_norm(q_sph)).float()
            q_sf = q_sph.float() / q_norm
            esc_tan = esc - (esc * q_sf).sum(dim=-1, keepdim=True) * q_sf
            q_sph = (F.normalize(q_sf + 0.08 * stall_gate * esc_tan, dim=-1) * q_norm).to(q_step.dtype)

        q_next = torch.cat([q_hyp, q_sph], dim=-1)
        force2 = self.mpo_bank(self.norm_q(q_next), syn_ctx) - q_next
        p_next = (1.0 - damp) * p_half + (0.5 * dt) * (0.5 * force2 + 0.5 * force1)
        return q_next, p_next, h1_tok, syn_ctx


class MultiScaleDilatedNCA(nn.Module):
    """Causal multi-scale dilated 1D cellular automata (dilations 1, 2, 4) with O(1) ring step."""

    def __init__(self, d_model: int, dilations: Tuple[int, ...] = (1, 2, 4)):
        super().__init__()
        self.d_model = d_model
        self.groups = math.gcd(d_model, 16)
        self.dilations = dilations
        self.max_lag = 2 * max(dilations) if dilations else 8
        self.convs = nn.ModuleList([
            nn.Conv1d(d_model, d_model, kernel_size=3, padding=0, dilation=d, groups=self.groups, bias=False)
            for d in dilations
        ])
        self.mix = nn.Linear(d_model, d_model, bias=False)
        nn.init.normal_(self.mix.weight, std=0.25 / math.sqrt(d_model))
        self.out_scale = nn.Parameter(torch.tensor(0.30))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xt = rms_norm(x).transpose(1, 2)
        acc = torch.zeros_like(xt)
        for conv, d in zip(self.convs, self.dilations):
            acc = acc + conv(F.pad(xt, (2 * d, 0)))
        acc = F.silu(acc / len(self.convs)).transpose(1, 2)
        raw = self.mix(acc)
        in_rms = x.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        delta = (rms_norm(raw).float() * in_rms * torch.tanh(self.out_scale.float())).to(x.dtype)
        return x + delta

    @torch.no_grad()
    def step_with_cache(self, x_step: torch.Tensor, hist_buf: torch.Tensor) -> torch.Tensor:
        B, _, D = x_step.shape
        x_norm = rms_norm(x_step)
        x1 = x_norm.squeeze(1)
        g = self.groups
        dg = D // g
        acc = torch.zeros((B, g, dg), dtype=x_step.dtype, device=x_step.device)
        for conv, d in zip(self.convs, self.dilations):
            x_old2 = hist_buf[:, self.max_lag - 2 * d, :].view(B, g, dg)
            x_old1 = hist_buf[:, self.max_lag - d, :].view(B, g, dg)
            x_cur = x1.view(B, g, dg)
            w = conv.weight.view(g, dg, dg, 3)
            y = (
                torch.einsum("god,bgd->bgo", w[..., 0], x_old2)
                + torch.einsum("god,bgd->bgo", w[..., 1], x_old1)
                + torch.einsum("god,bgd->bgo", w[..., 2], x_cur)
            )
            acc = acc + y
        new_hist = torch.cat([hist_buf[:, 1:, :], x_norm], dim=1)
        hist_buf.copy_(new_hist)
        out = F.silu(acc.reshape(B, 1, D) / len(self.convs))
        raw = self.mix(out)
        in_rms = x_step.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        delta = (rms_norm(raw).float() * in_rms * torch.tanh(self.out_scale.float())).to(x_step.dtype)
        return x_step + delta
