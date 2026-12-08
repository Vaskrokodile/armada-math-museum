"""Dynamic Cross-Token Cellular Sheaf-Cohomology Computer (Moonshot 2) for Armada V6.

Replaces V5's static intra-token 4x4 grid with a sparse O(T * k) dynamic causal + prototype-hub
cellular sheaf over Hypersphere stalks S^{31}:
  1. Sparse topology (zero T x T matrices):
     - Intra-token cyclic/opposite stalks (3 neighbors per stalk)
     - Cross-token causal dilated stalks at lags (1, 2, 4) with O(1) ring buffer
     - Dynamic global concept hub stalk from 64-slot sheaf bank
  2. Input-conditioned exact SO(32) restriction maps via closed-form rank-2 Cayley transport.
  3. Live Heyting subobject classifier omega + phase-coherence edge weights.
  4. Real-time H^1 coboundary obstruction loss & per-token H^1 signal driving adaptive halting
     and automatic mu_stuck repulsion.
"""

from __future__ import annotations

import math
from typing import Dict, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from core.manifolds import exact_rank2_cayley_apply, rms_norm


class DynamicSheafComputer(nn.Module):
    """Sparse O(T * k) Causal + Intra-Token Cellular Sheaf with Input-Conditioned SO(32) Maps."""

    def __init__(
        self,
        d_sph: int = 256,
        n_stalks: int = 8,
        causal_lags: Tuple[int, ...] = (1, 2, 4),
        n_truth: int = 8,
        n_prototypes: int = 64,
        glue_steps: int = 3,
        ctx_dim: int = 64,
    ):
        super().__init__()
        assert d_sph % n_stalks == 0
        self.d_sph = d_sph
        self.n_stalks = n_stalks
        self.d_stalk = d_sph // n_stalks  # 32
        self.causal_lags = tuple(causal_lags)
        self.max_lag = max(causal_lags) if causal_lags else 4
        self.n_intra = 3
        self.n_truth = n_truth
        self.n_proto = n_prototypes
        self.glue_steps = glue_steps
        self.ctx_dim = ctx_dim

        # Intra-token neighbor topology over 8 stalks (left, right, antipodal)
        nbr = torch.zeros((n_stalks, self.n_intra), dtype=torch.long)
        for i in range(n_stalks):
            for m, off in enumerate((1, -1, n_stalks // 2)):
                nbr[i, m] = (i + off) % n_stalks
        self.register_buffer("_nbr_idx", nbr, persistent=False)

        # Input-conditioned rank-2 SO(32) restriction map generator for any edge (s_u, s_v)
        self.edge_gen = nn.Linear(2 * self.d_stalk, 2 * self.d_stalk, bias=True)
        nn.init.normal_(self.edge_gen.weight, std=0.04)
        nn.init.zeros_(self.edge_gen.bias)

        # Per-edge-type static base restriction tilt (rank-2 bases) + gluing step rate
        self.glue_eta_raw = nn.Parameter(torch.tensor(0.0))

        # Heyting subobject classifier omega: S^{31} -> [0, 1]^{8}
        self.omega_proj = nn.Linear(self.d_stalk, n_truth)
        nn.init.normal_(self.omega_proj.weight, std=0.1)
        nn.init.zeros_(self.omega_proj.bias)

        # Global prototype concept sheaf hub bank (O(1) hubs, never T x T!)
        self.proto_keys = nn.Parameter(torch.randn(n_prototypes, d_sph) * (1.0 / math.sqrt(d_sph)))
        self.proto_vals = nn.Parameter(torch.randn(n_prototypes, d_sph) * (1.0 / math.sqrt(d_sph)))
        self.q_global = nn.Linear(d_sph, d_sph, bias=False)

        self.ctx_proj = nn.Linear(d_sph, ctx_dim, bias=False)
        self.out_proj = nn.Linear(d_sph, d_sph, bias=False)
        nn.init.normal_(self.out_proj.weight, std=0.25 / math.sqrt(d_sph))
        self.out_scale = nn.Parameter(torch.tensor(0.35))

    def _edge_mismatch(
        self,
        s_u: torch.Tensor,   # [..., d_stalk]
        s_v: torch.Tensor,   # [..., d_stalk]
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """Compute exact SO(32) transported delta = rho_{u->v}(s_u) - s_v and its pullback grad wrt s_u."""
        pair = torch.cat([s_u, s_v], dim=-1)
        ab = 0.25 * torch.tanh(F.linear(pair, self.edge_gen.weight.float(), self.edge_gen.bias.float()))
        a, b = ab.chunk(2, dim=-1)
        rho_u = exact_rank2_cayley_apply(s_u, a, b)
        delta = rho_u - s_v
        # Exact adjoint rho^T(delta) is obtained by flipping sign b -> -b because A^T = -A!
        pullback_u = exact_rank2_cayley_apply(delta, a, -b)
        return delta, pullback_u, a, b

    def _run_gluing(
        self,
        S_in: torch.Tensor,        # [B, T, N, ds]
        S_lags: torch.Tensor,      # [B, T, L, N, ds] causal lag stalks
        lag_valid: torch.Tensor,   # [1, T, L, 1] float mask (1 where t >= lag else 0)
        cluster_cos: torch.Tensor, # [B, T, 16]
        cluster_sin: torch.Tensor, # [B, T, 16]
        compute_metrics: bool,
    ) -> Tuple[torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        B, T, N, ds = S_in.shape
        orig_dtype = S_in.dtype

        with torch.amp.autocast(device_type=S_in.device.type, enabled=False):
            S = F.normalize(S_in.float(), dim=-1)
            Sl = F.normalize(S_lags.float(), dim=-1)

            # Heyting classifier on all 8 stalks -> [B, T, N, n_truth]
            chi = torch.sigmoid(F.linear(S, self.omega_proj.weight.float(), self.omega_proj.bias.float()))
            # Match up to 16 oscillator cluster phases across N stalks (wrap cleanly if N > 16)
            n_clusters = cluster_cos.shape[-1]
            if N <= n_clusters:
                cc = cluster_cos.float()[..., :N]
                cs = cluster_sin.float()[..., :N]
            else:
                c_idx = torch.arange(N, device=S.device) % n_clusters
                cc = cluster_cos.float()[..., c_idx]
                cs = cluster_sin.float()[..., c_idx]

            # Intra-token Heyting + phase coherence weights [B, T, N, n_intra]
            nbr = self._nbr_idx
            chi_i = chi.unsqueeze(3)
            chi_j = chi[:, :, nbr, :]
            gate_i = torch.sigmoid(6.0 * (chi_j - chi_i))
            heyting_intra = (gate_i + (1.0 - gate_i) * chi_j).mean(dim=-1)
            coh_intra = 0.5 * (1.0 + (cc.unsqueeze(-1) * cc[:, :, nbr] + cs.unsqueeze(-1) * cs[:, :, nbr]).clamp(-1.0, 1.0))
            w_intra = heyting_intra * coh_intra  # [B, T, N, n_intra]

            # Prototype hub stalk target from global sheaf bank
            s_flat0 = S.reshape(B, T, self.d_sph)
            q_g = F.normalize(F.linear(s_flat0, self.q_global.weight.float()), dim=-1)
            k_p = F.normalize(self.proto_keys.float(), dim=-1)
            proto_w = F.softmax(torch.matmul(q_g, k_p.T) * 6.0, dim=-1)
            hub_full = torch.matmul(proto_w, self.proto_vals.float())  # [B, T, d_sph]
            S_hub = F.normalize(hub_full.view(B, T, N, ds), dim=-1)

            eta = 0.35 * torch.sigmoid(self.glue_eta_raw.float())
            h1_per_tok = S.new_zeros((B, T))
            total_edges = float(self.n_intra + len(self.causal_lags) + 1)

            for step_i in range(self.glue_steps):
                # 1. Intra-token edges: S[:, :, nbr, :] -> [B, T, N, n_intra, ds]
                Su_in = S.unsqueeze(3).expand(-1, -1, -1, self.n_intra, -1)
                Sv_in = S[:, :, nbr, :]
                d_in, pb_in, _, _ = self._edge_mismatch(Su_in, Sv_in)
                sq_in = (w_intra.detach() * d_in.pow(2).sum(dim=-1)).sum(dim=-1)  # [B, T, N]

                # 2. Causal dilated cross-token edges: S -> Sl [B, T, L, N, ds]
                Su_lag = S.unsqueeze(2).expand(-1, -1, len(self.causal_lags), -1, -1)
                d_lag, pb_lag, _, _ = self._edge_mismatch(Su_lag, Sl)
                # permute back to [B, T, N, L, ds]
                sq_lag = (lag_valid * d_lag.pow(2).sum(dim=-1)).sum(dim=2)  # [B, T, N]
                pb_lag_sum = (lag_valid.unsqueeze(-1) * pb_lag).sum(dim=2)   # [B, T, N, ds]

                # 3. Hub concept edge: S -> S_hub
                d_hub, pb_hub, _, _ = self._edge_mismatch(S, S_hub)
                sq_hub = 0.5 * d_hub.pow(2).sum(dim=-1)  # [B, T, N]

                if step_i == self.glue_steps - 1:
                    h1_per_tok = (sq_in.mean(dim=-1) + sq_lag.mean(dim=-1) + sq_hub.mean(dim=-1)) / total_edges

                pb_total = (w_intra.unsqueeze(-1) * pb_in).sum(dim=3) + pb_lag_sum + 0.5 * pb_hub
                S = F.normalize(S - (eta / total_edges) * pb_total, dim=-1)

            s_glued = S.reshape(B, T, self.d_sph)
            fused_topos = (s_glued + 0.5 * hub_full).to(orig_dtype)

        h1_loss = h1_per_tok.mean()
        topos_ctx = self.ctx_proj(fused_topos)
        in_rms = S_in.reshape(B, T, self.d_sph).float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        res = (rms_norm(self.out_proj(fused_topos)).float() * in_rms * torch.tanh(self.out_scale.float())).to(orig_dtype)
        h_out = S_in.reshape(B, T, self.d_sph) + res

        info: Dict[str, torch.Tensor] = {
            "h1_loss": h1_loss,
            "h1_per_tok": h1_per_tok.detach(),
            "glued_section_live": fused_topos,
        }
        if compute_metrics:
            info.update({
                "heyting_omega_live": chi,
                "proto_entropy": -(proto_w * torch.log(proto_w.clamp_min(1e-8))).sum(dim=-1).mean().detach(),
            })
        return h_out, topos_ctx, info

    def forward(
        self,
        h_sph: torch.Tensor,       # [B, T, d_sph]
        cluster_cos: torch.Tensor,
        cluster_sin: torch.Tensor,
        compute_metrics: bool = True,
    ) -> Tuple[torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        B, T, D = h_sph.shape
        N, ds = self.n_stalks, self.d_stalk
        S0 = h_sph.view(B, T, N, ds)

        # Build causal lag views cleanly via F.pad (zero T x T ops)
        lag_tensors = []
        lag_masks = []
        t_ar = torch.arange(T, device=h_sph.device)
        for lag in self.causal_lags:
            if T > lag:
                shifted = F.pad(S0[:, : T - lag], (0, 0, 0, 0, lag, 0), value=0.0)
            else:
                shifted = torch.zeros_like(S0)
            lag_tensors.append(shifted)
            lag_masks.append((t_ar >= lag).float())

        S_lags = torch.stack(lag_tensors, dim=2)                      # [B, T, L, N, ds]
        lag_valid = torch.stack(lag_masks, dim=1).view(1, T, len(self.causal_lags), 1)
        return self._run_gluing(S0, S_lags, lag_valid, cluster_cos, cluster_sin, compute_metrics=compute_metrics)

    @torch.no_grad()
    def step_with_ring(
        self,
        h_step: torch.Tensor,      # [B, 1, d_sph]
        pos_tensor: torch.Tensor,  # scalar GPU pos index
        ring_buf: torch.Tensor,    # [B, max_lag, N, ds] (index -k is lag k)
        cluster_cos: torch.Tensor, # [B, 1, 16]
        cluster_sin: torch.Tensor, # [B, 1, 16]
    ) -> Tuple[torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        """Exact O(1)-state 1-token CUDA-Graph causal sheaf gluing step."""
        B = h_step.shape[0]
        N, ds = self.n_stalks, self.d_stalk
        S0 = h_step.view(B, 1, N, ds)

        lag_list = []
        mask_list = []
        for lag in self.causal_lags:
            idx = self.max_lag - lag
            lag_list.append(ring_buf[:, idx : idx + 1, :, :])  # [B, 1, N, ds]
            mask_list.append((pos_tensor >= lag).to(torch.float32))

        S_lags = torch.stack(lag_list, dim=2)  # [B, 1, L, N, ds]
        lag_valid = torch.stack(mask_list, dim=0).view(1, 1, len(self.causal_lags), 1)

        out, topos_ctx, info = self._run_gluing(S0, S_lags, lag_valid, cluster_cos, cluster_sin, compute_metrics=False)
        # Update ring buffer with incoming normalized S0 (index -1 = most recent pre-glue stalk matching forward)
        new_ring = torch.cat([ring_buf[:, 1:, :, :], S0], dim=1)
        ring_buf.copy_(new_ring)
        return out, topos_ctx, info
