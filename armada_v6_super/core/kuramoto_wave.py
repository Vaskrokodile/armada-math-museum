"""Causal Cross-Token Kuramoto Phase-Binding & Spectral Wave Engine (Moonshot 4) for Armada V6.

Replaces V5's isolated per-token Kuramoto islands with:
  1. Causal O(T log T) parallel-prefix multi-band complex wave scan:
       z_t = (rho * exp(i * omega_t)) * z_{t-1} + (1 - rho) * u_t   in C^{N}
     with exact O(1) decode state (z_re, z_im) for 100% CUDAGraph parity.
  2. Stiefel-constrained (U^T U = I) midpoint (RK2) Kuramoto coupling across 384 multi-octave
     oscillators, guaranteeing non-collapsible negative Lyapunov energy for .ebr ranking.
  3. Cluster phase-coherence summary (cluster_cos, cluster_sin) for binding-by-synchrony
     across MPO tensor-network gates and Sheaf edge weights.
"""

from __future__ import annotations

import math
from typing import Dict, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from core.manifolds import rms_norm, stiefel_project


def _parallel_complex_scan(
    a_re: torch.Tensor,  # [B, T, N]
    a_im: torch.Tensor,  # [B, T, N]
    b_re: torch.Tensor,  # [B, T, N]
    b_im: torch.Tensor,  # [B, T, N]
    z0_re: Optional[torch.Tensor] = None,  # [B, N] or [1, N]
    z0_im: Optional[torch.Tensor] = None,
) -> Tuple[torch.Tensor, torch.Tensor]:
    """Exact Hillis-Steele O(T log T) associative complex scan for z_t = a_t * z_{t-1} + b_t."""
    B, T, N = a_re.shape
    ar, ai = a_re, a_im
    br, bi = b_re, b_im
    stride = 1
    while stride < T:
        ar_prev, ar_cur = ar[:, :-stride], ar[:, stride:]
        ai_prev, ai_cur = ai[:, :-stride], ai[:, stride:]
        br_prev, br_cur = br[:, :-stride], br[:, stride:]
        bi_prev, bi_cur = bi[:, :-stride], bi[:, stride:]

        new_ar_tail = ar_cur * ar_prev - ai_cur * ai_prev
        new_ai_tail = ar_cur * ai_prev + ai_cur * ar_prev
        new_br_tail = (ar_cur * br_prev - ai_cur * bi_prev) + br_cur
        new_bi_tail = (ar_cur * bi_prev + ai_cur * br_prev) + bi_cur

        ar = torch.cat([ar[:, :stride], new_ar_tail], dim=1)
        ai = torch.cat([ai[:, :stride], new_ai_tail], dim=1)
        br = torch.cat([br[:, :stride], new_br_tail], dim=1)
        bi = torch.cat([bi[:, :stride], new_bi_tail], dim=1)
        stride *= 2
    if z0_re is not None and z0_im is not None:
        z0r = z0_re.unsqueeze(1)
        z0i = z0_im.unsqueeze(1)
        br = (ar * z0r - ai * z0i) + br
        bi = (ar * z0i + ai * z0r) + bi
    return br, bi


class CausalKuramotoWaveEngine(nn.Module):
    """Cross-Token Causal Wave Scan + Stiefel-Constrained RK2 Kuramoto Engine."""

    def __init__(
        self,
        d_model: int = 512,
        n_osc: int = 384,
        rank: int = 16,
        n_steps: int = 2,
        dt: float = 0.12,
        n_attractors: int = 16,
    ):
        super().__init__()
        assert n_osc % 16 == 0, f"n_osc ({n_osc}) must be divisible by 16 cluster groups"
        self.d_model = d_model
        self.n_osc = n_osc
        self.rank = rank
        self.n_steps = n_steps
        self.dt = dt

        # Project token state -> drive phase (p), drive amp (a), persistence (rho), and full-circle rotation shift (dw)
        self.proj_in = nn.Linear(d_model, 4 * n_osc, bias=True)
        nn.init.normal_(self.proj_in.weight, std=0.5 / math.sqrt(d_model))
        nn.init.zeros_(self.proj_in.bias)
        with torch.no_grad():
            self.proj_in.bias[n_osc : 2 * n_osc].fill_(0.5)  # amp init
            # Slow bands ~0.9987 lossless U(1) carrier; mid/high bands faster ~0.85
            self.proj_in.bias[2 * n_osc : 3 * n_osc].copy_(torch.linspace(4.5, 0.8, n_osc))
            self.proj_in.bias[2 * n_osc : 2 * n_osc + n_osc // 3].fill_(6.5)

        # Learnable non-zero initial carrier phasor (gives causal phase integrator an active reference frame)
        self.z_init_re = nn.Parameter(torch.full((n_osc,), 0.5))
        self.z_init_im = nn.Parameter(torch.zeros(n_osc))

        # Stiefel-constrained coupling basis U (prevents U -> 0 energy collapse!)
        u_init = stiefel_project(torch.randn(n_osc, rank)) * math.sqrt(float(n_osc) / float(rank))
        self.U = nn.Parameter(u_init)
        self.U._manifold = "stiefel"
        self.U._stiefel_scale = math.sqrt(float(n_osc) / float(rank))

        self.P = nn.Parameter(torch.randn(n_osc, rank) * (0.20 / math.sqrt(rank)))
        self.Q = nn.Parameter(torch.randn(n_osc, rank) * (0.20 / math.sqrt(rank)))

        omega = torch.exp(torch.linspace(math.log(0.01), math.log(4.0), min(256, n_osc)))
        if n_osc > 256:
            hi = torch.exp(torch.linspace(math.log(1.5), math.log(8.0), n_osc - 256))
            omega = torch.cat([omega, hi], dim=0)
        self.omega = nn.Parameter(omega)

        self.attractor_phases = nn.Parameter(torch.empty(n_attractors, n_osc).uniform_(-math.pi, math.pi))
        self.attractor_strength_raw = nn.Parameter(torch.tensor(-1.0))

        self.proj_out = nn.Linear(2 * n_osc, d_model, bias=False)
        nn.init.normal_(self.proj_out.weight, std=0.25 / math.sqrt(2 * n_osc))
        self.out_scale = nn.Parameter(torch.tensor(0.30))

    def prepare_operators(self, dtype: torch.dtype) -> Tuple[torch.Tensor, ...]:
        inv_n = 1.0 / self.n_osc
        with torch.amp.autocast(device_type=self.U.device.type, enabled=False):
            # Exact Stiefel polar projection guarantees non-zero orthogonal U always
            Uf = stiefel_project(self.U.float(), n_iters=6) * math.sqrt(float(self.n_osc) / float(self.rank))
            Pf, Qf = self.P.float(), self.Q.float()
            B_in = torch.cat([Uf, Qf, Pf], dim=-1)
            B_out = torch.cat([Uf, Pf, -Qf], dim=-1).T
            K_T_dt = ((B_in @ B_out) * inv_n).to(dtype)

            c_ph, s_ph = torch.cos(self.attractor_phases.float()), torch.sin(self.attractor_phases.float())
            ph_cat_dt = torch.cat([c_ph, s_ph], dim=0).T.to(dtype)
            sc_ph_dt = torch.cat([s_ph, c_ph], dim=-1).to(dtype)
            att_s = 0.5 * torch.sigmoid(self.attractor_strength_raw.float())
            omega = self.omega.float()
            Uf_dt = Uf.to(dtype)
        return (K_T_dt, ph_cat_dt, sc_ph_dt, att_s, omega, Uf_dt)

    def _kuramoto_midpoint_step(
        self,
        theta: torch.Tensor,
        omega: torch.Tensor,
        K_T_dt: torch.Tensor,
        att_s: torch.Tensor,
        att_phi: torch.Tensor,
        orig_dtype: torch.dtype,
    ) -> torch.Tensor:
        dt = self.dt

        def rhs(th: torch.Tensor) -> torch.Tensor:
            c_t, s_t = torch.cos(th), torch.sin(th)
            cs = torch.cat([c_t, s_t], dim=0).to(orig_dtype)
            k_cs = torch.matmul(cs, K_T_dt).float()
            kc, ks = k_cs.chunk(2, dim=0)
            coupling = c_t * ks - s_t * kc
            return omega + coupling + att_s * torch.sin(att_phi - th)

        k1 = rhs(theta)
        k2 = rhs(theta + 0.5 * dt * k1)
        return theta + dt * k2

    def _post_wave_kuramoto(
        self,
        h: torch.Tensor,
        z_re: torch.Tensor,  # [B, T, N]
        z_im: torch.Tensor,  # [B, T, N]
        ops: Tuple[torch.Tensor, ...],
        compute_metrics: bool,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        B, T, _ = h.shape
        N = self.n_osc
        inv_n = 1.0 / N
        orig_dtype = h.dtype
        K_T_dt, ph_cat_dt, sc_ph_dt, att_s, omega, Uf_dt = ops

        with torch.amp.autocast(device_type=h.device.type, enabled=False):
            zr = z_re.float().reshape(B * T, N)
            zi = z_im.float().reshape(B * T, N)
            amp = torch.sqrt(zr * zr + zi * zi + 1e-6).clamp(max=6.0)
            theta = torch.atan2(zi, zr + 1e-8)

            c_th, s_th = zr / amp, zi / amp
            cs_init = torch.cat([c_th, s_th], dim=0).to(orig_dtype)
            att_proj = torch.matmul(cs_init, ph_cat_dt).float() * inv_n
            cc_cs, sc_ss = att_proj.chunk(2, dim=0)
            cc, cs = cc_cs.chunk(2, dim=-1)
            sc, ss = sc_ss.chunk(2, dim=-1)
            re = cc + ss
            im = sc - cs
            sync_scores = torch.sqrt(re * re + im * im + 1e-12).clamp(0.0, 1.0)
            weights = F.softmax(4.0 * sync_scores, dim=-1)
            att_sin_cos = torch.matmul(weights.to(orig_dtype), sc_ph_dt).float()
            att_s_num, att_c_num = att_sin_cos.chunk(2, dim=-1)
            att_phi = torch.atan2(att_s_num, att_c_num + 1e-8)

            for _ in range(self.n_steps):
                theta = self._kuramoto_midpoint_step(theta, omega, K_T_dt, att_s, att_phi, orig_dtype)

            c_out, s_out = torch.cos(theta), torch.sin(theta)
            complex_state = torch.cat([amp * c_out, amp * s_out], dim=-1).view(B, T, 2 * N).to(orig_dtype)

            c_grp = c_out.view(B, T, 16, N // 16).mean(dim=-1)
            s_grp = s_out.view(B, T, 16, N // 16).mean(dim=-1)
            metrics: Dict[str, torch.Tensor] = {"cluster_cos": c_grp, "cluster_sin": s_grp}
            if compute_metrics:
                order_param = torch.sqrt((c_out.mean(dim=-1)) ** 2 + (s_out.mean(dim=-1)) ** 2 + 1e-12)
                u_cs = torch.matmul(torch.cat([c_out, s_out], dim=0).to(orig_dtype), Uf_dt).float()
                uc, us = u_cs.chunk(2, dim=0)
                lyap_energy = -0.5 * (uc.pow(2).sum(dim=-1) + us.pow(2).sum(dim=-1)) * inv_n
                metrics.update({
                    "order_param": order_param.mean(),
                    "lyap_energy": lyap_energy.mean(),
                    "theta_final": theta.view(B, T, N),
                    "energy_per_seq": lyap_energy.view(B, T).mean(dim=-1),
                    "order_per_seq": order_param.view(B, T).mean(dim=-1),
                })

        in_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        delta = (rms_norm(self.proj_out(complex_state)).float() * in_rms * torch.tanh(self.out_scale.float())).to(orig_dtype)
        return h + delta, metrics

    def forward(
        self,
        h: torch.Tensor,
        cached_ops: Optional[Tuple[torch.Tensor, ...]] = None,
        compute_metrics: bool = True,
        return_state: bool = False,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        ops = cached_ops if cached_ops is not None else self.prepare_operators(h.dtype)
        omega = ops[4]
        B, T, _ = h.shape
        N = self.n_osc

        raw = self.proj_in(rms_norm(h))
        p_raw, a_raw, rho_raw, dw_raw = raw.chunk(4, dim=-1)
        with torch.amp.autocast(device_type=h.device.type, enabled=False):
            phi = math.pi * torch.tanh(p_raw.float() * 0.5)
            amp = F.softplus(a_raw.float()) + 0.05
            rho = 0.50 + 0.4999 * torch.sigmoid(rho_raw.float())
            step_ang = omega.view(1, 1, N) * 0.05 + math.pi * torch.tanh(dw_raw.float())

            a_re = rho * torch.cos(step_ang)
            a_im = rho * torch.sin(step_ang)
            b_re = (1.0 - rho) * amp * torch.cos(phi)
            b_im = (1.0 - rho) * amp * torch.sin(phi)

            z_re, z_im = _parallel_complex_scan(
                a_re, a_im, b_re, b_im,
                z0_re=self.z_init_re.float().unsqueeze(0),
                z0_im=self.z_init_im.float().unsqueeze(0),
            )

        out, metrics = self._post_wave_kuramoto(h, z_re, z_im, ops, compute_metrics=compute_metrics)
        if return_state:
            metrics["z_re_last"] = z_re[:, -1, :].detach()
            metrics["z_im_last"] = z_im[:, -1, :].detach()
        return out, metrics

    @torch.no_grad()
    def step_with_state(
        self,
        h_step: torch.Tensor,     # [B, 1, D]
        z_re_buf: torch.Tensor,   # [B, N] fp32
        z_im_buf: torch.Tensor,   # [B, N] fp32
        cached_ops: Tuple[torch.Tensor, ...],
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        """Exact O(1)-state 1-token causal wave + Kuramoto step matching forward()."""
        omega = cached_ops[4]
        N = self.n_osc
        raw = self.proj_in(rms_norm(h_step))
        p_raw, a_raw, rho_raw, dw_raw = raw.chunk(4, dim=-1)
        with torch.amp.autocast(device_type=h_step.device.type, enabled=False):
            pf = p_raw[:, 0].float()
            af = a_raw[:, 0].float()
            rf = rho_raw[:, 0].float()
            dwf = dw_raw[:, 0].float()

            phi = math.pi * torch.tanh(pf * 0.5)
            amp = F.softplus(af) + 0.05
            rho = 0.50 + 0.4999 * torch.sigmoid(rf)
            step_ang = omega.view(1, N) * 0.05 + math.pi * torch.tanh(dwf)

            ar = rho * torch.cos(step_ang)
            ai = rho * torch.sin(step_ang)
            br = (1.0 - rho) * amp * torch.cos(phi)
            bi = (1.0 - rho) * amp * torch.sin(phi)

            zr_new = (ar * z_re_buf - ai * z_im_buf) + br
            zi_new = (ar * z_im_buf + ai * z_re_buf) + bi
            z_re_buf.copy_(zr_new)
            z_im_buf.copy_(zi_new)

        return self._post_wave_kuramoto(
            h_step, zr_new.unsqueeze(1), zi_new.unsqueeze(1), cached_ops, compute_metrics=False
        )
