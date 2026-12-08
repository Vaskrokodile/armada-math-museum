"""Product-Manifold Geometric Primitives for Armada V6.

Implements exact, CUDA-Graph-safe, BF16/FP32-stabilized operations on:
  - Lorentz Hyperboloid H^d_{-kappa} (hierarchical proof trees & derivation depth)
  - Unit Hypersphere / Stiefel Manifold S^d / St(n, r) (sheaf stalks & orthogonal frames)
  - Closed-form O(d) Rank-2 Cayley SO(d) transport & State-Conditioned Woodbury Cayley SO(D)
  - RiemannianAdamW optimizer with exact Stiefel tangent projection & retraction
"""

from __future__ import annotations

import math
from typing import Any, Dict, Iterable, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F


def rms_norm(x: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    """Parameter-free RMS normalization in FP32 cast back to x.dtype."""
    xf = x.float()
    return (xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)).to(x.dtype)


class RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-6):
        super().__init__()
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        if hasattr(F, "rms_norm"):
            return F.rms_norm(x, (x.shape[-1],), self.weight, self.eps)
        return rms_norm(x, self.eps) * self.weight


def stiefel_project(W: torch.Tensor, n_iters: int = 7) -> torch.Tensor:
    """Zero-sync Newton-Schulz polar orthogonalization onto St(rows, cols)."""
    orig_dtype = W.dtype
    with torch.amp.autocast(device_type=W.device.type, enabled=False):
        X = W.float()
        transposed = X.shape[0] < X.shape[1]
        if transposed:
            X = X.T
        nrm = X.norm().clamp(min=1e-6)
        X = X / nrm
        eye_c = torch.eye(X.shape[1], device=X.device, dtype=torch.float32)
        for _ in range(n_iters):
            X = 0.5 * X @ (3.0 * eye_c - X.T @ X)
        if transposed:
            X = X.T
    return X.to(orig_dtype)


def exact_rank2_cayley_apply(x: torch.Tensor, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    """Exact closed-form O(d) action of SO(d) Cayley transform (I - A)(I + A)^{-1} x for A = a b^T - b a^T.

    Supports arbitrary leading broadcast dimensions `[..., d]` cleanly in FP32 with zero matrix inversion.
    """
    orig_dtype = x.dtype
    with torch.amp.autocast(device_type=x.device.type, enabled=False):
        xf = x.float()
        af = a.float()
        bf = b.float()
        aa = (af * af).sum(dim=-1)
        bb = (bf * bf).sum(dim=-1)
        ab = (af * bf).sum(dim=-1)
        ax = (af * xf).sum(dim=-1)
        bx = (bf * xf).sum(dim=-1)

        # Solve M s = [ax, bx]^T where M = [[1 - ab, aa], [-bb, 1 + ab]]
        det = (1.0 - ab * ab + aa * bb).clamp(min=1.0)
        inv_det = 1.0 / det
        s0 = inv_det * ((1.0 + ab) * ax - aa * bx)
        s1 = inv_det * (bb * ax + (1.0 - ab) * bx)

        # J s = [s1, -s0]; U (J s) = a * s1 - b * s0
        uj = s1.unsqueeze(-1) * af - s0.unsqueeze(-1) * bf
        out = xf - 2.0 * uj
    return out.to(orig_dtype)


class LorentzHyperboloid(nn.Module):
    """Exact Lorentz (Hyperboloid) Hyperbolic Manifold H^d_{-kappa} with learnable curvature kappa > 0."""

    def __init__(self, d_space: int, init_kappa: float = 1.0, max_norm: float = 6.0):
        super().__init__()
        self.d_space = d_space
        self.max_norm = max_norm
        # softplus(raw) + 0.05 = init_kappa
        init_sp = max(1e-3, init_kappa - 0.05)
        raw = math.log(math.expm1(init_sp))
        self.kappa_raw = nn.Parameter(torch.tensor(raw, dtype=torch.float32))

    def kappa(self) -> torch.Tensor:
        return F.softplus(self.kappa_raw.float()) + 0.05

    def _clamp_space(self, x: torch.Tensor, kappa: torch.Tensor) -> torch.Tensor:
        max_r = self.max_norm / torch.sqrt(kappa)
        r = x.norm(dim=-1, keepdim=True).clamp(min=1e-8)
        scale = torch.clamp(max_r / r, max=1.0)
        return x * scale

    def to_ambient(self, x_space: torch.Tensor) -> torch.Tensor:
        k = self.kappa()
        xs = self._clamp_space(x_space.float(), k)
        sq = (xs * xs).sum(dim=-1, keepdim=True)
        x0 = torch.sqrt((1.0 / k + sq).clamp(min=1e-6))
        return torch.cat([x0, xs], dim=-1)

    @staticmethod
    def minkowski_inner(u: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        return -u[..., :1] * v[..., :1] + (u[..., 1:] * v[..., 1:]).sum(dim=-1, keepdim=True)

    def lorentz_dist(self, x_space: torch.Tensor, y_space: torch.Tensor) -> torch.Tensor:
        with torch.amp.autocast(device_type=x_space.device.type, enabled=False):
            k = self.kappa()
            ux = self.to_ambient(x_space)
            uy = self.to_ambient(y_space)
            neg_inner = (-k * self.minkowski_inner(ux, uy)).clamp(min=1.0 + 1e-5)
            return torch.acosh(neg_inner) / torch.sqrt(k)

    def exp_map_from_tangent_space_vec(self, x_space: torch.Tensor, v_drive: torch.Tensor) -> torch.Tensor:
        """Retract Euclidean tangent drive v_drive in T_{x} H^d_{-kappa} using exact Lorentz exp_x(v)."""
        orig_dtype = x_space.dtype
        with torch.amp.autocast(device_type=x_space.device.type, enabled=False):
            k = self.kappa()
            sqrt_k = torch.sqrt(k)
            x_amb = self.to_ambient(x_space)
            xs = x_amb[..., 1:]
            vf = v_drive.float()

            # Build true tangent vector v_amb satisfying <x_amb, v_amb>_L = 0
            # Set v_0 = <xs, vf> / x_0, v_{1:} = vf
            x0 = x_amb[..., :1].clamp(min=1e-4)
            v0 = (xs * vf).sum(dim=-1, keepdim=True) / x0
            v_amb = torch.cat([v0, vf], dim=-1)
            # Re-project numerically to exact tangent space: v - (-k <x,v>_L? wait: +k <x,v>_L x)
            v_amb = v_amb + k * self.minkowski_inner(x_amb, v_amb) * x_amb

            # Lorentz norm of tangent vector is always >= 0 on H^d
            v_sq = self.minkowski_inner(v_amb, v_amb).clamp(min=1e-10)
            v_norm = torch.sqrt(v_sq)
            step_scale = torch.clamp(3.0 / (sqrt_k * v_norm), max=1.0)
            v_amb = v_amb * step_scale
            theta = (sqrt_k * v_norm * step_scale).clamp(max=3.0)

            coeff_x = torch.cosh(theta)
            # sinh(theta) / (sqrt_k * v_norm)
            sinh_over = torch.where(
                theta > 1e-4,
                torch.sinh(theta) / theta.clamp(min=1e-6),
                1.0 + theta * theta / 6.0,
            )
            y_amb = coeff_x * x_amb + sinh_over * (sqrt_k * (v_amb / sqrt_k))
            y_space = self._clamp_space(y_amb[..., 1:], k)
        return y_space.to(orig_dtype)

    def einstein_midpoint(self, x_space: torch.Tensor, weights: torch.Tensor) -> torch.Tensor:
        """Compute weighted Lorentz centroid across neighbor dim -2 (`x_space`: [..., K, d], `weights`: [..., K])."""
        orig_dtype = x_space.dtype
        with torch.amp.autocast(device_type=x_space.device.type, enabled=False):
            k = self.kappa()
            x_amb = self.to_ambient(x_space)
            w = weights.float().unsqueeze(-1)
            avg = (w * x_amb).sum(dim=-2)
            # Ensure timelike norm: -<avg, avg>_L > 0
            neg_sq = (-self.minkowski_inner(avg, avg)).clamp(min=1e-6)
            denom = torch.sqrt(k * neg_sq)
            cen_amb = avg / denom
            cen_space = self._clamp_space(cen_amb[..., 1:], k)
        return cen_space.to(orig_dtype)


class StateConditionedWoodburyCayley(nn.Module):
    """State- & Loop-Conditioned Woodbury Cayley SO(D) Geodesic Retraction via Newton-Schulz inverse."""

    def __init__(self, d_model: int, ctx_dim: int, rank: int = 16):
        super().__init__()
        self.d_model = d_model
        self.rank = rank
        self.U_base = nn.Parameter(torch.randn(d_model, rank) * (1.0 / math.sqrt(d_model)))
        self.V_base = nn.Parameter(torch.randn(d_model, rank) * (1.0 / math.sqrt(d_model)))
        self.ctx_mod = nn.Linear(ctx_dim, 2 * rank, bias=True)
        nn.init.zeros_(self.ctx_mod.weight)
        nn.init.zeros_(self.ctx_mod.bias)
        self.eta_raw = nn.Parameter(torch.tensor(0.5))

        J_inv = torch.zeros(2 * rank, 2 * rank)
        J_inv[:rank, rank:] = -torch.eye(rank)
        J_inv[rank:, :rank] = torch.eye(rank)
        self.register_buffer("J_inv", J_inv, persistent=False)
        self.register_buffer("eye_2r", torch.eye(2 * rank), persistent=False)

    def prepare_base_operator(self, dtype: torch.dtype) -> Tuple[torch.Tensor, torch.Tensor]:
        with torch.amp.autocast(device_type=self.U_base.device.type, enabled=False):
            eta = 0.5 * torch.sigmoid(self.eta_raw.float())
            W = torch.cat([self.U_base.float(), self.V_base.float()], dim=-1)
            WtW = W.T @ W
            I2r = self.eye_2r.float()
            mat = self.J_inv.float() - 0.5 * eta * WtW + 1e-5 * I2r
            mat_sq_norm = (mat * mat).sum().clamp(min=1e-6)
            X = mat.T / mat_sq_norm
            two_I = 2.0 * I2r
            for _ in range(10):
                X = X @ (two_I - mat @ X)
            G = (eta * (X @ W.T)).to(dtype)
            W_dt = W.to(dtype)
        return W_dt, G

    def forward(
        self,
        x: torch.Tensor,
        delta: torch.Tensor,
        cond_ctx: Optional[torch.Tensor] = None,
        cached_op: Optional[Tuple[torch.Tensor, torch.Tensor]] = None,
    ) -> torch.Tensor:
        """Apply base Woodbury SO(D) retraction + fast O(D*r) state-conditioned rank-2r geodesic tilt."""
        W_dt, G = cached_op if cached_op is not None else self.prepare_base_operator(x.dtype)
        z = x + delta
        out = z + torch.matmul(torch.matmul(z, W_dt), G)
        if cond_ctx is not None:
            # Per-token state-conditioned skew rotation: gamma_i * (u_i v_i^T - v_i u_i^T) z
            mods = 0.25 * torch.tanh(self.ctx_mod(cond_ctx))  # [B, T, 2*r]
            mu, mv = mods.chunk(2, dim=-1)
            U_dt = W_dt[:, : self.rank]
            V_dt = W_dt[:, self.rank :]
            zu = torch.matmul(out, U_dt) * mu
            zv = torch.matmul(out, V_dt) * mv
            skew_step = torch.matmul(zv, U_dt.T) - torch.matmul(zu, V_dt.T)
            # Energy-preserving normalize back toward z norm
            target_n = out.float().norm(dim=-1, keepdim=True).clamp(min=1e-6)
            moved = (out.float() + skew_step.float())
            out = (moved * (target_n / moved.norm(dim=-1, keepdim=True).clamp(min=1e-6))).to(x.dtype)
        return out


class RiemannianAdamW:
    """Hybrid Euclidean AdamW + Exact Stiefel Tangent-Projection & Newton-Schulz Retraction."""

    def __init__(
        self,
        params: Iterable[nn.Parameter],
        lr: float = 2e-4,
        betas: Tuple[float, float] = (0.9, 0.95),
        weight_decay: float = 0.01,
    ):
        plist = [p for p in params if p.requires_grad]
        stiefel_params = [p for p in plist if getattr(p, "_manifold", None) == "stiefel"]
        euclid_params = [p for p in plist if getattr(p, "_manifold", None) != "stiefel"]
        self.stiefel_params = stiefel_params
        self.euclid_opt = torch.optim.AdamW(euclid_params, lr=lr, betas=betas, weight_decay=weight_decay) if euclid_params else None
        self.stiefel_opt = torch.optim.AdamW(stiefel_params, lr=lr, betas=betas, weight_decay=0.0) if stiefel_params else None

    def zero_grad(self, set_to_none: bool = True) -> None:
        if self.euclid_opt is not None:
            self.euclid_opt.zero_grad(set_to_none=set_to_none)
        if self.stiefel_opt is not None:
            self.stiefel_opt.zero_grad(set_to_none=set_to_none)

    @torch.no_grad()
    def step(self) -> None:
        if self.euclid_opt is not None:
            self.euclid_opt.step()
        if self.stiefel_opt is not None:
            # Project gradient onto Stiefel tangent space Sym-removed: G <- G - W sym(W^T G)
            for p in self.stiefel_params:
                if p.grad is None:
                    continue
                W = stiefel_project(p.data.float(), n_iters=5)
                G = p.grad.data.float()
                if W.shape[0] >= W.shape[1]:
                    wtg = W.T @ G
                    sym = 0.5 * (wtg + wtg.T)
                    G_tan = G - W @ sym
                else:
                    gwt = G @ W.T
                    sym = 0.5 * (gwt + gwt.T)
                    G_tan = G - sym @ W
                p.grad.data.copy_(G_tan.to(p.grad.dtype))
            self.stiefel_opt.step()
            for p in self.stiefel_params:
                scale = getattr(p, "_stiefel_scale", 1.0)
                W_orth = stiefel_project(p.data.float(), n_iters=6) * scale
                p.data.copy_(W_orth.to(p.dtype))
