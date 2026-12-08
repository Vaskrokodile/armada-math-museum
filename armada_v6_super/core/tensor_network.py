"""100x+ Compressed Context-Modulated Matrix Product Operator (MPO) Tensor Networks for Armada V6.

Factorizes large virtual operators W_virt in R^{d_in x d_out} (e.g. 512 <-> 4096) as a 4-core
Matrix Product Operator with dynamic, context-modulated inter-core bond matrices M_b(c) in R^{chi x chi}.
Each token and reasoning loop synthesizes a distinct high-rank algebraic operator without ever
materializing the virtual matrix, achieving >100x compression with bounded RMSNorm residual scale.
"""

from __future__ import annotations

import math
from typing import List, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from core.manifolds import rms_norm


_CANONICAL_4D_FACTORS: dict[int, Tuple[int, int, int, int]] = {
    512: (4, 4, 4, 8),
    768: (4, 4, 6, 8),
    1024: (4, 4, 8, 8),
    1536: (4, 6, 8, 8),
    2048: (4, 8, 8, 8),
    3072: (6, 8, 8, 8),
    4096: (8, 8, 8, 8),
    6144: (8, 8, 8, 12),
    8192: (8, 8, 8, 16),
    12288: (8, 8, 12, 16),
    16384: (8, 8, 16, 16),
}


def factorize_4d(n: int) -> Tuple[int, int, int, int]:
    """Deterministically factorize integer `n >= 1` into a balanced 4-tuple `(d0, d1, d2, d3)`."""
    n = int(n)
    if n < 1:
        raise ValueError(f"factorize_4d expects positive integer, got {n}")
    if n in _CANONICAL_4D_FACTORS:
        return _CANONICAL_4D_FACTORS[n]
    primes: List[int] = []
    rem = n
    d = 2
    while d * d <= rem:
        while rem % d == 0:
            primes.append(d)
            rem //= d
        d += 1
    if rem > 1:
        primes.append(rem)
    buckets = [1, 1, 1, 1]
    for p in sorted(primes, reverse=True):
        idx = min(range(4), key=lambda i: buckets[i])
        buckets[idx] *= p
    buckets.sort()
    res = (buckets[0], buckets[1], buckets[2], buckets[3])
    assert math.prod(res) == n
    return res


class DynamicMPOLinear(nn.Module):
    """4-core Matrix Product Operator with E-expert context-modulated bond bridges."""

    def __init__(
        self,
        in_dims: Tuple[int, int, int, int],
        out_dims: Tuple[int, int, int, int],
        chi: int = 20,
        n_experts: int = 16,
    ):
        super().__init__()
        self.in_dims = tuple(in_dims)
        self.out_dims = tuple(out_dims)
        self.d_in = math.prod(self.in_dims)
        self.d_out = math.prod(self.out_dims)
        self.chi = int(chi)
        self.n_experts = int(n_experts)

        r = [1, self.chi, self.chi, self.chi, 1]
        self.cores = nn.ParameterList()
        # Variance-preserving Xavier-style tensor-train init across 4 cores
        for k in range(4):
            shape = (r[k], self.in_dims[k], self.out_dims[k], r[k + 1])
            fan_in = r[k] * self.in_dims[k]
            fan_out = self.out_dims[k] * r[k + 1]
            std = math.sqrt(2.0 / (fan_in + fan_out)) * (0.85 if k in (1, 2) else 1.0)
            self.cores.append(nn.Parameter(torch.randn(shape) * std))

        # Expert bond bridges inserted on internal bonds (b=0,1,2) of dimension chi x chi:
        # M_k(token) = I + 0.5 * sum_e w_e(token) * bond_delta[k, e]
        self.bond_deltas = nn.Parameter(torch.randn(3, self.n_experts, self.chi, self.chi) * (0.05 / math.sqrt(self.chi)))

    def physical_params(self) -> int:
        return sum(p.numel() for p in self.parameters())

    def bond_parameters(self) -> List[nn.Parameter]:
        """Expose compact bond bridges for fast per-problem TTT plasticity (~10-40K params)."""
        return [self.bond_deltas]

    def forward(self, x: torch.Tensor, expert_weights: Optional[torch.Tensor] = None) -> torch.Tensor:
        """Contract `x` (`[..., d_in]`) through 4 MPO cores modulated by `expert_weights` (`[..., E]`)."""
        lead_shape = x.shape[:-1]
        N = math.prod(lead_shape)
        chi = self.chi
        xf = x.reshape(N, self.d_in)

        # Compute dynamic bond matrices [N, chi, chi] for all 3 internal bonds cleanly
        bonds: Optional[torch.Tensor] = None
        if expert_weights is not None:
            ew = expert_weights.reshape(N, self.n_experts).to(x.dtype)  # [N, E]
            # bd: [3, E, chi*chi] -> [3, N, chi, chi]
            bd_flat = self.bond_deltas.reshape(3, self.n_experts, chi * chi).to(x.dtype)
            # Contract E: einsum("ne,kex->knx")
            bonds = torch.einsum("ne,kex->knx", ew, bd_flat).reshape(3, N, chi, chi)

        i0, i1, i2, i3 = self.in_dims
        o0, o1, o2, o3 = self.out_dims

        # State invariant before core k:
        # H has shape [N, out_accum, r_k, i_k, in_rem]
        # Start k=0: out_accum=1, r_0=1, in_rem=i1*i2*i3
        H = xf.reshape(N, 1, 1, i0, i1 * i2 * i3)

        out_dims_list = [o0, o1, o2, o3]
        in_rem_list = [i1 * i2 * i3, i2 * i3, i3, 1]
        r_list = [1, chi, chi, chi, 1]

        out_accum = 1
        for k in range(4):
            rk = r_list[k]
            ik = self.in_dims[k]
            ok = out_dims_list[k]
            rk1 = r_list[k + 1]
            rem = in_rem_list[k]

            # Permute to [N, out_accum, in_rem, rk * ik]
            H_perm = H.permute(0, 1, 4, 2, 3).reshape(N * out_accum * rem, rk * ik)
            W_k = self.cores[k].reshape(rk * ik, ok * rk1).to(x.dtype)
            Y = torch.matmul(H_perm, W_k).reshape(N, out_accum, rem, ok, rk1)

            if k < 3:
                # Apply dynamic bond bridge I + 0.5 * M_k on r_{k+1}
                # Bring N to front and rk1 to last: [N, out_accum * rem * ok, rk1]
                Y_b = Y.permute(0, 1, 3, 2, 4).reshape(N, out_accum * ok * rem, rk1)
                if bonds is not None:
                    # Residual identity + modulated bond step keeps exact near-identity stability
                    Y_b = Y_b + 0.5 * torch.bmm(Y_b, bonds[k])
                # Reshape to next loop state: [N, out_accum * ok, rk1, i_{k+1}, next_rem]
                next_i = self.in_dims[k + 1]
                next_rem = in_rem_list[k + 1]
                H = Y_b.reshape(N, out_accum * ok, rem, rk1).permute(0, 1, 3, 2).reshape(
                    N, out_accum * ok, rk1, next_i, next_rem
                )
                out_accum = out_accum * ok
            else:
                # k == 3: rk1 == 1, rem == 1 -> [N, out_accum * o3]
                H = Y.permute(0, 1, 3, 2, 4).reshape(N, out_accum * ok)

        return H.reshape(*lead_shape, self.d_out)


class MPOTensorWeightBank(nn.Module):
    """100x+ Compressed Virtual SwiGLU Tensor-Network Bank (d_model -> virt_ff -> d_model x E experts).

    Factorizes virtual operators cleanly for any `d_model` (512, 768, 1536, ...), with output RMSNorm
    + bounded tanh(gamma) residual gate eliminating V5's 428x norm explosion.
    """

    def __init__(
        self,
        d_model: int = 512,
        ctx_dim: int = 96,
        chi: int = 20,
        n_experts: int = 16,
        virt_ff: Optional[int] = None,
        in_dims: Optional[Tuple[int, int, int, int]] = None,
        out_dims: Optional[Tuple[int, int, int, int]] = None,
    ):
        super().__init__()
        self.d_model = int(d_model)
        self.virt_ff = int(virt_ff) if virt_ff is not None else 8 * self.d_model
        self.chi = int(chi)
        self.n_experts = int(n_experts)
        self.virtual_params = self.n_experts * 3 * self.d_model * self.virt_ff

        in_f = tuple(in_dims) if in_dims is not None else factorize_4d(self.d_model)
        out_f = tuple(out_dims) if out_dims is not None else factorize_4d(self.virt_ff)
        assert len(in_f) == 4 and math.prod(in_f) == self.d_model, (
            f"in_dims {in_f} must be 4-tuple with product {self.d_model}"
        )
        assert len(out_f) == 4 and math.prod(out_f) == self.virt_ff, (
            f"out_dims {out_f} must be 4-tuple with product {self.virt_ff}"
        )
        self.in_dims = in_f
        self.out_dims = out_f

        self.mpo_gate = DynamicMPOLinear(in_f, out_f, chi=self.chi, n_experts=self.n_experts)
        self.mpo_up = DynamicMPOLinear(in_f, out_f, chi=self.chi, n_experts=self.n_experts)
        self.mpo_down = DynamicMPOLinear(out_f, in_f, chi=self.chi, n_experts=self.n_experts)

        self.router = nn.Linear(d_model + ctx_dim, n_experts, bias=True)
        self.osc_phase_mod = nn.Linear(ctx_dim, n_experts, bias=True)
        nn.init.normal_(self.router.weight, std=0.02)
        nn.init.zeros_(self.router.bias)
        nn.init.normal_(self.osc_phase_mod.weight, std=0.05)
        nn.init.zeros_(self.osc_phase_mod.bias)

        # Bounded output gain keeps MPO output strictly commensurate with residual stream
        self.gamma_raw = nn.Parameter(torch.tensor(0.35))
        # Optional TTT bond-core modulation delta (adapted per problem and kept merged!)
        self.ttt_bond_bias = nn.Parameter(torch.zeros(n_experts))

    def bond_core_parameters(self) -> List[nn.Parameter]:
        """Parameters adapted by BondCoreTTTSkillAdapter during test-time training."""
        return [
            self.mpo_gate.bond_deltas,
            self.mpo_up.bond_deltas,
            self.mpo_down.bond_deltas,
            self.ttt_bond_bias,
            self.gamma_raw,
        ]

    def forward(self, x: torch.Tensor, syn_ctx: torch.Tensor) -> torch.Tensor:
        route_in = torch.cat([rms_norm(x), syn_ctx], dim=-1)
        logits = self.router(route_in).float() + self.ttt_bond_bias.float()
        alpha = F.softmax(logits, dim=-1) * float(self.n_experts)
        phase_mod = 1.0 + 0.35 * torch.cos(self.osc_phase_mod(syn_ctx).float())
        weights = (alpha * phase_mod).to(x.dtype)

        g = F.silu(self.mpo_gate(x, weights))
        u = self.mpo_up(x, weights)
        raw = self.mpo_down(g * u, weights)
        # Smooth RMS cap + bounded learnable gain: never exceeds ~1.5x residual scale
        in_rms = x.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        normed = rms_norm(raw).float() * in_rms
        gain = torch.tanh(self.gamma_raw.float())
        return (normed * gain).to(x.dtype)
