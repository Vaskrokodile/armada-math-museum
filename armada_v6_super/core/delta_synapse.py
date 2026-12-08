"""True O(1)-State Non-Quadratic Householder Delta-Product + Surprise-Gated Nonlinear Fast-Weight Memory.

Zero T x T attention matrices, zero growing KV buffers:
  1. Multi-step (n_h=2) chained Householder Delta-Rule update:
       S_t = alpha_t * prod_{j=1..2} (I - beta_{t,j} k_{t,j} k_{t,j}^T) S_{t-1} + ...
     allowing negative eigenvalues for exact NC^1 group/parity/scope state tracking, computed in
     O(T * C * d) via chunkwise lower-triangular WY parallel solve in FP32.
  2. Surprise-gated 2-layer Nonlinear Fast-Weight MLP (SynapticFastMLP) updated at chunk boundaries
     using exact prediction error ||v - W2 silu(W1 k)||, with 100% branchless CUDAGraph parity.
"""

from __future__ import annotations

import math
from typing import Dict, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from core.manifolds import rms_norm


class HouseholderDeltaSynapse(nn.Module):
    """Exact O(T) training / O(1)-state decode Multi-Step Householder Delta-Product + Fast MLP Memory."""

    def __init__(
        self,
        d_model: int = 512,
        n_heads: int = 8,
        head_dim: int = 64,
        n_householder: int = 2,
        fast_rank: int = 16,
        chunk_size: int = 16,
    ):
        super().__init__()
        assert n_heads * head_dim == d_model
        assert n_householder == 2, "Chunked WY kernel expects n_householder=2 chained reflections"
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.n_householder = n_householder
        self.fast_rank = fast_rank
        self.chunk_size = chunk_size

        # Combined projection for q (D), k1 (D), k2 (D), v1 (D), v2 (D), out_gate (D)
        self.qkv_og = nn.Linear(d_model, 6 * d_model, bias=False)
        # Gates: beta1 (H), beta2 (H), alpha (H), surprise_gate (H)
        self.gates = nn.Linear(d_model, 4 * n_heads, bias=True)
        with torch.no_grad():
            self.gates.bias.zero_()
            # alpha bias -> slow heads up to ~0.9975 for long-range unitary transport
            self.gates.bias[2 * n_heads : 3 * n_heads].copy_(torch.linspace(1.5, 6.0, n_heads))
            # beta1, beta2 bias -> 2.0 * sigmoid(0.0) = 1.0 (spans full [0, 2.0] Householder SO(d) angles)
            self.gates.bias[: 2 * n_heads].fill_(0.0)
            # surprise_gate bias
            self.gates.bias[3 * n_heads :].fill_(-1.0)

        self.s_init_raw = nn.Parameter(torch.zeros(n_heads))
        self.q_bias = nn.Parameter(torch.randn(n_heads, head_dim) * (0.20 / math.sqrt(head_dim)))
        self.fast_eta = nn.Parameter(torch.full((n_heads,), -2.5))
        self.fast_decay = nn.Parameter(torch.full((n_heads,), 3.0))
        self.fast_scale = nn.Parameter(torch.full((n_heads,), -1.0))
        # Meta-learned non-zero fast-weight initialization breaks the W1=W2=0 saddle point
        self.W1_init = nn.Parameter(torch.randn(n_heads, fast_rank, head_dim) * (0.15 / math.sqrt(head_dim)))
        self.W2_init = nn.Parameter(torch.randn(n_heads, head_dim, fast_rank) * (0.15 / math.sqrt(fast_rank)))
        self.out_scale = nn.Parameter(torch.tensor(0.45))
        self.o_proj = nn.Linear(d_model, d_model, bias=False)

    def _fast_mlp_readout_and_grad(
        self,
        W1: torch.Tensor,  # [B, H, r, d]
        W2: torch.Tensor,  # [B, H, d, r]
        q: torch.Tensor,   # [B, H, L, d]
        k1: torch.Tensor,  # [B, H, L, d]
        v1: torch.Tensor,  # [B, H, L, d]
        s_gate: torch.Tensor,  # [B, H, L, 1]
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Parallel chunk evaluation of 2-layer fast MLP readout and Hebbian-delta updates in FP32."""
        # Readout: y_fast = W2 silu(W1 q) -> [B, H, L, d]
        hq = F.silu(torch.matmul(q, W1.transpose(-1, -2)))  # [B, H, L, r]
        y_fast = torch.matmul(hq, W2.transpose(-1, -2))     # [B, H, L, d]

        # Associative prediction at k1 -> measure surprise error e = v1 - pred
        z1 = torch.matmul(k1, W1.transpose(-1, -2))         # [B, H, L, r]
        sig_z = torch.sigmoid(z1)
        hk = z1 * sig_z                                      # silu(z1)
        dsilu = sig_z * (1.0 + z1 * (1.0 - sig_z))
        pred_v = torch.matmul(hk, W2.transpose(-1, -2))     # [B, H, L, d]
        err = v1 - pred_v                                    # [B, H, L, d]
        err_rms = err.pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt().clamp(max=4.0)
        eta = F.softplus(self.fast_eta.float()).view(1, self.n_heads, 1, 1) * 0.1
        scale_w = eta * s_gate * err_rms                     # [B, H, L, 1]
        weighted_err = scale_w * err                         # [B, H, L, d]

        # Accumulated updates over L tokens in chunk
        inv_L = 1.0 / max(1, k1.shape[2])
        dW2 = torch.matmul(weighted_err.transpose(-1, -2), hk) * inv_L  # [B, H, d, r]
        dh = torch.matmul(weighted_err, W2) * dsilu                      # [B, H, L, r]
        dW1 = torch.matmul(dh.transpose(-1, -2), k1) * inv_L            # [B, H, r, d]
        return y_fast, dW1, dW2

    @staticmethod
    def _norm_cap_fast_weights(W1: torch.Tensor, W2: torch.Tensor, max_norm: float = 4.0) -> Tuple[torch.Tensor, torch.Tensor]:
        n1 = W1.flatten(-2).norm(dim=-1, keepdim=True).unsqueeze(-1).clamp(min=1e-6)
        n2 = W2.flatten(-2).norm(dim=-1, keepdim=True).unsqueeze(-1).clamp(min=1e-6)
        W1 = W1 * torch.clamp(max_norm / n1, max=1.0)
        W2 = W2 * torch.clamp(max_norm / n2, max=1.0)
        return W1, W2

    def forward(
        self,
        x: torch.Tensor,
        doc_mask: Optional[torch.Tensor] = None,
        return_state: bool = False,
    ) -> torch.Tensor | Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        """O(T * C * d) chunkwise WY parallel forward pass with zero T x T matrix."""
        B, T, D = x.shape
        H, d = self.n_heads, self.head_dim
        C = self.chunk_size
        orig_dtype = x.dtype

        proj = self.qkv_og(x).view(B, T, 6, H, d)
        q_raw, k1_raw, k2_raw, v1_raw, v2_raw, og = [proj[:, :, i].transpose(1, 2) for i in range(6)]
        g_raw = self.gates(x).view(B, T, 4, H)
        beta1_raw, beta2_raw, alpha_raw, sg_raw = [g_raw[:, :, i].transpose(1, 2) for i in range(4)]

        # Pad sequence right to multiple of chunk_size C so every chunk has fixed shape C
        pad_t = (C - (T % C)) % C
        if pad_t > 0:
            q_raw = F.pad(q_raw, (0, 0, 0, pad_t))
            k1_raw = F.pad(k1_raw, (0, 0, 0, pad_t))
            k2_raw = F.pad(k2_raw, (0, 0, 0, pad_t))
            v1_raw = F.pad(v1_raw, (0, 0, 0, pad_t))
            v2_raw = F.pad(v2_raw, (0, 0, 0, pad_t))
            beta1_raw = F.pad(beta1_raw, (0, pad_t))
            beta2_raw = F.pad(beta2_raw, (0, pad_t))
            alpha_raw = F.pad(alpha_raw, (0, pad_t), value=10.0)  # alpha -> ~1.0
            sg_raw = F.pad(sg_raw, (0, pad_t), value=-10.0)

        T_pad = T + pad_t
        n_chunks = T_pad // C

        with torch.amp.autocast(device_type=x.device.type, enabled=False):
            q = F.normalize(F.silu(q_raw.float()) + self.q_bias.float().view(1, H, 1, d), dim=-1)
            k1 = F.normalize(F.silu(k1_raw.float()), dim=-1)
            k2 = F.normalize(F.silu(k2_raw.float()), dim=-1)
            v1 = v1_raw.float()
            v2 = v2_raw.float()

            # Zero out padded write strength so padded tail leaves state untouched
            if pad_t > 0:
                valid_mask = torch.cat([
                    torch.ones((1, 1, T), device=x.device, dtype=torch.float32),
                    torch.zeros((1, 1, pad_t), device=x.device, dtype=torch.float32),
                ], dim=-1)
            else:
                valid_mask = None

            beta1 = 2.0 * torch.sigmoid(beta1_raw.float())
            beta2 = 2.0 * torch.sigmoid(beta2_raw.float())
            alpha = 0.05 + 0.95 * torch.sigmoid(alpha_raw.float())
            s_gate = torch.sigmoid(sg_raw.float()).unsqueeze(-1)
            if valid_mask is not None:
                beta1 = beta1 * valid_mask
                beta2 = beta2 * valid_mask
                s_gate = s_gate * valid_mask.unsqueeze(-1)

            s_init_scale = torch.sigmoid(self.s_init_raw.float()).view(1, H, 1, 1)
            S = (torch.eye(d, device=x.device, dtype=torch.float32).view(1, 1, d, d) * s_init_scale).expand(B, H, d, d).clone()
            W1 = self.W1_init.float().unsqueeze(0).expand(B, -1, -1, -1).clone()
            W2 = self.W2_init.float().unsqueeze(0).expand(B, -1, -1, -1).clone()

            M = 2 * C
            tril_strict = torch.tril(torch.ones((M, M), device=x.device, dtype=torch.float32), diagonal=-1)
            tril_incl = torch.tril(torch.ones((M, M), device=x.device, dtype=torch.float32), diagonal=0)
            eye_M = torch.eye(M, device=x.device, dtype=torch.float32)
            decay_f = torch.sigmoid(self.fast_decay.float()).view(1, H, 1, 1)
            f_scale = torch.sigmoid(self.fast_scale.float()).view(1, H, 1, 1) * 0.5

            out_chunks = []
            for c_idx in range(n_chunks):
                sl = slice(c_idx * C, (c_idx + 1) * C)
                qc = q[:, :, sl]
                k1c, k2c = k1[:, :, sl], k2[:, :, sl]
                v1c, v2c = v1[:, :, sl], v2[:, :, sl]
                b1c, b2c = beta1[:, :, sl], beta2[:, :, sl]
                ac = alpha[:, :, sl]
                sgc = s_gate[:, :, sl]

                # Interleave sub-steps [k1, k2] along M = 2*C
                k_m = torch.stack([k1c, k2c], dim=3).reshape(B, H, M, d)
                v_m = torch.stack([v1c, v2c], dim=3).reshape(B, H, M, d)
                b_m = torch.stack([b1c, b2c], dim=3).reshape(B, H, M)
                ones_c = torch.ones_like(ac)
                g_step = torch.stack([torch.log(ac.clamp(min=1e-4)), torch.zeros_like(ac)], dim=3).reshape(B, H, M)
                g_cum = g_step.cumsum(dim=-1)  # <= 0, shape [B, H, M]

                # exp_diff[m, r] = exp(g_cum[m] - g_cum[r]) for r <= m (clamped <= 0)
                diff = (g_cum.unsqueeze(-1) - g_cum.unsqueeze(-2)).clamp(min=-30.0, max=0.0)
                exp_diff = torch.exp(diff)

                # Lower-triangular WY system A U = R
                # A_{m,r} = delta_{m,r} + b_m[m] * exp_diff[m, r] * (k_m[m] . k_m[r]) for m > r
                kk = torch.matmul(k_m, k_m.transpose(-1, -2))
                A = eye_M + (b_m.unsqueeze(-1) * exp_diff * kk) * tril_strict

                # R_m = b_m[m] * (v_m[m] - exp(g_cum[m]) * (S @ k_m[m]))
                Sk = torch.matmul(k_m, S.transpose(-1, -2))  # [B, H, M, d] (note row-vec: (S @ k^T)^T = k @ S^T)
                exp_g = torch.exp(g_cum).unsqueeze(-1)       # [B, H, M, 1]
                R = b_m.unsqueeze(-1) * (v_m - exp_g * Sk)   # [B, H, M, d]

                U = torch.linalg.solve_triangular(A, R, upper=False, unitriangular=True)  # [B, H, M, d]

                # Readout at odd sub-steps m = 2*t + 1 (after BOTH Householder reflections of token t):
                # y_t = exp(g_{2t+1}) * (qc[t] @ S^T) + sum_{r <= 2t+1} exp(g_{2t+1} - g_r) * (k_r . q_t) * U_r
                kq = torch.matmul(qc, k_m.transpose(-1, -2))  # [B, H, C, M]
                odd_exp_diff = exp_diff[:, :, 1::2, :]         # [B, H, C, M]
                odd_mask = tril_incl[1::2, :]                  # [C, M]
                delta_read = torch.matmul((kq * odd_exp_diff * odd_mask), U)  # [B, H, C, d]
                base_read = exp_g[:, :, 1::2, :] * torch.matmul(qc, S.transpose(-1, -2))
                y_delta = base_read + delta_read

                # Nonlinear Surprise-Gated Fast-MLP readout + chunk update
                y_fast, dW1, dW2 = self._fast_mlp_readout_and_grad(W1, W2, qc, k1c, v1c, sgc)
                y_c = y_delta + f_scale * y_fast
                out_chunks.append(y_c)

                # Propagate exact S_end to next chunk: S_new = exp(g_last)*S + sum_r exp(g_last - g_r) U_r k_r^T
                # Wait: only propagate up to ACTUAL last token if this is the padded final chunk and return_state=True!
                if c_idx == n_chunks - 1 and pad_t > 0:
                    last_valid_m = 2 * (T - c_idx * C) - 1
                    g_end = g_cum[:, :, last_valid_m]  # [B, H]
                    diff_end = (g_end.unsqueeze(-1) - g_cum[:, :, : last_valid_m + 1]).clamp(min=-30.0, max=0.0)
                    w_end = torch.exp(diff_end).unsqueeze(-1) * U[:, :, : last_valid_m + 1, :]
                    S = torch.exp(g_end).view(B, H, 1, 1) * S + torch.matmul(
                        w_end.transpose(-1, -2), k_m[:, :, : last_valid_m + 1, :]
                    )
                    # Partial chunk: accumulate fast weights without committing chunk end yet!
                    rem_t = T - c_idx * C
                    _, dW1_rem, dW2_rem = self._fast_mlp_readout_and_grad(
                        W1, W2, qc[:, :, :rem_t], k1c[:, :, :rem_t], v1c[:, :, :rem_t], sgc[:, :, :rem_t]
                    )
                    acc_W1 = dW1_rem * (float(rem_t) / float(C))
                    acc_W2 = dW2_rem * (float(rem_t) / float(C))
                else:
                    g_end = g_cum[:, :, -1]  # [B, H]
                    diff_end = (g_end.unsqueeze(-1) - g_cum).clamp(min=-30.0, max=0.0)
                    w_end = torch.exp(diff_end).unsqueeze(-1) * U
                    S = torch.exp(g_end).view(B, H, 1, 1) * S + torch.matmul(w_end.transpose(-1, -2), k_m)
                    W1, W2 = self._norm_cap_fast_weights(decay_f * W1 + dW1, decay_f * W2 + dW2)
                    acc_W1 = torch.zeros_like(W1)
                    acc_W2 = torch.zeros_like(W2)

            out_all = torch.cat(out_chunks, dim=2)[:, :, :T, :]  # [B, H, T, d]
            out_flat = out_all.transpose(1, 2).contiguous().view(B, T, D)

        raw_y = self.o_proj((out_flat.float() * torch.sigmoid(og.float()).transpose(1, 2).contiguous().view(B, T, D)).to(orig_dtype))
        in_rms = x.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        y = (rms_norm(raw_y).float() * in_rms * torch.tanh(self.out_scale.float())).to(orig_dtype)
        if not return_state:
            return y
        return y, {
            "S": S,
            "W1": W1,
            "W2": W2,
            "acc_W1": acc_W1 if pad_t > 0 else torch.zeros_like(W1),
            "acc_W2": acc_W2 if pad_t > 0 else torch.zeros_like(W2),
        }

    @torch.no_grad()
    def step_with_state(
        self,
        x_step: torch.Tensor,       # [B, 1, D]
        pos_tensor: torch.Tensor,   # scalar GPU index [1] or int tensor
        S_buf: torch.Tensor,        # [B, H, d, d] fp32
        W1_buf: torch.Tensor,       # [B, H, r, d] fp32
        W2_buf: torch.Tensor,       # [B, H, d, r] fp32
        accW1_buf: torch.Tensor,    # [B, H, r, d] fp32
        accW2_buf: torch.Tensor,    # [B, H, d, r] fp32
    ) -> torch.Tensor:
        """Exact branchless O(1)-state 1-token CUDA-Graph step matching chunked forward()."""
        B, _, D = x_step.shape
        H, d = self.n_heads, self.head_dim
        C = self.chunk_size
        orig_dtype = x_step.dtype

        proj = self.qkv_og(x_step).view(B, 1, 6, H, d)
        q_raw, k1_raw, k2_raw, v1_raw, v2_raw, og = [proj[:, 0, i] for i in range(6)]
        g_raw = self.gates(x_step).view(B, 1, 4, H)[:, 0]  # [B, 4, H]

        with torch.amp.autocast(device_type=x_step.device.type, enabled=False):
            q = F.normalize(F.silu(q_raw.float()) + self.q_bias.float().view(1, H, d), dim=-1)      # [B, H, d]
            k1 = F.normalize(F.silu(k1_raw.float()), dim=-1)
            k2 = F.normalize(F.silu(k2_raw.float()), dim=-1)
            v1 = v1_raw.float()
            v2 = v2_raw.float()
            beta1 = (2.0 * torch.sigmoid(g_raw[:, 0].float())).view(B, H, 1)
            beta2 = (2.0 * torch.sigmoid(g_raw[:, 1].float())).view(B, H, 1)
            alpha = (0.05 + 0.95 * torch.sigmoid(g_raw[:, 2].float())).view(B, H, 1, 1)
            s_gate = torch.sigmoid(g_raw[:, 3].float()).view(B, H, 1, 1)

            # Sub-step 1 (with alpha decay): S <- alpha * S + u1 k1^T
            S_dec = alpha * S_buf
            Sk1 = torch.einsum("bhod,bhd->bho", S_dec, k1)
            u1 = beta1 * (v1 - Sk1)
            S_mid = S_dec + torch.einsum("bho,bhd->bhod", u1, k1)

            # Sub-step 2 (gamma=1): S <- S_mid + u2 k2^T
            Sk2 = torch.einsum("bhod,bhd->bho", S_mid, k2)
            u2 = beta2 * (v2 - Sk2)
            S_new = S_mid + torch.einsum("bho,bhd->bhod", u2, k2)
            S_buf.copy_(S_new)

            y_delta = torch.einsum("bhod,bhd->bho", S_new, q)  # [B, H, d]

            # Nonlinear Fast-MLP readout & chunk accumulation
            y_fast, dW1_step, dW2_step = self._fast_mlp_readout_and_grad(
                W1_buf, W2_buf, q.unsqueeze(2), k1.unsqueeze(2), v1.unsqueeze(2), s_gate
            )
            f_scale = (torch.sigmoid(self.fast_scale.float()) * 0.5).view(1, H, 1)
            y_tot = (y_delta + f_scale * y_fast.squeeze(2)).reshape(B, 1, D)

            # Exact chunk boundary commit without host sync
            inv_C = 1.0 / float(C)
            new_acc1 = accW1_buf + dW1_step * inv_C
            new_acc2 = accW2_buf + dW2_step * inv_C
            is_end = ((pos_tensor + 1) % C == 0).to(torch.float32).view(1, 1, 1, 1)
            decay_f = torch.sigmoid(self.fast_decay.float()).view(1, H, 1, 1)
            W1_cand, W2_cand = self._norm_cap_fast_weights(decay_f * W1_buf + new_acc1, decay_f * W2_buf + new_acc2)
            W1_buf.copy_(is_end * W1_cand + (1.0 - is_end) * W1_buf)
            W2_buf.copy_(is_end * W2_cand + (1.0 - is_end) * W2_buf)
            accW1_buf.copy_((1.0 - is_end) * new_acc1)
            accW2_buf.copy_((1.0 - is_end) * new_acc2)

        og_flat = og.reshape(B, 1, D).float()
        raw_y = self.o_proj((y_tot * torch.sigmoid(og_flat)).to(orig_dtype))
        in_rms = x_step.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        return (rms_norm(raw_y).float() * in_rms * torch.tanh(self.out_scale.float())).to(orig_dtype)
