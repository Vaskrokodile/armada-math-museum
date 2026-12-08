"""Armada V6 Pure Non-Transformer Product-Manifold Architecture + O(1)-State CUDA-Graph Decoder + 5-Model Swarm Bus.

Zero softmax attention, zero T x T matrices, zero growing KV caches:
  - Sequence mixing: True O(1)-state Householder Delta-Product (chunkwise WY scan) + Surprise-Gated Fast MLP
  - Latent weights: 100x+ compressed MPO Tensor-Network Banks modulated by topos + Kuramoto synchrony
  - Geometry: Product Manifold H^{256}_{-kappa} (Lorentz) x S^{256}_{+1} (Stiefel/Sheaf) x T^{384} (Wave)
  - Dynamics: Causal O(T log T) Multi-Band Kuramoto Wave + Dynamic O(T*k) Cellular Sheaf Cohomology
  - Depth: Reversible Symplectic Deep Equilibrium Core with H^1-driven adaptive halting
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F
import torch.utils.checkpoint as cp

from core.delta_synapse import HouseholderDeltaSynapse
from core.kuramoto_wave import CausalKuramotoWaveEngine
from core.manifolds import RMSNorm, exact_rank2_cayley_apply, rms_norm, stiefel_project
from core.symplectic_deq import MultiScaleDilatedNCA, SymplecticCoreBlock
from core.tensor_network import MPOTensorWeightBank


@dataclass
class ArmadaV6Config:
    name: str = "ArmadaV6-PureNonTransformer-ProductManifold-MPO"
    vocab_size: int = 2048
    d_emb: int = 128
    d_model: int = 512
    d_hyp: Optional[int] = None
    d_sph: Optional[int] = None
    n_heads: Optional[int] = None
    head_dim: int = 64
    n_core_layers: int = 2
    k_loops_train: int = 12
    k_loops_max: int = 64
    reversible_checkpoint: bool = True
    # Kuramoto Spectral Wave
    olde_n_osc: int = 384
    olde_rank: int = 16
    # MPO 100x+ Tensor Network
    mpo_d_ff: Optional[int] = None
    mpo_chi: int = 20
    mpo_experts: int = 16
    # Sheaf Cohomology
    sheaf_stalks: int = 8
    sheaf_glue_steps: int = 3
    sheaf_n_prototypes: int = 64
    topos_ctx_dim: int = 64
    # Geometry & Fast Synapse
    cayley_rank: int = 16
    delta_fast_rank: int = 16
    # N-gram + NCA + Branch + JEPA
    nca_dilations: Tuple[int, ...] = (1, 2, 4)
    ngram_table_size: int = 4096
    ngram_dim: int = 64
    ngram_orders: Tuple[int, ...] = (2, 3, 4, 6)
    n_branches: int = 4
    branch_rank: int = 64
    jepa_weight: float = 0.05
    topos_h1_weight: float = 0.03
    eq_residual_weight: float = 0.01
    max_seq_len: int = 4096

    def __post_init__(self) -> None:
        if self.d_hyp is None and self.d_sph is None:
            self.d_hyp = self.d_model // 2
            self.d_sph = self.d_model - self.d_hyp
        elif self.d_hyp is None:
            assert self.d_sph is not None
            self.d_hyp = self.d_model - self.d_sph
        elif self.d_sph is None:
            self.d_sph = self.d_model - self.d_hyp
        if self.n_heads is None:
            assert self.d_model % self.head_dim == 0, (
                f"d_model={self.d_model} must be divisible by head_dim={self.head_dim}"
            )
            self.n_heads = self.d_model // self.head_dim
        if self.mpo_d_ff is None:
            self.mpo_d_ff = 8 * self.d_model
        assert self.d_hyp + self.d_sph == self.d_model
        assert self.n_heads * self.head_dim == self.d_model

    @classmethod
    def specialist_25m(cls, vocab_size: int = 4096, name: str = "ArmadaV6-Specialist-25M") -> "ArmadaV6Config":
        """22M-32M physical params (~27.5M) representing ~480M+ compressed effective params (>=17x)."""
        return cls(
            name=name,
            vocab_size=vocab_size,
            d_emb=256,
            d_model=768,
            d_hyp=384,
            d_sph=384,
            n_heads=12,
            head_dim=64,
            n_core_layers=2,
            k_loops_train=8,
            k_loops_max=48,
            reversible_checkpoint=True,
            olde_n_osc=384,
            olde_rank=16,
            mpo_d_ff=6144,
            mpo_chi=28,
            mpo_experts=8,
            sheaf_stalks=12,
            sheaf_glue_steps=3,
            sheaf_n_prototypes=96,
            topos_ctx_dim=64,
            cayley_rank=24,
            delta_fast_rank=16,
            ngram_table_size=4096,
            ngram_dim=64,
            n_branches=4,
            branch_rank=96,
        )

    @classmethod
    def flagship_150m(cls, vocab_size: int = 4096, name: str = "ArmadaV6-Flagship-150M") -> "ArmadaV6Config":
        """135M-165M physical params (~147M) representing ~2.4B+ compressed effective params (>=16x)."""
        return cls(
            name=name,
            vocab_size=vocab_size,
            d_emb=512,
            d_model=1536,
            d_hyp=768,
            d_sph=768,
            n_heads=24,
            head_dim=64,
            n_core_layers=3,
            k_loops_train=8,
            k_loops_max=64,
            reversible_checkpoint=True,
            olde_n_osc=768,
            olde_rank=24,
            mpo_d_ff=12288,
            mpo_chi=40,
            mpo_experts=8,
            sheaf_stalks=16,
            sheaf_glue_steps=3,
            sheaf_n_prototypes=128,
            topos_ctx_dim=96,
            cayley_rank=32,
            delta_fast_rank=24,
            ngram_table_size=8192,
            ngram_dim=64,
            n_branches=4,
            branch_rank=128,
        )


class FactorizedTiedEmbedding(nn.Module):
    def __init__(self, vocab_size: int, d_emb: int, d_model: int):
        super().__init__()
        self.emb_table = nn.Parameter(torch.randn(vocab_size, d_emb) * (1.0 / math.sqrt(d_emb)))
        self.w_in = nn.Parameter(torch.randn(d_model, d_emb) * 0.5)
        self.w_out = nn.Parameter(torch.randn(d_emb, d_model) * (1.0 / math.sqrt(d_model)))
        self.final_norm = RMSNorm(d_model)
        self.lm_head_emb: Optional[nn.Parameter] = None

    def embed(self, input_ids: torch.Tensor) -> torch.Tensor:
        return F.linear(F.embedding(input_ids, self.emb_table), self.w_in)

    def get_lm_emb(self) -> torch.Tensor:
        return self.lm_head_emb if self.lm_head_emb is not None else self.emb_table

    def logits(self, hidden: torch.Tensor, beta_h: Optional[torch.Tensor] = None) -> torch.Tensor:
        h = self.final_norm(hidden)
        proj = F.linear(h, self.w_out)
        z = F.linear(proj, self.get_lm_emb())
        if beta_h is not None:
            z = z * beta_h.unsqueeze(-1).to(z.dtype)
        return z

    @torch.no_grad()
    def untie_and_apply_pto_fold(self, fold_matrix_d_by_d: torch.Tensor) -> None:
        if self.lm_head_emb is None:
            self.lm_head_emb = nn.Parameter(self.emb_table.detach().clone())
        w64 = self.w_out.detach().to(torch.float64)
        m64 = fold_matrix_d_by_d.to(device=w64.device, dtype=torch.float64)
        self.w_out.data.copy_((w64 @ m64).to(self.w_out.dtype))


class UncertaintyAwareNGramPrior(nn.Module):
    """Multi-order (2,3,4,6) hash-projected N-gram prior with exact O(1) incremental ring step."""

    def __init__(self, table_size: int, d_ng: int, d_model: int, orders: Tuple[int, ...]):
        super().__init__()
        self.table_size = table_size
        self.orders = orders
        self.max_order = max(orders) if orders else 6
        self.tables = nn.ModuleList([nn.Embedding(table_size, d_ng) for _ in orders])
        for t in self.tables:
            nn.init.normal_(t.weight, std=0.01)
        self.proj = nn.Linear(d_ng * len(orders), d_model, bias=False)
        nn.init.normal_(self.proj.weight, std=0.25 / math.sqrt(max(1, d_ng * len(orders))))
        self.gate = nn.Linear(d_model, 1)
        self.out_scale = nn.Parameter(torch.tensor(0.30))

    def forward(self, input_ids: torch.Tensor, h0: torch.Tensor) -> torch.Tensor:
        B, T = input_ids.shape
        feats = []
        ids_long = input_ids.long()
        for idx, n in enumerate(self.orders):
            h_hash = torch.zeros((B, T), dtype=torch.long, device=input_ids.device)
            for lag in range(n):
                shifted = F.pad(ids_long[:, : T - lag], (lag, 0), value=0)
                h_hash = (h_hash * 1315423911 + shifted * (lag + 17)) % self.table_size
            feats.append(self.tables[idx](h_hash))
        ng_vec = self.proj(torch.cat(feats, dim=-1).to(h0.dtype))
        in_rms = h0.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        ng_normed = (rms_norm(ng_vec).float() * in_rms * torch.tanh(self.out_scale.float())).to(h0.dtype)
        trust = torch.sigmoid(self.gate(rms_norm(h0)))
        return h0 + trust * ng_normed

    @torch.no_grad()
    def step_with_window(self, cur_tok: torch.Tensor, win_buf: torch.Tensor, h0: torch.Tensor) -> torch.Tensor:
        B = cur_tok.shape[0]
        cur_col = cur_tok.long().view(B)
        full_hist = torch.cat([cur_col.unsqueeze(1), win_buf[:, :-1]], dim=1)
        feats = []
        for idx, n in enumerate(self.orders):
            h_hash = torch.zeros((B,), dtype=torch.long, device=cur_tok.device)
            for lag in range(n):
                h_hash = (h_hash * 1315423911 + full_hist[:, lag] * (lag + 17)) % self.table_size
            feats.append(self.tables[idx](h_hash))
        win_buf.copy_(full_hist)
        ng_vec = self.proj(torch.cat(feats, dim=-1).to(h0.dtype)).unsqueeze(1)
        in_rms = h0.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        ng_normed = (rms_norm(ng_vec).float() * in_rms * torch.tanh(self.out_scale.float())).to(h0.dtype)
        trust = torch.sigmoid(self.gate(rms_norm(h0)))
        return h0 + trust * ng_normed


class OscillatoryLoopClock(nn.Module):
    """Coupled multi-frequency loop phase clock scaled to input RMS so it is never drowned out."""

    def __init__(self, d_model: int, n_harmonics: int = 32):
        super().__init__()
        self.n_harmonics = n_harmonics
        self.omega = nn.Parameter(torch.exp(torch.linspace(math.log(0.25), math.log(4.0), n_harmonics)))
        self.phase0 = nn.Parameter(torch.zeros(n_harmonics))
        self.proj = nn.Linear(2 * n_harmonics, d_model, bias=False)
        nn.init.normal_(self.proj.weight, std=0.25 / math.sqrt(2 * n_harmonics))
        self.scale = nn.Parameter(torch.tensor(0.12))

    def prepare_table(self, k_max: int, dtype: torch.dtype) -> torch.Tensor:
        with torch.amp.autocast(device_type=self.omega.device.type, enabled=False):
            ks = torch.arange(1, k_max + 1, device=self.omega.device, dtype=torch.float32).unsqueeze(-1)
            ang = ks * self.omega.float().unsqueeze(0) + self.phase0.float().unsqueeze(0)
            cs = torch.cat([torch.cos(ang), torch.sin(ang)], dim=-1).to(dtype)
        return self.proj(cs)

    def forward(self, x: torch.Tensor, loop_idx: int, cached_table: Optional[torch.Tensor] = None) -> torch.Tensor:
        if cached_table is not None:
            raw = cached_table[loop_idx].view(1, 1, -1)
        else:
            with torch.amp.autocast(device_type=x.device.type, enabled=False):
                ang = float(loop_idx + 1) * self.omega.float() + self.phase0.float()
                cs = torch.cat([torch.cos(ang), torch.sin(ang)], dim=-1).to(x.dtype)
            raw = self.proj(cs).view(1, 1, -1)
        in_rms = x.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        delta = (rms_norm(raw).float() * in_rms * torch.tanh(self.scale.float())).to(x.dtype)
        return x + delta


class MathJEPAPredictor(nn.Module):
    """Active Continuous Latent World-Model & Multi-Step Rollout Energy Scorer."""

    def __init__(self, d_model: int):
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(d_model, d_model // 2),
            nn.SiLU(),
            nn.Linear(d_model // 2, d_model),
        )
        self.energy_head = nn.Linear(d_model, 1)

    def rollout_step(self, h: torch.Tensor) -> torch.Tensor:
        hn = rms_norm(h)
        return h + 0.5 * self.net(hn)

    def rollout(self, h0: torch.Tensor, n_steps: int = 4) -> Tuple[torch.Tensor, torch.Tensor]:
        """Execute continuous latent rollout without discrete tokens and score equilibrium energy."""
        h = h0
        for _ in range(n_steps):
            h = self.rollout_step(h)
        energy = self.energy_head(rms_norm(h)).squeeze(-1)
        return h, energy

    def forward(self, h_pre: torch.Tensor, h_post: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        w_dt = self.net[0].weight.dtype
        with torch.amp.autocast(device_type=h_pre.device.type, enabled=False):
            inp = F.normalize(h_pre.float(), dim=-1).to(w_dt)
            pred = F.normalize(self.net(inp).float(), dim=-1)
            target = F.normalize(h_post.detach().float(), dim=-1)
            cos = (pred * target).sum(dim=-1)
            surprise = 1.0 - cos
            e_pred = F.linear(
                rms_norm(h_post.float()),
                self.energy_head.weight.float(),
                self.energy_head.bias.float(),
            ).squeeze(-1)
            e_loss = F.mse_loss(e_pred, surprise.detach())
            loss = surprise.mean() + 0.1 * e_loss
        return loss, surprise.detach().mean()


class PolicyTemperatureField(nn.Module):
    """Normalized inverse-temperature field (never input-norm saturated)."""

    def __init__(self, d_model: int):
        super().__init__()
        self.proj = nn.Linear(d_model, 1)
        nn.init.normal_(self.proj.weight, std=0.05 / math.sqrt(d_model))
        nn.init.zeros_(self.proj.bias)

    def forward(self, h: torch.Tensor) -> torch.Tensor:
        with torch.amp.autocast(device_type=h.device.type, enabled=False):
            hf = rms_norm(h.float())
            logits = F.linear(
                hf,
                self.proj.weight.float(),
                self.proj.bias.float() if self.proj.bias is not None else None,
            ).squeeze(-1)
            return 0.5 + 1.5 * torch.sigmoid(logits - 0.6931)


class PrePostNonQuadraticBlock(nn.Module):
    """Non-quadratic entry/exit block using O(1)-state HouseholderDeltaSynapse + MPO Tensor Bank."""

    def __init__(self, cfg: ArmadaV6Config):
        super().__init__()
        self.norm1 = RMSNorm(cfg.d_model)
        self.delta_synapse = HouseholderDeltaSynapse(
            d_model=cfg.d_model, n_heads=cfg.n_heads, head_dim=cfg.head_dim,
            n_householder=2, fast_rank=cfg.delta_fast_rank, chunk_size=16,
        )
        self.norm2 = RMSNorm(cfg.d_model)
        syn_ctx_dim = cfg.topos_ctx_dim + 32
        self.mpo_bank = MPOTensorWeightBank(
            d_model=cfg.d_model, ctx_dim=syn_ctx_dim, chi=cfg.mpo_chi,
            n_experts=cfg.mpo_experts, virt_ff=cfg.mpo_d_ff,
        )
        self.ctx_lift = nn.Linear(cfg.d_model, syn_ctx_dim, bias=False)

    def forward(self, x: torch.Tensor, return_state: bool = False) -> Tuple[torch.Tensor, Optional[Dict[str, torch.Tensor]]]:
        h = self.norm1(x)
        if return_state:
            m_out, ds_state = self.delta_synapse(h, return_state=True)
        else:
            m_out, ds_state = self.delta_synapse(h, return_state=False), None
        x = x + m_out
        h2 = self.norm2(x)
        syn_ctx = self.ctx_lift(h2)
        x = x + self.mpo_bank(h2, syn_ctx)
        return x, ds_state

    @torch.no_grad()
    def step_with_state(
        self,
        x_step: torch.Tensor,
        pos_tensor: torch.Tensor,
        S_buf: torch.Tensor,
        W1_buf: torch.Tensor,
        W2_buf: torch.Tensor,
        accW1_buf: torch.Tensor,
        accW2_buf: torch.Tensor,
    ) -> torch.Tensor:
        h = self.norm1(x_step)
        m_out = self.delta_synapse.step_with_state(h, pos_tensor, S_buf, W1_buf, W2_buf, accW1_buf, accW2_buf)
        x = x_step + m_out
        h2 = self.norm2(x)
        syn_ctx = self.ctx_lift(h2)
        return x + self.mpo_bank(h2, syn_ctx)


class ArmadaV6Model(nn.Module):
    """Complete Armada V6 Pure Non-Transformer Product-Manifold Model (>100x MPO Compression)."""

    def __init__(self, cfg: Optional[ArmadaV6Config] = None):
        super().__init__()
        self.cfg = cfg or ArmadaV6Config()
        c = self.cfg

        self.embed = FactorizedTiedEmbedding(c.vocab_size, c.d_emb, c.d_model)
        self.ngram_prior = UncertaintyAwareNGramPrior(c.ngram_table_size, c.ngram_dim, c.d_model, c.ngram_orders)

        self.pre_block = PrePostNonQuadraticBlock(c)
        self.core_layers = nn.ModuleList([
            SymplecticCoreBlock(
                d_model=c.d_model,
                d_hyp=c.d_hyp,
                d_sph=c.d_sph,
                n_heads=c.n_heads,
                head_dim=c.head_dim,
                n_osc=c.olde_n_osc,
                osc_rank=c.olde_rank,
                mpo_chi=c.mpo_chi,
                mpo_experts=c.mpo_experts,
                mpo_d_ff=c.mpo_d_ff,
                sheaf_stalks=c.sheaf_stalks,
                sheaf_glue_steps=c.sheaf_glue_steps,
                ctx_dim=c.topos_ctx_dim,
                cayley_rank=c.cayley_rank,
                n_prototypes=c.sheaf_n_prototypes,
                fast_rank=c.delta_fast_rank,
            )
            for _ in range(c.n_core_layers)
        ])
        self.post_block = PrePostNonQuadraticBlock(c)
        self.spectral_carrier = CausalKuramotoWaveEngine(
            d_model=c.d_model, n_osc=c.olde_n_osc, rank=c.olde_rank, n_steps=1, dt=0.12, n_attractors=16
        )
        self.carrier_scale = nn.Parameter(torch.tensor(0.60))
        self.nca = MultiScaleDilatedNCA(c.d_model, dilations=c.nca_dilations)
        self.loop_clock = OscillatoryLoopClock(c.d_model)
        self.jepa = MathJEPAPredictor(c.d_model)
        self.pto_field = PolicyTemperatureField(c.d_model)

        self.branch_down = nn.Linear(c.d_model, c.n_branches * c.branch_rank, bias=False)
        self.branch_up = nn.Linear(c.n_branches * c.branch_rank, c.d_model, bias=False)
        nn.init.normal_(self.branch_up.weight, std=0.35 / math.sqrt(c.n_branches * c.branch_rank))

        # H^1 & convergence-aware adaptive halt head
        self.halt_head = nn.Linear(c.d_model + 2, 1)
        nn.init.normal_(self.halt_head.weight, std=0.05)
        nn.init.zeros_(self.halt_head.bias)

    def _run_one_symplectic_loop(
        self,
        q: torch.Tensor,
        p: torch.Tensor,
        u_inject: torch.Tensor,
        loop_idx_tensor: torch.Tensor,
        h1_prev: Optional[torch.Tensor],
        mu_stuck: Optional[torch.Tensor],
        repulsion_strength: float,
        compute_metrics: bool,
        loop_idx_int: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, Dict[str, torch.Tensor]]:
        cur_q = self.loop_clock(q, loop_idx_int)
        cur_p = p
        last_meta: Dict[str, torch.Tensor] = {}
        last_h1 = h1_prev
        last_ctx = q.new_zeros((q.shape[0], q.shape[1], self.cfg.topos_ctx_dim + 32))
        for blk in self.core_layers:
            cur_q, cur_p, last_h1, last_ctx, last_meta = blk(
                cur_q, cur_p, u_inject,
                h1_prev=last_h1,
                mu_stuck=mu_stuck,
                repulsion_strength=repulsion_strength,
                compute_metrics=compute_metrics,
                return_state=False,
            )
        cur_q = self.nca(cur_q)
        return cur_q, cur_p, last_h1, last_ctx, last_meta

    def _compute_halt_logit(
        self,
        q: torch.Tensor,
        h1_tok: torch.Tensor,
        dq_norm_tok: torch.Tensor,
    ) -> torch.Tensor:
        with torch.amp.autocast(device_type=q.device.type, enabled=False):
            qn = rms_norm(q.float())
            feats = torch.cat([qn, h1_tok.float().unsqueeze(-1), dq_norm_tok.float().unsqueeze(-1)], dim=-1)
            return F.linear(feats, self.halt_head.weight.float(), self.halt_head.bias.float()).squeeze(-1)

    def forward(
        self,
        input_ids: torch.Tensor,
        k_loops: Optional[int] = None,
        return_aux: bool = False,
        doc_mask: Optional[torch.Tensor] = None,
        mu_stuck: Optional[torch.Tensor] = None,
        repulsion_strength: float = 0.0,
        adaptive_halt: bool = False,
        halt_thresh: float = 0.85,
        h1_thresh: float = 0.25,
        dq_thresh: float = 0.50,
        swarm_feedback: Optional[torch.Tensor] = None,
    ) -> torch.Tensor | Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        _ = doc_mask  # Strictly O(1)-state causal mixers
        c = self.cfg
        K = int(k_loops if k_loops is not None else (c.k_loops_max if adaptive_halt else c.k_loops_train))

        use_ckpt = self.training and c.reversible_checkpoint and torch.is_grad_enabled()

        h_embed = self.embed.embed(input_ids)
        h = self.ngram_prior(input_ids, h_embed)
        if use_ckpt:
            def _pre_fn(x_in: torch.Tensor) -> torch.Tensor:
                out_pre, _ = self.pre_block(x_in, return_state=False)
                return out_pre
            h = cp.checkpoint(_pre_fn, h, use_reentrant=False)
        else:
            h, _ = self.pre_block(h, return_state=False)

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        if swarm_feedback is not None:
            # Optional latent bus nudge onto Hypersphere stalks
            q_hyp = q[..., : c.d_hyp]
            q_sph = F.normalize(q[..., c.d_hyp :].float() + 0.15 * swarm_feedback.float(), dim=-1).to(q.dtype)
            q = torch.cat([q_hyp, q_sph], dim=-1)

        h1_prev: Optional[torch.Tensor] = None
        h_pre_jepa = q
        q_prev_last = q
        last_meta: Dict[str, torch.Tensor] = {}
        last_ctx = q.new_zeros((q.shape[0], q.shape[1], c.topos_ctx_dim + 32))
        actual_loops = 0

        for l_idx in range(K):
            q_prev_last = q
            is_last = (l_idx == K - 1)
            need_m = return_aux and (is_last or adaptive_halt)
            if use_ckpt:
                dummy_h1 = h1_prev if h1_prev is not None else q.new_zeros((q.shape[0], q.shape[1]))
                has_prev = (l_idx > 0)

                def _step_fn(
                    q_i: torch.Tensor,
                    p_i: torch.Tensor,
                    u_i: torch.Tensor,
                    h1_i: torch.Tensor,
                    _l_idx: int = l_idx,
                    _has_prev: bool = has_prev,
                ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
                    cur_q = self.loop_clock(q_i, _l_idx)
                    cur_p = p_i
                    cur_h1: Optional[torch.Tensor] = h1_i if _has_prev else None
                    cur_ctx = q_i.new_zeros((q_i.shape[0], q_i.shape[1], c.topos_ctx_dim + 32))
                    for blk in self.core_layers:
                        cur_q, cur_p, cur_h1, cur_ctx, _ = blk(
                            cur_q, cur_p, u_i,
                            h1_prev=cur_h1,
                            mu_stuck=mu_stuck,
                            repulsion_strength=repulsion_strength,
                            compute_metrics=False,
                            return_state=False,
                        )
                    cur_q = self.nca(cur_q)
                    assert cur_h1 is not None
                    return cur_q, cur_p, cur_h1, cur_ctx

                q, p, h1_prev, last_ctx = cp.checkpoint(_step_fn, q, p, u_inject, dummy_h1, use_reentrant=False)
                if is_last and return_aux:
                    # One quick metric pass on final state for accurate aux metrics/losses
                    _, _, _, _, last_meta = self.core_layers[-1](
                        q, p, u_inject, h1_prev=h1_prev, mu_stuck=mu_stuck,
                        repulsion_strength=repulsion_strength, compute_metrics=True, return_state=False
                    )
            else:
                q, p, h1_prev, last_ctx, last_meta = self._run_one_symplectic_loop(
                    q, p, u_inject, q.new_tensor(l_idx), h1_prev, mu_stuck, repulsion_strength,
                    compute_metrics=need_m, loop_idx_int=l_idx,
                )

            actual_loops = l_idx + 1
            if l_idx == max(0, K // 2 - 1):
                h_pre_jepa = q

            if adaptive_halt and (not self.training) and l_idx >= 2 and h1_prev is not None:
                dq_tok = (q.float() - q_prev_last.float()).norm(dim=-1) / q.float().norm(dim=-1).clamp(min=1e-6)
                hp = torch.sigmoid(self._compute_halt_logit(q, h1_prev, dq_tok)).mean().item()
                if hp >= halt_thresh and float(h1_prev.mean().item()) <= h1_thresh and float(dq_tok.mean().item()) <= dq_thresh:
                    break

        h_post_jepa = q
        dq_final_tok = (q.float() - q_prev_last.float()).norm(dim=-1) / q.float().norm(dim=-1).clamp(min=1e-6)
        eq_res = (q.float() - q_prev_last.float()).pow(2).mean()

        h = q + self.branch_up(F.silu(self.branch_down(q)))
        if use_ckpt:
            def _post_fn(x_in: torch.Tensor) -> torch.Tensor:
                out_post, _ = self.post_block(x_in, return_state=False)
                return out_post
            h = cp.checkpoint(_post_fn, h, use_reentrant=False)
        else:
            h, _ = self.post_block(h, return_state=False)

        carrier_out, _ = self.spectral_carrier(h_embed, compute_metrics=False, return_state=False)
        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(self.carrier_scale.float())).to(h.dtype)

        beta_h = self.pto_field(h)
        logits = self.embed.logits(h, beta_h=beta_h)

        if not return_aux:
            return logits

        jepa_loss, jepa_surprise = self.jepa(h_pre_jepa, h_post_jepa)
        olde_energy = last_meta.get("lyap_energy", jepa_loss.new_zeros(()))
        order_param = last_meta.get("order_param", jepa_loss.new_zeros(()))
        topos_h1 = h1_prev.mean() if h1_prev is not None else jepa_loss.new_zeros(())

        h1_tok_for_halt = h1_prev if h1_prev is not None else q.new_zeros((q.shape[0], q.shape[1]))
        halt_logit = self._compute_halt_logit(q, h1_tok_for_halt, dq_final_tok)
        halt_prob = torch.sigmoid(halt_logit)
        halt_target = torch.exp(-2.0 * h1_tok_for_halt.detach() - 0.5 * dq_final_tok.detach()).clamp(0.05, 0.95)
        halt_loss = F.binary_cross_entropy_with_logits(halt_logit, halt_target)

        # NEVER penalize olde_energy.abs() here so .ebr contrastive margin loss trains true Lyapunov energy!
        aux_loss = (
            c.jepa_weight * jepa_loss
            + c.topos_h1_weight * topos_h1
            + c.eq_residual_weight * eq_res
            + 0.01 * halt_loss
        )
        return logits, {
            "aux_loss": aux_loss,
            "actual_loops": torch.tensor(actual_loops, device=h.device),
            "jepa_loss": jepa_loss.detach(),
            "jepa_surprise": jepa_surprise.detach(),
            "eq_residual": eq_res.detach(),
            "olde_order_param": order_param.detach(),
            "olde_energy": olde_energy.detach(),
            "topos_h1": topos_h1.detach(),
            "topos_h1_live": topos_h1,
            "topos_proto_entropy": last_meta.get("sheaf_proto_entropy", jepa_loss.new_zeros(())),
            "topos_heyting_live": last_meta.get("sheaf_heyting_omega_live"),
            "topos_section_live": last_meta.get("sheaf_glued_section_live"),
            "beta_mean": beta_h.detach().mean(),
            "halt_prob_mean": halt_prob.detach().mean(),
            "hidden_final": h.detach(),
            "hidden_live": h,
            "beta_h_live": beta_h,
            "h_pre_jepa": h_pre_jepa,
            "h_post_jepa": h_post_jepa,
            "olde_theta_live": last_meta.get("theta_final"),
            "olde_cluster_cos": last_meta.get("cluster_cos"),
            "olde_cluster_sin": last_meta.get("cluster_sin"),
            "olde_energy_per_seq": last_meta.get("energy_per_seq"),
            "olde_order_per_seq": last_meta.get("order_per_seq"),
            "hyp_kappa": self.core_layers[-1].hyperboloid.kappa().detach(),
        }

    def mpo_bond_parameters(self) -> List[nn.Parameter]:
        """Collect all compact MPO bond-core parameters for fast BondCoreTTT adaptation."""
        params: List[nn.Parameter] = []
        params.extend(self.pre_block.mpo_bank.bond_core_parameters())
        for blk in self.core_layers:
            params.extend(blk.mpo_bank.bond_core_parameters())
        params.extend(self.post_block.mpo_bank.bond_core_parameters())
        return params

    @torch.no_grad()
    def apply_pto_stage_c_fold(self, hidden_samples: torch.Tensor, ridge_lambda: float = 1e-2) -> float:
        H = self.embed.final_norm(hidden_samples.float()).reshape(-1, self.cfg.d_model)
        beta = self.pto_field(H).unsqueeze(-1)
        target = beta * H
        H64 = H.to(torch.float64)
        T64 = target.to(torch.float64)
        D = H64.shape[-1]
        gram = H64.T @ H64 + ridge_lambda * torch.eye(D, device=H.device, dtype=torch.float64)
        M_T = torch.linalg.solve(gram, H64.T @ T64)
        cos = F.cosine_similarity((H64 @ M_T).reshape(-1), T64.reshape(-1), dim=0).item()
        self.embed.untie_and_apply_pto_fold(M_T.T)
        self.pto_field.proj.weight.zero_()
        self.pto_field.proj.bias.zero_()
        return float(cos)

    def effective_param_count(self) -> int:
        """Honest compressed-operator parameter count (MPO virtual + Cayley SO(D) + Sheaf + Embedding).

        Never inflates 1D biases, norms, or scalar parameters; replaces only true factorized matrix
        operators with their virtual unfactored matrix sizes.
        """
        total = sum(p.numel() for p in self.parameters())
        eff = total

        # 1. Replace physical MPO core+bond matrices with virtual n_experts * 3 * d_model * virt_ff matrices
        mpo_mods = [self.pre_block.mpo_bank, *[b.mpo_bank for b in self.core_layers], self.post_block.mpo_bank]
        for m in mpo_mods:
            mpo_lin_phys = (
                m.mpo_gate.physical_params()
                + m.mpo_up.physical_params()
                + m.mpo_down.physical_params()
            )
            eff = eff - mpo_lin_phys + m.virtual_params

        # 2. Replace Woodbury Cayley low-rank U_base/V_base matrices with dense SO(d_sph) matrix capacity
        for blk in self.core_layers:
            c_mod = blk.cayley_sph
            cay_phys = c_mod.U_base.numel() + c_mod.V_base.numel()
            cay_virt = c_mod.d_model * c_mod.d_model
            if cay_virt > cay_phys:
                eff = eff - cay_phys + cay_virt

            # 3. Replace Sheaf edge_gen matrix with multi-edge SO(d_stalk) restriction operators
            sh = blk.sheaf
            n_edges = sh.n_intra + len(sh.causal_lags) + 1
            edge_phys = sh.edge_gen.weight.numel()
            edge_virt = sh.n_stalks * n_edges * sh.d_stalk * sh.d_stalk
            if edge_virt > edge_phys:
                eff = eff - edge_phys + edge_virt

        # 4. Factorized embedding matrix vs dense V x d_model embedding matrix
        emb_phys = self.embed.emb_table.numel() + self.embed.w_in.numel() + self.embed.w_out.numel()
        emb_virt = self.cfg.vocab_size * self.cfg.d_model
        if emb_virt > emb_phys:
            eff = eff - emb_phys + emb_virt

        return int(eff)

    def parameter_breakdown(self) -> Dict[str, Any]:
        total = sum(p.numel() for p in self.parameters())
        mpo_mods = [self.pre_block.mpo_bank, *[b.mpo_bank for b in self.core_layers], self.post_block.mpo_bank]
        mpo_phys = sum(sum(p.numel() for p in m.parameters()) for m in mpo_mods)
        mpo_virt = sum(m.virtual_params for m in mpo_mods)
        mpo_ratio = round(mpo_virt / max(1, mpo_phys), 2)

        # Static effective compressed operator count (no loop unrolling)
        eff_static = self.effective_param_count()
        static_ratio = round(eff_static / max(1, total), 2)

        # Effective whole-model params accounting for unrolled K_train loops over core MPO virtual space
        core_mpo_virt = sum(b.mpo_bank.virtual_params for b in self.core_layers)
        eff_total = (total - mpo_phys) + self.pre_block.mpo_bank.virtual_params + self.post_block.mpo_bank.virtual_params + self.cfg.k_loops_train * core_mpo_virt
        model_ratio = round(eff_total / max(1, total), 2)
        return {
            "name": self.cfg.name,
            "total_params": total,
            "total_M": round(total / 1e6, 2),
            "mpo_physical_params": mpo_phys,
            "mpo_virtual_params": mpo_virt,
            "mpo_compression_ratio": mpo_ratio,
            "effective_param_count": eff_static,
            "effective_static_M": round(eff_static / 1e6, 2),
            "effective_static_B": round(eff_static / 1e9, 3),
            "static_compression_ratio": static_ratio,
            "effective_total_params": eff_total,
            "effective_total_B": round(eff_total / 1e9, 3),
            "whole_model_compression_ratio": model_ratio,
        }


class ArmadaV6CUDAGraphDecoder:
    """Strictly O(1)-State Non-Quadratic CUDA-Graph 1-Token Decoder (ZERO KV caches!)."""

    def __init__(self, model: ArmadaV6Model, batch_size: int = 16, k_loops: int = 8):
        self.model = model
        self.cfg = model.cfg
        self.B = int(batch_size)
        self.K = int(k_loops)
        self.device = next(model.parameters()).device
        self.dtype = next(model.parameters()).dtype
        self.cur_pos: int = 0
        self.graph: Optional[torch.cuda.CUDAGraph] = None
        self.hoisted_ops: Dict[str, Any] = {}

        B, H, d = self.B, self.cfg.n_heads, self.cfg.head_dim
        K, L = self.K, self.cfg.n_core_layers
        slots = K * L
        fast_r = self.model.pre_block.delta_synapse.fast_rank
        n_osc = self.cfg.olde_n_osc
        n_stk = self.cfg.sheaf_stalks
        d_stk = self.cfg.d_sph // n_stk
        max_sheaf_lag = self.model.core_layers[0].sheaf.max_lag

        # Static constant-size buffers (independent of max sequence length!)
        self.static_tok = torch.zeros((B, 1), dtype=torch.long, device=self.device)
        self.static_pos = torch.zeros((1,), dtype=torch.long, device=self.device)
        self.static_logits = torch.zeros((B, 1, self.cfg.vocab_size), dtype=self.dtype, device=self.device)
        self.ngram_win = torch.zeros((B, self.model.ngram_prior.max_order), dtype=torch.long, device=self.device)

        def _delta_state_dict(n_s: int) -> Dict[str, torch.Tensor]:
            return {
                "S": torch.zeros((n_s, B, H, d, d), dtype=torch.float32, device=self.device),
                "W1": torch.zeros((n_s, B, H, fast_r, d), dtype=torch.float32, device=self.device),
                "W2": torch.zeros((n_s, B, H, d, fast_r), dtype=torch.float32, device=self.device),
                "acc1": torch.zeros((n_s, B, H, fast_r, d), dtype=torch.float32, device=self.device),
                "acc2": torch.zeros((n_s, B, H, d, fast_r), dtype=torch.float32, device=self.device),
            }

        self.pre_ds = _delta_state_dict(1)
        self.core_ds = _delta_state_dict(slots)
        self.post_ds = _delta_state_dict(1)

        self.core_z_re = torch.zeros((slots, B, n_osc), dtype=torch.float32, device=self.device)
        self.core_z_im = torch.zeros((slots, B, n_osc), dtype=torch.float32, device=self.device)
        self.carrier_z_re = torch.zeros((B, n_osc), dtype=torch.float32, device=self.device)
        self.carrier_z_im = torch.zeros((B, n_osc), dtype=torch.float32, device=self.device)
        self.core_sheaf_ring = torch.zeros((slots, B, max_sheaf_lag, n_stk, d_stk), dtype=self.dtype, device=self.device)
        self.core_hyp_ring = torch.zeros((slots, B, 4, self.cfg.d_hyp), dtype=self.dtype, device=self.device)
        self.core_nca_ring = torch.zeros((K, B, self.model.nca.max_lag, self.cfg.d_model), dtype=self.dtype, device=self.device)
        self.h1_prev_buf = torch.zeros((B, 1), dtype=torch.float32, device=self.device)

    @torch.no_grad()
    def _hoist_ops(self) -> None:
        m = self.model
        dt = self.dtype
        clk = m.loop_clock.prepare_table(max(self.K, self.cfg.k_loops_max), dt)
        k_ops = [b.kuramoto.prepare_operators(dt) for b in m.core_layers]
        c_ops = [b.cayley_sph.prepare_base_operator(dt) for b in m.core_layers]
        car_op = m.spectral_carrier.prepare_operators(dt)
        if not self.hoisted_ops:
            self.hoisted_ops = {
                "clock": clk.clone(),
                "kuramoto": [tuple(t.clone() for t in op) for op in k_ops],
                "cayley": [tuple(t.clone() for t in op) for op in c_ops],
                "carrier": tuple(t.clone() for t in car_op),
            }
        else:
            # In-place update preserves exact GPU pointers for captured CUDAGraph!
            self.hoisted_ops["clock"].copy_(clk)
            for dst_t, src_t in zip(self.hoisted_ops["kuramoto"], k_ops):
                for d_el, s_el in zip(dst_t, src_t):
                    d_el.copy_(s_el)
            for dst_t, src_t in zip(self.hoisted_ops["cayley"], c_ops):
                for d_el, s_el in zip(dst_t, src_t):
                    d_el.copy_(s_el)
            for d_el, s_el in zip(self.hoisted_ops["carrier"], car_op):
                d_el.copy_(s_el)

    @torch.no_grad()
    def reset_cache(self) -> None:
        self.cur_pos = 0
        self.static_pos.zero_()
        self.ngram_win.zero_()
        for dd in (self.pre_ds, self.core_ds, self.post_ds):
            for v in dd.values():
                v.zero_()
        d_h = self.cfg.head_dim
        eye_d = torch.eye(d_h, device=self.device, dtype=torch.float32).view(1, 1, d_h, d_h)

        def _init_S(ds_mod: HouseholderDeltaSynapse, buf: torch.Tensor) -> None:
            sc = torch.sigmoid(ds_mod.s_init_raw.float()).view(1, self.cfg.n_heads, 1, 1)
            buf.copy_((eye_d * sc).expand(self.B, -1, -1, -1))

        _init_S(self.model.pre_block.delta_synapse, self.pre_ds["S"][0])
        self.pre_ds["W1"][0].copy_(self.model.pre_block.delta_synapse.W1_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
        self.pre_ds["W2"][0].copy_(self.model.pre_block.delta_synapse.W2_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
        L = len(self.model.core_layers)
        for l_idx in range(self.K):
            for j, blk in enumerate(self.model.core_layers):
                sl = l_idx * L + j
                _init_S(blk.delta_synapse, self.core_ds["S"][sl])
                self.core_ds["W1"][sl].copy_(blk.delta_synapse.W1_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
                self.core_ds["W2"][sl].copy_(blk.delta_synapse.W2_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
                self.core_z_re[sl].copy_(blk.kuramoto.z_init_re.float().unsqueeze(0).expand(self.B, -1))
                self.core_z_im[sl].copy_(blk.kuramoto.z_init_im.float().unsqueeze(0).expand(self.B, -1))
        _init_S(self.model.post_block.delta_synapse, self.post_ds["S"][0])
        self.post_ds["W1"][0].copy_(self.model.post_block.delta_synapse.W1_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
        self.post_ds["W2"][0].copy_(self.model.post_block.delta_synapse.W2_init.float().unsqueeze(0).expand(self.B, -1, -1, -1))
        self.carrier_z_re.copy_(self.model.spectral_carrier.z_init_re.float().unsqueeze(0).expand(self.B, -1))
        self.carrier_z_im.copy_(self.model.spectral_carrier.z_init_im.float().unsqueeze(0).expand(self.B, -1))
        self.core_sheaf_ring.zero_()
        self.core_hyp_ring.zero_()
        self.core_nca_ring.zero_()
        self.h1_prev_buf.zero_()

    @torch.no_grad()
    def refresh_weights(self) -> None:
        self._hoist_ops()

    @torch.no_grad()
    def prefill(self, input_ids: torch.Tensor) -> torch.Tensor:
        self.reset_cache()
        self._hoist_ops()
        m = self.model
        c = self.cfg
        B, Tp = input_ids.shape
        assert B == self.B

        h_embed = m.embed.embed(input_ids)
        n_hist = min(Tp, self.ngram_win.shape[1])
        if n_hist > 0:
            self.ngram_win[:, :n_hist].copy_(torch.flip(input_ids[:, Tp - n_hist : Tp], dims=[1]))
        h = m.ngram_prior(input_ids, h_embed)

        h, ds_pre = m.pre_block(h, return_state=True)
        for k_s, arr in (("S", "S"), ("W1", "W1"), ("W2", "W2"), ("acc_W1", "acc1"), ("acc_W2", "acc2")):
            self.pre_ds[arr][0].copy_(ds_pre[k_s])

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        h1_prev: Optional[torch.Tensor] = None
        L = len(m.core_layers)
        max_lag_sheaf = m.core_layers[0].sheaf.max_lag
        max_lag_nca = m.nca.max_lag

        for l_idx in range(self.K):
            q = m.loop_clock(q, l_idx, cached_table=self.hoisted_ops["clock"])
            for j, blk in enumerate(m.core_layers):
                slot = l_idx * L + j
                # Capture incoming wave_out tails before/via _compute_force parity
                qn = blk.norm_q(q)
                m_out, ds_c = blk.delta_synapse(qn, return_state=True)
                for ks, ka in (("S", "S"), ("W1", "W1"), ("W2", "W2"), ("acc_W1", "acc1"), ("acc_W2", "acc2")):
                    self.core_ds[ka][slot].copy_(ds_c[ks])
                wave_in = qn + m_out + blk.u_proj(u_inject)
                wave_out, olde_info = blk.kuramoto(wave_in, cached_ops=self.hoisted_ops["kuramoto"][j], compute_metrics=False, return_state=True)
                self.core_z_re[slot].copy_(olde_info["z_re_last"])
                self.core_z_im[slot].copy_(olde_info["z_im_last"])

                wh = wave_out[:, :, : blk.d_hyp]
                n_h = min(Tp, 4)
                if n_h > 0:
                    self.core_hyp_ring[slot, :, 4 - n_h :, :].copy_(wh[:, Tp - n_h : Tp, :])
                ws = wave_out[:, :, blk.d_hyp :].view(B, Tp, c.sheaf_stalks, blk.sheaf.d_stalk)
                n_s = min(Tp, max_lag_sheaf)
                if n_s > 0:
                    self.core_sheaf_ring[slot, :, max_lag_sheaf - n_s :, :, :].copy_(ws[:, Tp - n_s : Tp, :, :])

                # Run full block cleanly matching eager forward
                q, p, h1_prev, _, _ = blk(
                    q, p, u_inject, h1_prev=h1_prev,
                    cached_kuramoto=self.hoisted_ops["kuramoto"][j],
                    cached_cayley=self.hoisted_ops["cayley"][j],
                    compute_metrics=False, return_state=False,
                )

            q_norm_tail = rms_norm(q)
            n_nca = min(Tp, max_lag_nca)
            if n_nca > 0:
                self.core_nca_ring[l_idx, :, max_lag_nca - n_nca :, :].copy_(q_norm_tail[:, Tp - n_nca : Tp, :])
            q = m.nca(q)

        if h1_prev is not None:
            self.h1_prev_buf.copy_(h1_prev[:, -1:].float())

        h = q + m.branch_up(F.silu(m.branch_down(q)))
        h, ds_post = m.post_block(h, return_state=True)
        for ks, ka in (("S", "S"), ("W1", "W1"), ("W2", "W2"), ("acc_W1", "acc1"), ("acc_W2", "acc2")):
            self.post_ds[ka][0].copy_(ds_post[ks])

        carrier_out, c_info = m.spectral_carrier(
            h_embed, cached_ops=self.hoisted_ops["carrier"], compute_metrics=False, return_state=True
        )
        self.carrier_z_re.copy_(c_info["z_re_last"])
        self.carrier_z_im.copy_(c_info["z_im_last"])
        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

        self.cur_pos = Tp
        self.static_pos.fill_(Tp)
        beta_last = m.pto_field(h[:, -1:, :])
        return m.embed.logits(h[:, -1:, :], beta_h=beta_last).squeeze(1)

    @torch.no_grad()
    def _decode_one_step_impl(self) -> None:
        m = self.model
        ops = self.hoisted_ops
        pos = self.static_pos
        L = len(m.core_layers)

        h_embed = m.embed.embed(self.static_tok)
        h = m.ngram_prior.step_with_window(self.static_tok, self.ngram_win, h_embed)
        h = m.pre_block.step_with_state(
            h, pos, self.pre_ds["S"][0], self.pre_ds["W1"][0], self.pre_ds["W2"][0],
            self.pre_ds["acc1"][0], self.pre_ds["acc2"][0],
        )

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        h1_cur: Optional[torch.Tensor] = self.h1_prev_buf

        for l_idx in range(self.K):
            q = m.loop_clock(q, l_idx, cached_table=ops["clock"])
            for j, blk in enumerate(m.core_layers):
                slot = l_idx * L + j
                use_prev = h1_cur if (l_idx > 0 or j > 0) else None
                q, p, h1_next, _ = blk.step_with_state(
                    q, p, u_inject, pos, use_prev,
                    self.core_ds["S"][slot], self.core_ds["W1"][slot], self.core_ds["W2"][slot],
                    self.core_ds["acc1"][slot], self.core_ds["acc2"][slot],
                    self.core_z_re[slot], self.core_z_im[slot],
                    self.core_sheaf_ring[slot], self.core_hyp_ring[slot],
                    ops["kuramoto"][j], ops["cayley"][j],
                )
                h1_cur = h1_next
            q = m.nca.step_with_cache(q, self.core_nca_ring[l_idx])

        self.h1_prev_buf.copy_(h1_cur.float())
        h = q + m.branch_up(F.silu(m.branch_down(q)))
        h = m.post_block.step_with_state(
            h, pos, self.post_ds["S"][0], self.post_ds["W1"][0], self.post_ds["W2"][0],
            self.post_ds["acc1"][0], self.post_ds["acc2"][0],
        )
        carrier_out, _ = m.spectral_carrier.step_with_state(h_embed, self.carrier_z_re, self.carrier_z_im, ops["carrier"])
        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

        beta_h = m.pto_field(h)
        self.static_logits.copy_(m.embed.logits(h, beta_h=beta_h))

    @torch.no_grad()
    def capture(self) -> None:
        self._hoist_ops()
        self.reset_cache()
        self.static_tok.zero_()
        self.static_pos.zero_()
        s = torch.cuda.Stream(device=self.device)
        s.wait_stream(torch.cuda.current_stream(self.device))
        with torch.cuda.stream(s):
            for _ in range(3):
                self._decode_one_step_impl()
        torch.cuda.current_stream(self.device).wait_stream(s)

        g = torch.cuda.CUDAGraph()
        with torch.cuda.graph(g):
            self._decode_one_step_impl()
        self.graph = g
        self.reset_cache()

    @torch.no_grad()
    def step(self, next_tokens: torch.Tensor) -> torch.Tensor:
        if self.graph is None and self.device.type == "cuda":
            self.capture()
        self.static_tok.copy_(next_tokens.view(self.B, 1))
        self.static_pos.fill_(self.cur_pos)
        if self.graph is not None:
            self.graph.replay()
        else:
            self._decode_one_step_impl()
        self.cur_pos += 1
        return self.static_logits.squeeze(1)

    @torch.no_grad()
    def generate_batch(
        self,
        prompt_ids: torch.Tensor,
        max_new_tokens: int = 96,
        temperature: float = 0.0,
        eos_id: int = 2,
    ) -> Tuple[torch.Tensor, int]:
        if self.graph is None and self.device.type == "cuda":
            self.capture()
        next_logits = self.prefill(prompt_ids)
        B = prompt_ids.shape[0]
        finished = torch.zeros((B,), dtype=torch.bool, device=self.device)
        out_tokens: List[torch.Tensor] = []

        for _ in range(max_new_tokens):
            nxt = next_logits.argmax(dim=-1) if temperature <= 1e-4 else torch.multinomial(
                F.softmax(next_logits.float() / temperature, dim=-1), num_samples=1
            ).squeeze(-1)
            nxt = torch.where(finished, torch.full_like(nxt, eos_id), nxt)
            out_tokens.append(nxt)
            finished = finished | (nxt == eos_id)
            if bool(finished.all().item()):
                break
            next_logits = self.step(nxt)

        gen = torch.stack(out_tokens, dim=1) if out_tokens else torch.empty((B, 0), dtype=torch.long, device=self.device)
        return torch.cat([prompt_ids, gen], dim=1), gen.shape[1]


class ArmadaV6SwarmBus(nn.Module):
    """Heterogeneous 5-Model Latent-Space Inter-Model Sheaf Bus + Adversarial Falsifier Signal.

    Supports both homogeneous (`d_model=512, d_sph=256`) and heterogeneous fleets (e.g. 4 x
    `specialist_25m` with `d_model=768, d_sph=384` + 1 x `flagship_150m` with `d_model=1536, d_sph=768`)
    via Stiefel-initialized Riemannian projections onto the shared `bus_dim` sheaf stalk.
    """

    def __init__(
        self,
        d_model: int | Sequence[int] = 512,
        d_sph: int | Sequence[int] = 256,
        bus_dim: int = 64,
        n_models: int = 5,
        d_models: Optional[Sequence[int]] = None,
        d_sphs: Optional[Sequence[int]] = None,
    ):
        super().__init__()
        if d_models is not None:
            in_dims = [int(x) for x in d_models]
        elif isinstance(d_model, (list, tuple)):
            in_dims = [int(x) for x in d_model]
        else:
            in_dims = [int(d_model)] * int(n_models)

        if d_sphs is not None:
            sph_dims = [int(x) for x in d_sphs]
        elif isinstance(d_sph, (list, tuple)):
            sph_dims = [int(x) for x in d_sph]
        else:
            sph_dims = [int(d_sph)] * len(in_dims)

        assert len(in_dims) == len(sph_dims) and len(in_dims) >= 2, (
            f"SwarmBus requires >= 2 models with matching d_models/d_sphs, got {in_dims} vs {sph_dims}"
        )
        self.n_models = len(in_dims)
        self.d_models = tuple(in_dims)
        self.d_sphs = tuple(sph_dims)
        self.bus_dim = int(bus_dim)

        self.proj_in = nn.ModuleList([nn.Linear(d_in, self.bus_dim, bias=False) for d_in in self.d_models])
        for pi in self.proj_in:
            with torch.no_grad():
                w = stiefel_project(torch.randn_like(pi.weight))
                pi.weight.copy_(w)

        self.edge_gen = nn.Linear(2 * self.bus_dim, 2 * self.bus_dim, bias=True)
        nn.init.normal_(self.edge_gen.weight, std=0.05)
        nn.init.zeros_(self.edge_gen.bias)

        self.proj_out = nn.ModuleList([nn.Linear(self.bus_dim, ds, bias=False) for ds in self.d_sphs])
        for po in self.proj_out:
            with torch.no_grad():
                w = stiefel_project(torch.randn_like(po.weight)) * (0.35 / math.sqrt(max(1, self.bus_dim)))
                po.weight.copy_(w)

    @classmethod
    def from_models(cls, models: Sequence["ArmadaV6Model"], bus_dim: int = 128) -> "ArmadaV6SwarmBus":
        return cls(
            d_models=[m.cfg.d_model for m in models],
            d_sphs=[m.cfg.d_sph for m in models],
            bus_dim=bus_dim,
            n_models=len(models),
        )

    def forward(self, model_hiddens: Sequence[torch.Tensor]) -> Dict[str, Any]:
        """Couple M co-resident (possibly heterogeneous) model states `[B, T, D_i]` in `bus_dim` sheaf space."""
        assert len(model_hiddens) == self.n_models
        stalks = [F.normalize(self.proj_in[i](rms_norm(h)).float(), dim=-1) for i, h in enumerate(model_hiddens)]
        S = torch.stack(stalks, dim=2)  # [B, T, M, bus_dim]

        # Provers (0..M-2) minimize consensus H^1; Falsifier (M-1) maximizes adversarial H^1 challenge
        prover_mean = F.normalize(S[:, :, :-1, :].mean(dim=2, keepdim=True), dim=-1)
        deltas_prover = S[:, :, :-1, :] - prover_mean
        h1_consensus = deltas_prover.pow(2).sum(dim=-1).mean()

        # Exact SO(bus_dim) transport between Falsifier (idx M-1) and Prover consensus
        f_stalk = S[:, :, -1, :]
        p_cen = prover_mean.squeeze(2)
        pair = torch.cat([f_stalk, p_cen], dim=-1).to(self.edge_gen.weight.dtype)
        ab = 0.25 * torch.tanh(self.edge_gen(pair).float())
        a, b = ab.chunk(2, dim=-1)
        f_trans = exact_rank2_cayley_apply(f_stalk, a, b)
        h1_adversarial = (f_trans - p_cen).pow(2).sum(dim=-1).mean()

        # Glued latent feedback per model onto its own Hypersphere stalks S^{d_sph_i - 1}
        glued_target = F.normalize(p_cen - 0.15 * (f_trans - p_cen), dim=-1)
        feedbacks = [self.proj_out[i](glued_target.to(self.proj_out[i].weight.dtype)) for i in range(self.n_models)]

        return {
            "swarm_h1_consensus": h1_consensus,
            "swarm_h1_adversarial": h1_adversarial,
            "feedbacks": feedbacks,
        }
