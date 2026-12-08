"""Armada-vLLM High-Throughput Non-Transformer Serving Engine & FastAPI Server.

Replaces Transformer O(T * L * H) growing KV-caches with O(1) constant-size
dynamical state slots in PagedRecurrentStatePool, executes 1-token decode via
BucketedCUDAGraphRunner across power-of-two batch buckets [1..256], schedules
hundreds of concurrent subagent streams via ContinuousBatchScheduler, coordinates
5 co-resident models via ArmadaV6SwarmBus consensus decoding, and supports live
non-restarting BondCoreTTT + CISPO + 4-Zone Nullspace + MultiverseGrad updates.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from pathlib import Path
import json
import threading
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple
import uuid

from fastapi import FastAPI, HTTPException
from pydantic import BaseModel, Field, ValidationError
from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse
from starlette.routing import Route
import torch
import torch.nn as nn
import torch.nn.functional as F

from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model, ArmadaV6SwarmBus
from core.delta_synapse import HouseholderDeltaSynapse
from core.manifolds import RiemannianAdamW, rms_norm
from core.tokenizer_v6 import ArmadaV6Tokenizer
from rl.generalization_engine import (
    BondCoreTTTSkillAdapter,
    DualFieldPTOTrainer,
    GeneralizationMultiverseGradEngine,
    PersistentZoneReplayBank,
)


DEFAULT_BUCKETS: Tuple[int, ...] = (1, 4, 8, 16, 32, 64, 128, 256)
DEFAULT_MODEL_NAMES: Tuple[str, ...] = (
    "spec_nt_25m",
    "spec_comb_25m",
    "spec_graph_25m",
    "spec_phys_25m",
    "flagship_150m",
)
_CUDA_DEVICE_LOCK = threading.RLock()


def _auto_max_slots(device: torch.device) -> int:
    """Choose 512 slots on 40-48GB class GPUs and 64 slots on smaller local GPUs."""
    if device.type != "cuda":
        return 64
    total_gb = torch.cuda.get_device_properties(device).total_memory / (1024**3)
    return 512 if total_gb >= 30.0 else 64


class ArmadaDSLCodec:
    """Lightweight deterministic DSL/byte token codec for Armada V6 vocabularies."""

    PAD_ID = 0
    BOS_ID = 1
    EOS_ID = 2
    UNK_ID = 3
    BYTE_OFFSET = 4

    def __init__(self, vocab_size: int = 2048, tokenizer: Optional[Any] = None):
        self.vocab_size = int(vocab_size)
        if tokenizer is not None:
            self.tokenizer = tokenizer
        elif self.vocab_size >= 268:
            self.tokenizer = ArmadaV6Tokenizer(vocab_size=self.vocab_size)
        else:
            self.tokenizer = None

    def encode(self, text: str, add_bos: bool = True) -> List[int]:
        if self.tokenizer is not None and hasattr(self.tokenizer, "encode"):
            ids = list(self.tokenizer.encode(text))
            return [int(t) % self.vocab_size for t in ids]
        raw = text.encode("utf-8", errors="replace")
        span = max(1, self.vocab_size - self.BYTE_OFFSET)
        ids = [self.BOS_ID] if (add_bos and self.vocab_size > self.BOS_ID) else []
        for b in raw:
            ids.append(self.BYTE_OFFSET + (b % span))
        return ids or [self.BOS_ID % self.vocab_size]

    def decode(self, token_ids: Sequence[int]) -> str:
        if self.tokenizer is not None and hasattr(self.tokenizer, "decode"):
            return str(self.tokenizer.decode(list(token_ids)))
        chars: List[int] = []
        dsl_tokens: List[str] = []
        has_printable = False
        for tid in token_ids:
            t = int(tid)
            if t in (self.PAD_ID, self.BOS_ID, self.EOS_ID):
                continue
            if self.BYTE_OFFSET <= t < self.BYTE_OFFSET + 256:
                b = t - self.BYTE_OFFSET
                if 32 <= b <= 126 or b in (9, 10, 13):
                    has_printable = True
                    chars.append(b)
                else:
                    dsl_tokens.append(f"<tok:{t}>")
            else:
                dsl_tokens.append(f"<dsl:{t}>")
        if has_printable and not dsl_tokens:
            return bytes(chars).decode("utf-8", errors="replace")
        if chars and dsl_tokens:
            return bytes(chars).decode("utf-8", errors="replace") + " " + " ".join(dsl_tokens)
        if dsl_tokens:
            return " ".join(dsl_tokens)
        return " ".join(f"#{int(t)}" for t in token_ids if int(t) not in (self.PAD_ID, self.BOS_ID, self.EOS_ID))


def _sample_next_tokens(
    logits: torch.Tensor,
    temperature: float | torch.Tensor = 0.0,
    top_p: float = 1.0,
) -> torch.Tensor:
    """Sample `[B]` token indices from `[B, V]` logits with scalar OR per-branch `[B]` temperature (NaN-safe)."""
    clean_logits = torch.nan_to_num(logits.float(), nan=0.0, posinf=30.0, neginf=-30.0)
    if isinstance(temperature, torch.Tensor):
        temp_t = temperature.to(device=clean_logits.device, dtype=torch.float32).view(-1)
        if temp_t.numel() != clean_logits.shape[0]:
            temp_t = temp_t[:1].expand(clean_logits.shape[0])
        greedy_mask = temp_t <= 1e-4
        safe_t = temp_t.clamp(min=1e-4).unsqueeze(-1)
        scaled = (clean_logits / safe_t).clamp(-50.0, 50.0)
    else:
        if float(temperature) <= 1e-4:
            return clean_logits.argmax(dim=-1)
        greedy_mask = None
        scaled = (clean_logits / float(temperature)).clamp(-50.0, 50.0)

    if 0.0 < top_p < 1.0:
        sorted_logits, sorted_idx = torch.sort(scaled, descending=True, dim=-1)
        sorted_probs = F.softmax(sorted_logits, dim=-1)
        cum_probs = torch.cumsum(sorted_probs, dim=-1)
        remove = (cum_probs - sorted_probs) > float(top_p)
        remove[..., 0] = False
        sorted_logits = sorted_logits.masked_fill(remove, float("-inf"))
        probs = F.softmax(sorted_logits, dim=-1)
        probs = torch.nan_to_num(probs, nan=0.0, posinf=0.0, neginf=0.0).clamp(min=0.0)
        row_sum = probs.sum(dim=-1, keepdim=True)
        probs = torch.where(row_sum > 1e-12, probs / row_sum.clamp(min=1e-12), torch.full_like(probs, 1.0 / probs.shape[-1]))
        picked = torch.multinomial(probs, num_samples=1)
        sampled = sorted_idx.gather(-1, picked).squeeze(-1)
    else:
        probs = F.softmax(scaled, dim=-1)
        probs = torch.nan_to_num(probs, nan=0.0, posinf=0.0, neginf=0.0).clamp(min=0.0)
        row_sum = probs.sum(dim=-1, keepdim=True)
        probs = torch.where(row_sum > 1e-12, probs / row_sum.clamp(min=1e-12), torch.full_like(probs, 1.0 / probs.shape[-1]))
        sampled = torch.multinomial(probs, num_samples=1).squeeze(-1)

    if greedy_mask is not None:
        sampled = torch.where(greedy_mask, clean_logits.argmax(dim=-1), sampled)
    return sampled


class PagedRecurrentStatePool:
    """Constant-size O(1) GPU state slot pool replacing Transformer O(T*L*H) KV caches.

    Pre-allocates fixed dynamical state buffers on GPU for `max_slots` independent
    streams and supports instant zero-recompute D2D `fork_slot(src_slot, dst_slots)`.
    """

    def __init__(
        self,
        model: ArmadaV6Model,
        max_slots: Optional[int] = None,
        k_loops: Optional[int] = None,
        device: Optional[torch.device] = None,
        dtype: Optional[torch.dtype] = None,
    ):
        self.model = model
        self.cfg = model.cfg
        p0 = next(model.parameters())
        self.device = device or p0.device
        self.dtype = dtype or p0.dtype
        self.max_slots = int(max_slots if max_slots is not None else _auto_max_slots(self.device))
        self.K = int(k_loops if k_loops is not None else self.cfg.k_loops_train)
        self.L = len(model.core_layers)
        self.slots_KL = self.K * self.L

        self.H = self.cfg.n_heads
        self.d_h = self.cfg.head_dim
        self.fast_r = model.pre_block.delta_synapse.fast_rank
        self.n_osc = self.cfg.olde_n_osc
        self.n_stk = self.cfg.sheaf_stalks
        self.d_stk = self.cfg.d_sph // self.n_stk
        self.max_sheaf_lag = model.core_layers[0].sheaf.max_lag
        self.max_nca_lag = model.nca.max_lag
        self.max_ngram = model.ngram_prior.max_order
        self.chunk_size = model.pre_block.delta_synapse.chunk_size

        S = self.max_slots
        KL = self.slots_KL
        dev, dt = self.device, self.dtype

        # Core recurrent states (slot-major [max_slots, ...] for fast contiguous D2D fork_slot)
        self.delta_S = torch.zeros((S, KL, self.H, self.d_h, self.d_h), dtype=torch.float32, device=dev)
        self.fast_W1 = torch.zeros((S, KL, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.fast_W2 = torch.zeros((S, KL, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)
        self.core_acc1 = torch.zeros((S, KL, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.core_acc2 = torch.zeros((S, KL, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)

        # Pre/post block delta synapse states
        self.pre_delta_S = torch.zeros((S, 1, self.H, self.d_h, self.d_h), dtype=torch.float32, device=dev)
        self.pre_W1 = torch.zeros((S, 1, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.pre_W2 = torch.zeros((S, 1, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)
        self.pre_acc1 = torch.zeros((S, 1, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.pre_acc2 = torch.zeros((S, 1, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)

        self.post_delta_S = torch.zeros((S, 1, self.H, self.d_h, self.d_h), dtype=torch.float32, device=dev)
        self.post_W1 = torch.zeros((S, 1, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.post_W2 = torch.zeros((S, 1, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)
        self.post_acc1 = torch.zeros((S, 1, self.H, self.fast_r, self.d_h), dtype=torch.float32, device=dev)
        self.post_acc2 = torch.zeros((S, 1, self.H, self.d_h, self.fast_r), dtype=torch.float32, device=dev)

        # Kuramoto oscillator & spectral carrier states
        self.kuramoto_z_re = torch.zeros((S, KL, self.n_osc), dtype=torch.float32, device=dev)
        self.kuramoto_z_im = torch.zeros((S, KL, self.n_osc), dtype=torch.float32, device=dev)
        self.spectral_carrier_z_re = torch.zeros((S, self.n_osc), dtype=torch.float32, device=dev)
        self.spectral_carrier_z_im = torch.zeros((S, self.n_osc), dtype=torch.float32, device=dev)

        # Sheaf ring (sheaf_hubs), hyperbolic lag ring, NCA ring, n-gram window & scalar diagnostics
        self.sheaf_hubs = torch.zeros((S, KL, self.max_sheaf_lag, self.n_stk, self.d_stk), dtype=dt, device=dev)
        self.core_hyp_ring = torch.zeros((S, KL, 4, self.cfg.d_hyp), dtype=dt, device=dev)
        self.core_nca_ring = torch.zeros((S, self.K, self.max_nca_lag, self.cfg.d_model), dtype=dt, device=dev)
        self.ngram_win = torch.zeros((S, self.max_ngram), dtype=torch.long, device=dev)
        self.h1_prev = torch.zeros((S, 1), dtype=torch.float32, device=dev)
        self.last_beta = torch.ones((S, 1), dtype=torch.float32, device=dev)
        self.last_olde_energy = torch.zeros((S,), dtype=torch.float32, device=dev)

        # All state tensors in canonical order for vectorized fork/gather/scatter
        self._slot_tensors: Tuple[torch.Tensor, ...] = (
            self.delta_S,
            self.fast_W1,
            self.fast_W2,
            self.core_acc1,
            self.core_acc2,
            self.pre_delta_S,
            self.pre_W1,
            self.pre_W2,
            self.pre_acc1,
            self.pre_acc2,
            self.post_delta_S,
            self.post_W1,
            self.post_W2,
            self.post_acc1,
            self.post_acc2,
            self.kuramoto_z_re,
            self.kuramoto_z_im,
            self.spectral_carrier_z_re,
            self.spectral_carrier_z_im,
            self.sheaf_hubs,
            self.core_hyp_ring,
            self.core_nca_ring,
            self.ngram_win,
            self.h1_prev,
            self.last_beta,
            self.last_olde_energy,
        )

        # Precompute single-slot initial templates for instant vectorized reset_slots()
        self._init_templates: Dict[str, torch.Tensor] = {}
        self._build_init_templates()

        self._lock = threading.RLock()
        self._free_list: List[int] = list(range(S - 1, -1, -1))
        self._allocated: set[int] = set()
        self.slot_pos: List[int] = [0] * S

    @torch.no_grad()
    def _build_init_templates(self) -> None:
        dev = self.device
        eye_d = torch.eye(self.d_h, device=dev, dtype=torch.float32).view(1, self.d_h, self.d_h)

        def _ds_S(ds: HouseholderDeltaSynapse) -> torch.Tensor:
            sc = torch.sigmoid(ds.s_init_raw.float()).view(self.H, 1, 1)
            return eye_d * sc

        self._init_templates["pre_S"] = _ds_S(self.model.pre_block.delta_synapse).unsqueeze(0)
        self._init_templates["pre_W1"] = self.model.pre_block.delta_synapse.W1_init.float().unsqueeze(0)
        self._init_templates["pre_W2"] = self.model.pre_block.delta_synapse.W2_init.float().unsqueeze(0)

        self._init_templates["post_S"] = _ds_S(self.model.post_block.delta_synapse).unsqueeze(0)
        self._init_templates["post_W1"] = self.model.post_block.delta_synapse.W1_init.float().unsqueeze(0)
        self._init_templates["post_W2"] = self.model.post_block.delta_synapse.W2_init.float().unsqueeze(0)

        c_S, c_W1, c_W2, c_zr, c_zi = [], [], [], [], []
        for _ in range(self.K):
            for blk in self.model.core_layers:
                c_S.append(_ds_S(blk.delta_synapse))
                c_W1.append(blk.delta_synapse.W1_init.float())
                c_W2.append(blk.delta_synapse.W2_init.float())
                c_zr.append(blk.kuramoto.z_init_re.float())
                c_zi.append(blk.kuramoto.z_init_im.float())

        self._init_templates["core_S"] = torch.stack(c_S, dim=0)
        self._init_templates["core_W1"] = torch.stack(c_W1, dim=0)
        self._init_templates["core_W2"] = torch.stack(c_W2, dim=0)
        self._init_templates["core_zr"] = torch.stack(c_zr, dim=0)
        self._init_templates["core_zi"] = torch.stack(c_zi, dim=0)
        self._init_templates["car_zr"] = self.model.spectral_carrier.z_init_re.float()
        self._init_templates["car_zi"] = self.model.spectral_carrier.z_init_im.float()

    @property
    def num_free(self) -> int:
        with self._lock:
            return len(self._free_list)

    @property
    def num_active(self) -> int:
        with self._lock:
            return len(self._allocated)

    def alloc_slot(self) -> int:
        with self._lock:
            if not self._free_list:
                raise RuntimeError(f"PagedRecurrentStatePool exhausted (max_slots={self.max_slots})")
            sid = self._free_list.pop()
            self._allocated.add(sid)
            self.slot_pos[sid] = 0
            return sid

    def alloc_slots(self, count: int) -> List[int]:
        with self._lock:
            if len(self._free_list) < count:
                raise RuntimeError(
                    f"PagedRecurrentStatePool has only {len(self._free_list)} free slots, requested {count}"
                )
            out = [self._free_list.pop() for _ in range(count)]
            self._allocated.update(out)
            for sid in out:
                self.slot_pos[sid] = 0
            return out

    def free_slot(self, slot_id: int) -> None:
        with self._lock:
            if slot_id in self._allocated:
                self._allocated.remove(slot_id)
                self._free_list.append(slot_id)
                self.slot_pos[slot_id] = 0

    def free_slots(self, slot_ids: Sequence[int]) -> None:
        with self._lock:
            for sid in slot_ids:
                if sid in self._allocated:
                    self._allocated.remove(sid)
                    self._free_list.append(sid)
                    self.slot_pos[sid] = 0

    @torch.no_grad()
    def reset_slots(self, slot_ids: Sequence[int]) -> None:
        if not slot_ids:
            return
        idx = torch.as_tensor(list(slot_ids), dtype=torch.long, device=self.device)
        n = idx.numel()
        for t in (
            self.core_acc1,
            self.core_acc2,
            self.pre_acc1,
            self.pre_acc2,
            self.post_acc1,
            self.post_acc2,
            self.sheaf_hubs,
            self.core_hyp_ring,
            self.core_nca_ring,
            self.ngram_win,
            self.h1_prev,
            self.last_olde_energy,
        ):
            t.index_fill_(0, idx, 0)
        self.last_beta.index_fill_(0, idx, 1.0)

        self.delta_S.index_copy_(0, idx, self._init_templates["core_S"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.fast_W1.index_copy_(0, idx, self._init_templates["core_W1"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.fast_W2.index_copy_(0, idx, self._init_templates["core_W2"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.pre_delta_S.index_copy_(0, idx, self._init_templates["pre_S"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.pre_W1.index_copy_(0, idx, self._init_templates["pre_W1"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.pre_W2.index_copy_(0, idx, self._init_templates["pre_W2"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.post_delta_S.index_copy_(0, idx, self._init_templates["post_S"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.post_W1.index_copy_(0, idx, self._init_templates["post_W1"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.post_W2.index_copy_(0, idx, self._init_templates["post_W2"].unsqueeze(0).expand(n, -1, -1, -1, -1))
        self.kuramoto_z_re.index_copy_(0, idx, self._init_templates["core_zr"].unsqueeze(0).expand(n, -1, -1))
        self.kuramoto_z_im.index_copy_(0, idx, self._init_templates["core_zi"].unsqueeze(0).expand(n, -1, -1))
        self.spectral_carrier_z_re.index_copy_(0, idx, self._init_templates["car_zr"].unsqueeze(0).expand(n, -1))
        self.spectral_carrier_z_im.index_copy_(0, idx, self._init_templates["car_zi"].unsqueeze(0).expand(n, -1))
        for sid in slot_ids:
            self.slot_pos[sid] = 0

    def reset_slot(self, slot_id: int) -> None:
        self.reset_slots([slot_id])

    @torch.no_grad()
    def fork_slot(self, src_slot: int, dst_slots: Sequence[int] | int) -> List[int]:
        """Instant D2D state-slot clone with zero prompt recompute for multi-branch search."""
        dst_list = [int(dst_slots)] if isinstance(dst_slots, int) else [int(x) for x in dst_slots]
        if not dst_list:
            return []
        n = len(dst_list)
        is_contiguous = (n > 1) and (dst_list == list(range(dst_list[0], dst_list[0] + n)))
        if is_contiguous and not (dst_list[0] <= src_slot < dst_list[0] + n):
            s0, s1 = dst_list[0], dst_list[0] + n
            for t in self._slot_tensors:
                t[s0:s1].copy_(t[src_slot : src_slot + 1].expand(n, *t.shape[1:]))
        else:
            idx = torch.as_tensor(dst_list, dtype=torch.long, device=self.device)
            for t in self._slot_tensors:
                src_clone = t[src_slot : src_slot + 1].clone().expand(n, *t.shape[1:])
                t.index_copy_(0, idx, src_clone)
        src_pos = self.slot_pos[src_slot]
        for d in dst_list:
            self.slot_pos[d] = src_pos
        return dst_list

    def bytes_per_slot(self) -> int:
        return sum(t[0].numel() * t.element_size() for t in self._slot_tensors)

    def total_bytes(self) -> int:
        return sum(t.numel() * t.element_size() for t in self._slot_tensors)

    def memory_stats(self) -> Dict[str, Any]:
        return {
            "max_slots": self.max_slots,
            "active_slots": self.num_active,
            "free_slots": self.num_free,
            "bytes_per_slot": self.bytes_per_slot(),
            "mb_per_slot": round(self.bytes_per_slot() / 1e6, 3),
            "total_pool_mb": round(self.total_bytes() / 1e6, 2),
        }


class _BucketWorkState:
    """Static GPU working buffers for one fixed power-of-two CUDA-Graph batch bucket."""

    def __init__(self, pool: PagedRecurrentStatePool, batch_size: int):
        self.B = int(batch_size)
        self.K = pool.K
        self.L = pool.L
        KL = pool.slots_KL
        dev, dt = pool.device, pool.dtype
        H, d_h, fast_r = pool.H, pool.d_h, pool.fast_r

        self.static_tok = torch.zeros((self.B, 1), dtype=torch.long, device=dev)
        self.static_pos = torch.zeros((1,), dtype=torch.long, device=dev)
        self.static_logits = torch.zeros((self.B, 1, pool.cfg.vocab_size), dtype=dt, device=dev)
        self.static_beta = torch.ones((self.B, 1), dtype=torch.float32, device=dev)
        self.ngram_win = torch.zeros((self.B, pool.max_ngram), dtype=torch.long, device=dev)

        def _ds(n_s: int) -> Dict[str, torch.Tensor]:
            return {
                "S": torch.zeros((n_s, self.B, H, d_h, d_h), dtype=torch.float32, device=dev),
                "W1": torch.zeros((n_s, self.B, H, fast_r, d_h), dtype=torch.float32, device=dev),
                "W2": torch.zeros((n_s, self.B, H, d_h, fast_r), dtype=torch.float32, device=dev),
                "acc1": torch.zeros((n_s, self.B, H, fast_r, d_h), dtype=torch.float32, device=dev),
                "acc2": torch.zeros((n_s, self.B, H, d_h, fast_r), dtype=torch.float32, device=dev),
            }

        self.pre_ds = _ds(1)
        self.core_ds = _ds(KL)
        self.post_ds = _ds(1)
        self.core_z_re = torch.zeros((KL, self.B, pool.n_osc), dtype=torch.float32, device=dev)
        self.core_z_im = torch.zeros((KL, self.B, pool.n_osc), dtype=torch.float32, device=dev)
        self.carrier_z_re = torch.zeros((self.B, pool.n_osc), dtype=torch.float32, device=dev)
        self.carrier_z_im = torch.zeros((self.B, pool.n_osc), dtype=torch.float32, device=dev)
        self.core_sheaf_ring = torch.zeros((KL, self.B, pool.max_sheaf_lag, pool.n_stk, pool.d_stk), dtype=dt, device=dev)
        self.core_hyp_ring = torch.zeros((KL, self.B, 4, pool.cfg.d_hyp), dtype=dt, device=dev)
        self.core_nca_ring = torch.zeros((self.K, self.B, pool.max_nca_lag, pool.cfg.d_model), dtype=dt, device=dev)
        self.h1_prev_buf = torch.zeros((self.B, 1), dtype=torch.float32, device=dev)

        self.graph: Optional[torch.cuda.CUDAGraph] = None
        self.compiled_step: Optional[Any] = None
        self.resident_slots: Optional[Tuple[int, ...]] = None
        self.dirty: bool = False

    @torch.no_grad()
    def gather_from_pool(self, pool: PagedRecurrentStatePool, slot_ids: Sequence[int]) -> None:
        n = len(slot_ids)
        s0 = int(slot_ids[0])
        is_contig = (n == 1) or all(int(slot_ids[i]) == s0 + i for i in range(n))

        if is_contig:
            s1 = s0 + n

            def _gather_kl(pool_t: torch.Tensor, dst_t: torch.Tensor) -> None:
                dst_t[:, :n].copy_(pool_t[s0:s1].transpose(0, 1))
        else:
            idx = torch.as_tensor(list(slot_ids), dtype=torch.long, device=pool.device)

            def _gather_kl(pool_t: torch.Tensor, dst_t: torch.Tensor) -> None:
                dst_t[:, :n].copy_(pool_t.index_select(0, idx).transpose(0, 1))

        _gather_kl(pool.delta_S, self.core_ds["S"])
        _gather_kl(pool.fast_W1, self.core_ds["W1"])
        _gather_kl(pool.fast_W2, self.core_ds["W2"])
        _gather_kl(pool.core_acc1, self.core_ds["acc1"])
        _gather_kl(pool.core_acc2, self.core_ds["acc2"])

        _gather_kl(pool.pre_delta_S, self.pre_ds["S"])
        _gather_kl(pool.pre_W1, self.pre_ds["W1"])
        _gather_kl(pool.pre_W2, self.pre_ds["W2"])
        _gather_kl(pool.pre_acc1, self.pre_ds["acc1"])
        _gather_kl(pool.pre_acc2, self.pre_ds["acc2"])

        _gather_kl(pool.post_delta_S, self.post_ds["S"])
        _gather_kl(pool.post_W1, self.post_ds["W1"])
        _gather_kl(pool.post_W2, self.post_ds["W2"])
        _gather_kl(pool.post_acc1, self.post_ds["acc1"])
        _gather_kl(pool.post_acc2, self.post_ds["acc2"])

        _gather_kl(pool.kuramoto_z_re, self.core_z_re)
        _gather_kl(pool.kuramoto_z_im, self.core_z_im)
        _gather_kl(pool.sheaf_hubs, self.core_sheaf_ring)
        _gather_kl(pool.core_hyp_ring, self.core_hyp_ring)
        _gather_kl(pool.core_nca_ring, self.core_nca_ring)

        if is_contig:
            self.carrier_z_re[:n].copy_(pool.spectral_carrier_z_re[s0:s1])
            self.carrier_z_im[:n].copy_(pool.spectral_carrier_z_im[s0:s1])
            self.ngram_win[:n].copy_(pool.ngram_win[s0:s1])
            self.h1_prev_buf[:n].copy_(pool.h1_prev[s0:s1])
            self.static_beta[:n].copy_(pool.last_beta[s0:s1])
        else:
            self.carrier_z_re[:n].copy_(pool.spectral_carrier_z_re.index_select(0, idx))
            self.carrier_z_im[:n].copy_(pool.spectral_carrier_z_im.index_select(0, idx))
            self.ngram_win[:n].copy_(pool.ngram_win.index_select(0, idx))
            self.h1_prev_buf[:n].copy_(pool.h1_prev.index_select(0, idx))
            self.static_beta[:n].copy_(pool.last_beta.index_select(0, idx))
        self.resident_slots = tuple(slot_ids)
        self.dirty = False

    @torch.no_grad()
    def scatter_to_pool(self, pool: PagedRecurrentStatePool, slot_ids: Optional[Sequence[int]] = None) -> None:
        target = tuple(slot_ids) if slot_ids is not None else self.resident_slots
        if not target:
            return
        n = len(target)
        idx = torch.as_tensor(list(target), dtype=torch.long, device=pool.device)

        def _scatter_kl(src_t: torch.Tensor, pool_t: torch.Tensor) -> None:
            pool_t.index_copy_(0, idx, src_t[:, :n].transpose(0, 1).contiguous())

        _scatter_kl(self.core_ds["S"], pool.delta_S)
        _scatter_kl(self.core_ds["W1"], pool.fast_W1)
        _scatter_kl(self.core_ds["W2"], pool.fast_W2)
        _scatter_kl(self.core_ds["acc1"], pool.core_acc1)
        _scatter_kl(self.core_ds["acc2"], pool.core_acc2)

        _scatter_kl(self.pre_ds["S"], pool.pre_delta_S)
        _scatter_kl(self.pre_ds["W1"], pool.pre_W1)
        _scatter_kl(self.pre_ds["W2"], pool.pre_W2)
        _scatter_kl(self.pre_ds["acc1"], pool.pre_acc1)
        _scatter_kl(self.pre_ds["acc2"], pool.pre_acc2)

        _scatter_kl(self.post_ds["S"], pool.post_delta_S)
        _scatter_kl(self.post_ds["W1"], pool.post_W1)
        _scatter_kl(self.post_ds["W2"], pool.post_W2)
        _scatter_kl(self.post_ds["acc1"], pool.post_acc1)
        _scatter_kl(self.post_ds["acc2"], pool.post_acc2)

        _scatter_kl(self.core_z_re, pool.kuramoto_z_re)
        _scatter_kl(self.core_z_im, pool.kuramoto_z_im)
        _scatter_kl(self.core_sheaf_ring, pool.sheaf_hubs)
        _scatter_kl(self.core_hyp_ring, pool.core_hyp_ring)
        _scatter_kl(self.core_nca_ring, pool.core_nca_ring)

        pool.spectral_carrier_z_re.index_copy_(0, idx, self.carrier_z_re[:n])
        pool.spectral_carrier_z_im.index_copy_(0, idx, self.carrier_z_im[:n])
        pool.ngram_win.index_copy_(0, idx, self.ngram_win[:n])
        pool.h1_prev.index_copy_(0, idx, self.h1_prev_buf[:n])
        pool.last_beta.index_copy_(0, idx, self.static_beta[:n])
        self.dirty = False


class BucketedCUDAGraphRunner:
    """Captures static CUDA Graphs at power-of-two batch buckets with _hoist_ops() pointer discipline."""

    def __init__(
        self,
        model: ArmadaV6Model,
        pool: PagedRecurrentStatePool,
        buckets: Sequence[int] = DEFAULT_BUCKETS,
        compile_buckets: Sequence[int] = (),
        use_cuda_graph: bool = True,
        graph_pool: Optional[Any] = None,
    ):
        self.model = model
        self.pool = pool
        self.cfg = model.cfg
        self.K = pool.K
        self.L = pool.L
        self.device = pool.device
        self.dtype = pool.dtype
        self.use_cuda_graph = bool(use_cuda_graph and self.device.type == "cuda")
        self.compile_buckets = set(int(b) for b in compile_buckets)
        self._graph_pool = (
            graph_pool
            if graph_pool is not None
            else (torch.cuda.graph_pool_handle() if self.use_cuda_graph else None)
        )

        # Keep buckets up to max(buckets); allow larger buckets to capture lazily or skip gracefully
        self.buckets: Tuple[int, ...] = tuple(sorted(set(int(b) for b in buckets if int(b) >= 1)))
        self.bucket_states: Dict[int, _BucketWorkState] = {}
        self.failed_buckets: set[int] = set()
        self.hoisted_ops: Dict[str, Any] = {}
        self._hoist_ops()

    @torch.no_grad()
    def _hoist_ops(self) -> None:
        """Strictly in-place .copy_() weight hoisting so captured CUDA Graph pointers never change."""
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
    def refresh_weights(self) -> None:
        self._hoist_ops()

    @torch.no_grad()
    def _decode_one_step_ws(self, ws: _BucketWorkState) -> None:
        m = self.model
        ops = self.hoisted_ops
        pos = ws.static_pos
        L = self.L

        h_embed = m.embed.embed(ws.static_tok)
        h = m.ngram_prior.step_with_window(ws.static_tok, ws.ngram_win, h_embed)
        h = m.pre_block.step_with_state(
            h, pos,
            ws.pre_ds["S"][0], ws.pre_ds["W1"][0], ws.pre_ds["W2"][0],
            ws.pre_ds["acc1"][0], ws.pre_ds["acc2"][0],
        )

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        h1_cur: Optional[torch.Tensor] = ws.h1_prev_buf

        for l_idx in range(self.K):
            q = m.loop_clock(q, l_idx, cached_table=ops["clock"])
            for j, blk in enumerate(m.core_layers):
                slot = l_idx * L + j
                use_prev = h1_cur if (l_idx > 0 or j > 0) else None
                q, p, h1_next, _ = blk.step_with_state(
                    q, p, u_inject, pos, use_prev,
                    ws.core_ds["S"][slot], ws.core_ds["W1"][slot], ws.core_ds["W2"][slot],
                    ws.core_ds["acc1"][slot], ws.core_ds["acc2"][slot],
                    ws.core_z_re[slot], ws.core_z_im[slot],
                    ws.core_sheaf_ring[slot], ws.core_hyp_ring[slot],
                    ops["kuramoto"][j], ops["cayley"][j],
                )
                h1_cur = h1_next
            q = m.nca.step_with_cache(q, ws.core_nca_ring[l_idx])

        if h1_cur is not None:
            ws.h1_prev_buf.copy_(h1_cur.float())
        h = q + m.branch_up(F.silu(m.branch_down(q)))
        h = m.post_block.step_with_state(
            h, pos,
            ws.post_ds["S"][0], ws.post_ds["W1"][0], ws.post_ds["W2"][0],
            ws.post_ds["acc1"][0], ws.post_ds["acc2"][0],
        )
        carrier_out, _ = m.spectral_carrier.step_with_state(h_embed, ws.carrier_z_re, ws.carrier_z_im, ops["carrier"])
        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

        beta_h = m.pto_field(h)
        ws.static_beta.copy_(beta_h.float())
        ws.static_logits.copy_(m.embed.logits(h, beta_h=beta_h))

    def _get_or_create_ws(self, bucket_size: int) -> _BucketWorkState:
        if bucket_size not in self.bucket_states:
            self.bucket_states[bucket_size] = _BucketWorkState(self.pool, bucket_size)
        return self.bucket_states[bucket_size]

    @torch.no_grad()
    def capture_bucket(self, bucket_size: int) -> bool:
        """Capture a CUDA graph for `bucket_size`; gracefully returns False on OOM/CPU."""
        if bucket_size in self.failed_buckets:
            return False
        ws = self._get_or_create_ws(bucket_size)
        if ws.graph is not None:
            return True
        if not self.use_cuda_graph:
            return False

        self._hoist_ops()
        self.model.eval()
        step_fn = self._decode_one_step_ws
        if bucket_size in self.compile_buckets and hasattr(torch, "compile"):
            try:
                compiled = torch.compile(lambda: self._decode_one_step_ws(ws), mode="reduce-overhead")
                step_fn = lambda _ws: compiled()  # noqa: E731
                ws.compiled_step = step_fn
            except Exception:
                ws.compiled_step = None
                step_fn = self._decode_one_step_ws

        try:
            with _CUDA_DEVICE_LOCK:
                ws.static_tok.zero_()
                ws.static_pos.zero_()
                s = torch.cuda.Stream(device=self.device)
                s.wait_stream(torch.cuda.current_stream(self.device))
                with torch.cuda.stream(s):
                    for _ in range(3):
                        step_fn(ws)
                torch.cuda.current_stream(self.device).wait_stream(s)

                g = torch.cuda.CUDAGraph()
                torch.cuda.synchronize(self.device)
                with torch.cuda.graph(g, pool=self._graph_pool):
                    step_fn(ws)
                torch.cuda.synchronize(self.device)
                ws.graph = g
                ws.resident_slots = None
                ws.dirty = False
                return True
        except (torch.cuda.OutOfMemoryError, RuntimeError):
            ws.graph = None
            self.failed_buckets.add(bucket_size)
            if bucket_size in self.bucket_states:
                del self.bucket_states[bucket_size]
            if self.device.type == "cuda":
                torch.cuda.empty_cache()
            return False

    def warmup(self, buckets: Optional[Sequence[int]] = None) -> List[int]:
        targets = buckets if buckets is not None else [b for b in self.buckets if b <= self.pool.max_slots]
        captured = []
        for b in targets:
            if self.capture_bucket(int(b)):
                captured.append(int(b))
        return captured

    def captured_buckets(self) -> List[int]:
        return sorted(b for b, ws in self.bucket_states.items() if ws.graph is not None)

    def _select_bucket(self, n: int) -> int:
        for b in self.buckets:
            if b >= n and b not in self.failed_buckets:
                return b
        # Fallback to largest non-failed bucket (callers chunk if needed)
        avail = [b for b in self.buckets if b not in self.failed_buckets]
        return avail[-1] if avail else max(1, n)

    @torch.no_grad()
    def flush_all(self) -> None:
        for ws in self.bucket_states.values():
            if ws.dirty and ws.resident_slots is not None:
                ws.scatter_to_pool(self.pool)

    @torch.no_grad()
    def invalidate_cache(self) -> None:
        self.flush_all()
        for ws in self.bucket_states.values():
            ws.resident_slots = None
            ws.dirty = False

    @torch.inference_mode()
    def prefill_slots(
        self,
        prompt_ids: torch.Tensor,
        slot_ids: Sequence[int],
        swarm_feedback: Optional[torch.Tensor] = None,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        """Exact parallel chunked prefill for `len(slot_ids)` equal-length prompts into pool."""
        self.flush_all()
        m = self.model
        c = self.cfg
        m.eval()
        B, Tp = prompt_ids.shape
        assert B == len(slot_ids), f"Batch {B} != slot_ids {len(slot_ids)}"
        self._hoist_ops()
        self.pool.reset_slots(slot_ids)
        idx = torch.as_tensor(list(slot_ids), dtype=torch.long, device=self.device)

        h_embed = m.embed.embed(prompt_ids)
        n_hist = min(Tp, self.pool.max_ngram)
        if n_hist > 0:
            hist_vals = torch.flip(prompt_ids[:, Tp - n_hist : Tp], dims=[1])
            if n_hist < self.pool.max_ngram:
                hist_vals = F.pad(hist_vals, (0, self.pool.max_ngram - n_hist), value=0)
            self.pool.ngram_win.index_copy_(0, idx, hist_vals)
        if Tp >= self.pool.max_ngram:
            h = m.ngram_prior(prompt_ids, h_embed)
        else:
            # Step exact O(1) n-gram ring for short prompts (Tp < max_order) to avoid negative-slice bug in forward()
            tmp_win = torch.zeros((B, self.pool.max_ngram), dtype=torch.long, device=self.device)
            h_steps = []
            for t_i in range(Tp):
                h_steps.append(m.ngram_prior.step_with_window(prompt_ids[:, t_i : t_i + 1], tmp_win, h_embed[:, t_i : t_i + 1]))
            h = torch.cat(h_steps, dim=1)

        h, ds_pre = m.pre_block(h, return_state=True)
        self.pool.pre_delta_S.index_copy_(0, idx, ds_pre["S"].unsqueeze(1))
        self.pool.pre_W1.index_copy_(0, idx, ds_pre["W1"].unsqueeze(1))
        self.pool.pre_W2.index_copy_(0, idx, ds_pre["W2"].unsqueeze(1))
        self.pool.pre_acc1.index_copy_(0, idx, ds_pre["acc_W1"].unsqueeze(1))
        self.pool.pre_acc2.index_copy_(0, idx, ds_pre["acc_W2"].unsqueeze(1))

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        if swarm_feedback is not None:
            fb = swarm_feedback.to(device=q.device)
            if fb.shape[0] == 1 and B > 1:
                fb = fb.expand(B, -1, -1)
            if fb.shape[1] == 1 and Tp > 1:
                fb = fb.expand(-1, Tp, -1)
            q_hyp = q[..., : c.d_hyp]
            q_sph = F.normalize(q[..., c.d_hyp :].float() + 0.15 * fb.float(), dim=-1).to(q.dtype)
            q = torch.cat([q_hyp, q_sph], dim=-1)

        h1_prev: Optional[torch.Tensor] = None
        L = self.L
        max_lag_sheaf = self.pool.max_sheaf_lag
        max_lag_nca = self.pool.max_nca_lag
        last_olde_energy = torch.zeros((B,), dtype=torch.float32, device=self.device)

        for l_idx in range(self.K):
            q = m.loop_clock(q, l_idx, cached_table=self.hoisted_ops["clock"])
            for j, blk in enumerate(m.core_layers):
                slot = l_idx * L + j
                is_final_step = (l_idx == self.K - 1) and (j == L - 1)
                qn = blk.norm_q(q)
                m_out, ds_c = blk.delta_synapse(qn, return_state=True)
                self.pool.delta_S[idx, slot] = ds_c["S"]
                self.pool.fast_W1[idx, slot] = ds_c["W1"]
                self.pool.fast_W2[idx, slot] = ds_c["W2"]
                self.pool.core_acc1[idx, slot] = ds_c["acc_W1"]
                self.pool.core_acc2[idx, slot] = ds_c["acc_W2"]

                wave_in = qn + m_out + blk.u_proj(u_inject)
                wave_out, olde_info = blk.kuramoto(
                    wave_in,
                    cached_ops=self.hoisted_ops["kuramoto"][j],
                    compute_metrics=is_final_step,
                    return_state=True,
                )
                self.pool.kuramoto_z_re[idx, slot] = olde_info["z_re_last"]
                self.pool.kuramoto_z_im[idx, slot] = olde_info["z_im_last"]
                if is_final_step and "energy_per_seq" in olde_info:
                    last_olde_energy = olde_info["energy_per_seq"].detach().float()

                wh = wave_out[:, :, : blk.d_hyp]
                n_h = min(Tp, 4)
                if n_h > 0:
                    self.pool.core_hyp_ring[idx, slot, 4 - n_h :, :] = wh[:, Tp - n_h : Tp, :]
                ws = wave_out[:, :, blk.d_hyp :].view(B, Tp, c.sheaf_stalks, blk.sheaf.d_stalk)
                n_s = min(Tp, max_lag_sheaf)
                if n_s > 0:
                    self.pool.sheaf_hubs[idx, slot, max_lag_sheaf - n_s :, :, :] = ws[:, Tp - n_s : Tp, :, :]

                q, p, h1_prev, _, _ = blk(
                    q, p, u_inject, h1_prev=h1_prev,
                    cached_kuramoto=self.hoisted_ops["kuramoto"][j],
                    cached_cayley=self.hoisted_ops["cayley"][j],
                    compute_metrics=False, return_state=False,
                )

            q_norm_tail = rms_norm(q)
            n_nca = min(Tp, max_lag_nca)
            if n_nca > 0:
                self.pool.core_nca_ring[idx, l_idx, max_lag_nca - n_nca :, :] = q_norm_tail[:, Tp - n_nca : Tp, :]
            q = m.nca(q)

        if h1_prev is not None:
            h1_last = h1_prev[:, -1:].float()
            self.pool.h1_prev.index_copy_(0, idx, h1_last)
        else:
            h1_last = torch.zeros((B, 1), dtype=torch.float32, device=self.device)

        h = q + m.branch_up(F.silu(m.branch_down(q)))
        h, ds_post = m.post_block(h, return_state=True)
        self.pool.post_delta_S.index_copy_(0, idx, ds_post["S"].unsqueeze(1))
        self.pool.post_W1.index_copy_(0, idx, ds_post["W1"].unsqueeze(1))
        self.pool.post_W2.index_copy_(0, idx, ds_post["W2"].unsqueeze(1))
        self.pool.post_acc1.index_copy_(0, idx, ds_post["acc_W1"].unsqueeze(1))
        self.pool.post_acc2.index_copy_(0, idx, ds_post["acc_W2"].unsqueeze(1))

        carrier_out, c_info = m.spectral_carrier(
            h_embed, cached_ops=self.hoisted_ops["carrier"], compute_metrics=False, return_state=True
        )
        self.pool.spectral_carrier_z_re.index_copy_(0, idx, c_info["z_re_last"])
        self.pool.spectral_carrier_z_im.index_copy_(0, idx, c_info["z_im_last"])

        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

        beta_last = m.pto_field(h[:, -1:, :])
        self.pool.last_beta.index_copy_(0, idx, beta_last.float())
        self.pool.last_olde_energy.index_copy_(0, idx, last_olde_energy)
        for sid in slot_ids:
            self.pool.slot_pos[sid] = Tp
        # Invalidate any stale bucket residency for newly prefilled slots
        slot_set = set(slot_ids)
        for ws in self.bucket_states.values():
            if ws.resident_slots and any(s in slot_set for s in ws.resident_slots):
                ws.resident_slots = None
                ws.dirty = False

        logits = m.embed.logits(h[:, -1:, :], beta_h=beta_last).squeeze(1)
        return logits, {
            "h1_energy": h1_last.squeeze(-1),
            "olde_energy": last_olde_energy,
            "beta_mean": beta_last.squeeze(-1).float(),
            "hidden_final": h.detach(),
        }

    @torch.inference_mode()
    def _step_uniform_pos(
        self,
        slot_ids: Sequence[int],
        next_tokens: torch.Tensor,
        pos_val: int,
        keep_resident: bool = False,
        force_eager: bool = False,
    ) -> torch.Tensor:
        """Execute 1-token decode step for `slot_ids` sharing the same causal position signature."""
        n = len(slot_ids)
        bucket = self._select_bucket(n)
        if n > bucket:
            # Chunk into max-bucket slices cleanly
            outs = []
            for start in range(0, n, bucket):
                sub_slots = slot_ids[start : start + bucket]
                sub_toks = next_tokens[start : start + bucket]
                outs.append(self._step_uniform_pos(sub_slots, sub_toks, pos_val, keep_resident=False, force_eager=force_eager))
            return torch.cat(outs, dim=0)

        use_graph = (not force_eager) and self.use_cuda_graph and self.capture_bucket(bucket)
        ws = self._get_or_create_ws(bucket) if use_graph else self._get_or_create_ws(n if bucket not in self.bucket_states else bucket)
        if ws.resident_slots != tuple(slot_ids):
            if ws.dirty and ws.resident_slots is not None:
                ws.scatter_to_pool(self.pool)
            ws.gather_from_pool(self.pool, slot_ids)

        ws.static_tok[:n].copy_(next_tokens.view(n, 1))
        if n < ws.B:
            ws.static_tok[n:].zero_()
        ws.static_pos.fill_(int(pos_val))

        if use_graph and ws.graph is not None:
            ws.graph.replay()
        else:
            self._decode_one_step_ws(ws)

        ws.dirty = True
        for sid in slot_ids:
            self.pool.slot_pos[sid] += 1
        if not keep_resident:
            ws.scatter_to_pool(self.pool, slot_ids)
        return ws.static_logits[:n].squeeze(1).clone()

    @torch.inference_mode()
    def step_slots(
        self,
        slot_ids: Sequence[int],
        next_tokens: torch.Tensor,
        keep_resident: bool = False,
        force_eager: bool = False,
    ) -> torch.Tensor:
        """Step arbitrary active `slot_ids` (handles both uniform and heterogeneous positions)."""
        if not slot_ids:
            return torch.empty((0, self.cfg.vocab_size), dtype=self.dtype, device=self.device)
        C = self.pool.chunk_size
        pos_list = [self.pool.slot_pos[s] for s in slot_ids]
        sigs = [(min(p, 4), p % C) for p in pos_list]
        if len(set(sigs)) == 1:
            return self._step_uniform_pos(
                slot_ids, next_tokens, pos_list[0], keep_resident=keep_resident, force_eager=force_eager
            )

        # Partition by (min(pos, 4), pos % C) for exact chunk-boundary & lag-mask parity
        groups: Dict[Tuple[int, int], List[int]] = {}
        for idx_i, sig in enumerate(sigs):
            groups.setdefault(sig, []).append(idx_i)
        out = torch.empty((len(slot_ids), self.cfg.vocab_size), dtype=self.dtype, device=self.device)
        for indices in groups.values():
            sub_slots = [slot_ids[i] for i in indices]
            sub_toks = next_tokens[indices]
            sub_pos = pos_list[indices[0]]
            sub_logits = self._step_uniform_pos(
                sub_slots, sub_toks, sub_pos, keep_resident=False, force_eager=force_eager
            )
            idx_t = torch.as_tensor(indices, dtype=torch.long, device=self.device)
            out.index_copy_(0, idx_t, sub_logits)
        return out

    @torch.no_grad()
    def compute_slot_olde_energy(self, slot_ids: Sequence[int]) -> torch.Tensor:
        """Compute exact Lyapunov OLDE energy for each slot from its final Kuramoto oscillator state."""
        if not slot_ids:
            return torch.empty((0,), dtype=torch.float32, device=self.device)
        idx = torch.as_tensor(list(slot_ids), dtype=torch.long, device=self.device)
        last_slot = self.pool.slots_KL - 1
        zr = self.pool.kuramoto_z_re[idx, last_slot].float()
        zi = self.pool.kuramoto_z_im[idx, last_slot].float()
        theta = torch.atan2(zi, zr + 1e-8)
        c_out, s_out = torch.cos(theta), torch.sin(theta)
        uf_dt = self.hoisted_ops["kuramoto"][-1][5]
        u_cs = torch.matmul(torch.cat([c_out, s_out], dim=0).to(uf_dt.dtype), uf_dt).float()
        uc, us = u_cs.chunk(2, dim=0)
        lyap = -0.5 * (uc.pow(2).sum(dim=-1) + us.pow(2).sum(dim=-1)) / float(self.pool.n_osc)
        self.pool.last_olde_energy.index_copy_(0, idx, lyap)
        return lyap

    @torch.inference_mode()
    def decode_slots(
        self,
        slot_ids: Sequence[int],
        first_logits: torch.Tensor,
        max_new_tokens: int = 64,
        temperature: float | torch.Tensor = 0.0,
        top_p: float = 1.0,
        eos_id: int = 2,
        force_eager: bool = False,
        eos_check_interval: int = 4,
        return_final_logits: bool = True,
        scatter_on_exit: bool = True,
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        """Fast multi-step batched decode loop keeping state resident inside bucket CUDA Graph.

        Tracks `finished = finished | (nxt == eos_id)` on GPU and breaks early once all
        branches hit EOS (checked every `eos_check_interval` steps to minimize host syncs).
        """
        B = len(slot_ids)
        if B == 0 or max_new_tokens <= 0:
            return torch.empty((B, 0), dtype=torch.long, device=self.device), first_logits

        finished = torch.zeros((B,), dtype=torch.bool, device=self.device)
        eos_fill = torch.full((B,), int(eos_id), dtype=torch.long, device=self.device)
        check_every = max(1, int(eos_check_interval))
        out_tokens: List[torch.Tensor] = []
        next_logits = first_logits

        # Fast path: when all slots share the exact same pos and fit in 1 bucket,
        # keep state resident in the bucket's CUDA Graph buffers across all steps!
        pos0 = self.pool.slot_pos[slot_ids[0]]
        uniform = all(self.pool.slot_pos[s] == pos0 for s in slot_ids)
        bucket = self._select_bucket(B)
        if uniform and (B <= bucket):
            use_graph = (not force_eager) and self.use_cuda_graph and self.capture_bucket(bucket)
            ws = self._get_or_create_ws(bucket) if use_graph else self._get_or_create_ws(
                B if bucket not in self.bucket_states else bucket
            )
            if ws.resident_slots != tuple(slot_ids):
                if ws.dirty and ws.resident_slots is not None:
                    ws.scatter_to_pool(self.pool)
                ws.gather_from_pool(self.pool, slot_ids)
            if B < ws.B:
                ws.static_tok[B:].zero_()

            cur_pos = pos0
            for step_idx in range(max_new_tokens):
                nxt = _sample_next_tokens(next_logits, temperature=temperature, top_p=top_p)
                nxt = torch.where(finished, eos_fill, nxt)
                out_tokens.append(nxt)
                finished = finished | (nxt == eos_id)

                is_last = (step_idx == max_new_tokens - 1)
                if is_last and not return_final_logits:
                    break
                if check_every == 1 or (step_idx >= 8 and ((step_idx + 1) % check_every == 0)):
                    if bool(finished.all().item()):
                        break

                ws.static_tok[:B].copy_(nxt.view(B, 1))
                ws.static_pos.fill_(cur_pos)
                if use_graph and ws.graph is not None:
                    ws.graph.replay()
                else:
                    self._decode_one_step_ws(ws)
                cur_pos += 1
                ws.dirty = True
                next_logits = ws.static_logits[:B].squeeze(1)

            for sid in slot_ids:
                self.pool.slot_pos[sid] = cur_pos
            final_logits = next_logits.clone() if return_final_logits else next_logits
            if scatter_on_exit:
                ws.scatter_to_pool(self.pool, slot_ids)
            else:
                ws.dirty = False
                ws.resident_slots = None
            gen = torch.stack(out_tokens, dim=1) if out_tokens else torch.empty((B, 0), dtype=torch.long, device=self.device)
            return gen, final_logits

        for step_idx in range(max_new_tokens):
            nxt = _sample_next_tokens(next_logits, temperature=temperature, top_p=top_p)
            nxt = torch.where(finished, eos_fill, nxt)
            out_tokens.append(nxt)
            finished = finished | (nxt == eos_id)
            is_last = (step_idx == max_new_tokens - 1)
            if is_last and not return_final_logits:
                break
            if check_every == 1 or (step_idx >= 8 and ((step_idx + 1) % check_every == 0)):
                if bool(finished.all().item()):
                    break
            next_logits = self.step_slots(
                slot_ids,
                nxt,
                keep_resident=False,
                force_eager=force_eager,
            )

        if scatter_on_exit:
            self.flush_all()
        gen = torch.stack(out_tokens, dim=1) if out_tokens else torch.empty((B, 0), dtype=torch.long, device=self.device)
        return gen, next_logits


@dataclass
class ScheduledRequest:
    request_id: str
    model_name: str
    prompt_ids: List[int]
    max_new_tokens: int
    temperature: float = 0.7
    top_p: float = 0.95
    eos_id: int = 2
    slot_id: Optional[int] = None
    generated_ids: List[int] = field(default_factory=list)
    next_logits: Optional[torch.Tensor] = None
    done: bool = False
    started_at: float = field(default_factory=time.perf_counter)
    finished_at: Optional[float] = None
    error: Optional[str] = None
    future: Optional[asyncio.Future] = None


class ContinuousBatchScheduler:
    """Continuous batching scheduler packing concurrent subagent streams onto O(1) state slots."""

    def __init__(self, engine: "ArmadaVLLMEngine"):
        self.engine = engine
        self._queue_lock = threading.Lock()
        self._pending: List[ScheduledRequest] = []
        self._active: Dict[str, List[ScheduledRequest]] = {}
        self.total_requests: int = 0
        self.total_generated_tokens: int = 0

    def enqueue(self, req: ScheduledRequest) -> ScheduledRequest:
        with self._queue_lock:
            self._pending.append(req)
            self.total_requests += 1
        return req

    def has_work(self) -> bool:
        with self._queue_lock:
            return bool(self._pending) or any(bool(v) for v in self._active.values())

    def _admit_pending(self) -> None:
        with self._queue_lock:
            remaining: List[ScheduledRequest] = []
            for req in self._pending:
                if req.model_name not in self.engine.runners:
                    req.error = f"Unknown model {req.model_name!r}"
                    req.done = True
                    self._resolve_future(req)
                    continue
                pool = self.engine.pools[req.model_name]
                if pool.num_free < 1:
                    remaining.append(req)
                    continue
                sid = pool.alloc_slot()
                req.slot_id = sid
                self._active.setdefault(req.model_name, []).append(req)
            self._pending = remaining

    def _resolve_future(self, req: ScheduledRequest) -> None:
        if req.future is not None and not req.future.done():
            loop = req.future.get_loop()
            if req.error is not None:
                loop.call_soon_threadsafe(req.future.set_exception, RuntimeError(req.error))
            else:
                loop.call_soon_threadsafe(req.future.set_result, req)

    @torch.inference_mode()
    def step(self) -> int:
        """Advance all active requests by 1 decode step (prefilling newly admitted prompts first)."""
        self._admit_pending()
        tokens_stepped = 0

        for model_name, reqs in list(self._active.items()):
            if not reqs:
                continue
            lock = self.engine._model_locks[model_name]
            with lock:
                runner = self.engine.runners[model_name]
                pool = self.engine.pools[model_name]

                # 1. Prefill newly admitted requests grouped by prompt length
                need_prefill = [r for r in reqs if r.next_logits is None and not r.done]
                if need_prefill:
                    by_len: Dict[int, List[ScheduledRequest]] = {}
                    for r in need_prefill:
                        by_len.setdefault(len(r.prompt_ids), []).append(r)
                    for plen, grp in by_len.items():
                        pt = torch.tensor([r.prompt_ids for r in grp], dtype=torch.long, device=runner.device)
                        sids = [int(r.slot_id) for r in grp]
                        logits, _ = runner.prefill_slots(pt, sids)
                        for i, r in enumerate(grp):
                            r.next_logits = logits[i]

                # 2. Sample next token for all active requests and check completion
                still_active: List[ScheduledRequest] = []
                step_slots: List[int] = []
                step_tokens: List[torch.Tensor] = []
                step_reqs: List[ScheduledRequest] = []

                for r in reqs:
                    if r.done:
                        continue
                    assert r.next_logits is not None and r.slot_id is not None
                    if r.max_new_tokens <= 0:
                        r.done = True
                        r.finished_at = time.perf_counter()
                        pool.free_slot(r.slot_id)
                        self._resolve_future(r)
                        continue
                    nxt = _sample_next_tokens(r.next_logits.unsqueeze(0), temperature=r.temperature, top_p=r.top_p)[0]
                    tok_int = int(nxt.item())
                    r.generated_ids.append(tok_int)
                    tokens_stepped += 1
                    self.total_generated_tokens += 1

                    if tok_int == r.eos_id or len(r.generated_ids) >= r.max_new_tokens:
                        r.done = True
                        r.finished_at = time.perf_counter()
                        pool.free_slot(r.slot_id)
                        self._resolve_future(r)
                    else:
                        still_active.append(r)
                        step_slots.append(r.slot_id)
                        step_tokens.append(nxt)
                        step_reqs.append(r)

                # 3. Run single batched O(1) decode step across all continuing streams
                if step_reqs:
                    tok_tensor = torch.stack(step_tokens, dim=0)
                    new_logits = runner.step_slots(step_slots, tok_tensor, keep_resident=False)
                    for i, r in enumerate(step_reqs):
                        r.next_logits = new_logits[i]

                self._active[model_name] = still_active

        return tokens_stepped

    def run_until_empty(self) -> int:
        total = 0
        while self.has_work():
            total += self.step()
        return total


class ArmadaVLLMEngine:
    """Co-resident 5-Model Armada V6 High-Throughput Serving & Online TTT/RL Engine."""

    def __init__(
        self,
        models: Optional[Dict[str, ArmadaV6Model]] = None,
        checkpoint_dir: Optional[str | Path] = None,
        device: Optional[torch.device | str] = None,
        dtype: torch.dtype = torch.bfloat16,
        max_slots: Optional[int] = None,
        k_loops: Optional[int] = None,
        buckets: Sequence[int] = DEFAULT_BUCKETS,
        compile_buckets: Sequence[int] = (),
        use_cuda_graph: bool = True,
        swarm_bus: Optional[ArmadaV6SwarmBus] = None,
        tokenizer: Optional[Any] = None,
        auto_warmup_buckets: Sequence[int] = (),
    ):
        if device is None:
            self.device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        else:
            self.device = torch.device(device)
        self.dtype = dtype if self.device.type == "cuda" else torch.float32
        self.buckets = tuple(buckets)
        self.compile_buckets = tuple(compile_buckets)
        self.use_cuda_graph = bool(use_cuda_graph and self.device.type == "cuda")
        self.max_slots_override = max_slots
        self.k_loops_override = k_loops

        self.models: Dict[str, ArmadaV6Model] = {}
        self.pools: Dict[str, PagedRecurrentStatePool] = {}
        self.runners: Dict[str, BucketedCUDAGraphRunner] = {}
        self.codecs: Dict[str, ArmadaDSLCodec] = {}
        self._model_locks: Dict[str, threading.RLock] = {}

        # Online TTT / PTO / MultiverseGrad state per model
        self.ttt_adapters: Dict[str, BondCoreTTTSkillAdapter] = {}
        self.pto_trainers: Dict[str, DualFieldPTOTrainer] = {}
        self.zone_banks: Dict[str, PersistentZoneReplayBank] = {}
        self.mv_engines: Dict[str, GeneralizationMultiverseGradEngine] = {}
        self.optimizers: Dict[str, RiemannianAdamW] = {}
        self.ttt_active: Dict[str, bool] = {}
        self._gpu_lock = _CUDA_DEVICE_LOCK

        self.metrics: Dict[str, Any] = {
            "total_requests": 0,
            "total_tokens_generated": 0,
            "total_fork_searches": 0,
            "total_consensus_decodes": 0,
            "total_ttt_updates": 0,
        }

        if models:
            for name, mod in models.items():
                self.register_model(name, mod, k_loops=k_loops, max_slots=max_slots, tokenizer=tokenizer)
        elif checkpoint_dir is not None:
            self._load_from_checkpoint_dir(Path(checkpoint_dir), tokenizer=tokenizer)
        else:
            # Default single test flagship if nothing passed
            self.register_model(
                "flagship_150m",
                ArmadaV6Model(ArmadaV6Config()),
                k_loops=k_loops,
                max_slots=max_slots,
                tokenizer=tokenizer,
            )

        self._custom_swarm_bus = swarm_bus is not None
        if swarm_bus is not None:
            self.swarm_bus = swarm_bus.to(device=self.device, dtype=self.dtype).eval()
        elif len(self.models) >= 2:
            self.swarm_bus = ArmadaV6SwarmBus.from_models(
                list(self.models.values()), bus_dim=128
            ).to(device=self.device, dtype=self.dtype).eval()
        else:
            first_model = next(iter(self.models.values()))
            self.swarm_bus = ArmadaV6SwarmBus(
                d_model=first_model.cfg.d_model,
                d_sph=first_model.cfg.d_sph,
                bus_dim=64,
                n_models=2,
            ).to(device=self.device, dtype=self.dtype).eval()

        self.scheduler = ContinuousBatchScheduler(self)
        if auto_warmup_buckets:
            for runner in self.runners.values():
                runner.warmup(auto_warmup_buckets)

    @classmethod
    def create_five_model_fleet(
        cls,
        cfg: Optional[ArmadaV6Config] = None,
        checkpoint_dir: Optional[str | Path] = None,
        device: Optional[torch.device | str] = None,
        dtype: torch.dtype = torch.bfloat16,
        max_slots: Optional[int] = None,
        k_loops: Optional[int] = None,
        buckets: Sequence[int] = DEFAULT_BUCKETS,
        use_cuda_graph: bool = True,
        heterogeneous: bool = False,
        vocab_size: int = 4096,
    ) -> "ArmadaVLLMEngine":
        """Create a full 5-model co-resident Armada V6 fleet (4 specialists + 1 flagship)."""
        dev = torch.device(device) if device is not None else torch.device("cuda" if torch.cuda.is_available() else "cpu")
        if checkpoint_dir is not None and Path(checkpoint_dir).exists():
            return cls(
                models=None,
                checkpoint_dir=checkpoint_dir,
                device=dev,
                dtype=dtype,
                max_slots=max_slots,
                k_loops=k_loops,
                buckets=buckets,
                use_cuda_graph=use_cuda_graph,
            )

        models: Dict[str, ArmadaV6Model] = {}
        for idx, name in enumerate(DEFAULT_MODEL_NAMES):
            if heterogeneous and cfg is None:
                if idx < 4:
                    m_cfg = ArmadaV6Config.specialist_25m(vocab_size=vocab_size, name=f"ArmadaV6:{name}")
                else:
                    m_cfg = ArmadaV6Config.flagship_150m(vocab_size=vocab_size, name=f"ArmadaV6:{name}")
            else:
                base_cfg = cfg or ArmadaV6Config()
                m_cfg = ArmadaV6Config(
                    name=f"{base_cfg.name}:{name}",
                    vocab_size=base_cfg.vocab_size,
                    d_emb=base_cfg.d_emb,
                    d_model=base_cfg.d_model,
                    d_hyp=base_cfg.d_hyp,
                    d_sph=base_cfg.d_sph,
                    n_heads=base_cfg.n_heads,
                    head_dim=base_cfg.head_dim,
                    n_core_layers=base_cfg.n_core_layers,
                    k_loops_train=base_cfg.k_loops_train,
                    k_loops_max=base_cfg.k_loops_max,
                    reversible_checkpoint=base_cfg.reversible_checkpoint,
                    olde_n_osc=base_cfg.olde_n_osc,
                    olde_rank=base_cfg.olde_rank,
                    mpo_d_ff=base_cfg.mpo_d_ff,
                    mpo_chi=base_cfg.mpo_chi,
                    mpo_experts=base_cfg.mpo_experts,
                    sheaf_stalks=base_cfg.sheaf_stalks,
                    sheaf_glue_steps=base_cfg.sheaf_glue_steps,
                    sheaf_n_prototypes=base_cfg.sheaf_n_prototypes,
                    topos_ctx_dim=base_cfg.topos_ctx_dim,
                    cayley_rank=base_cfg.cayley_rank,
                    delta_fast_rank=base_cfg.delta_fast_rank,
                )
            models[name] = ArmadaV6Model(m_cfg)
        return cls(
            models=models,
            device=dev,
            dtype=dtype,
            max_slots=max_slots,
            k_loops=k_loops,
            buckets=buckets,
            use_cuda_graph=use_cuda_graph,
        )

    def _load_from_checkpoint_dir(self, ckpt_dir: Path, tokenizer: Optional[Any] = None) -> None:
        loaded = 0
        tok_eff = tokenizer
        tok_path = ckpt_dir / "tokenizer_v6.json"
        if tok_eff is None and tok_path.exists():
            tok_eff = ArmadaV6Tokenizer.load(tok_path)

        manifest_path = ckpt_dir / "fleet_manifest.json"
        search_dirs = [ckpt_dir, ckpt_dir / "checkpoints"]
        if manifest_path.exists():
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            for name, info in manifest.get("fleet", {}).items():
                ckpt_p = Path(info.get("latest_checkpoint", ""))
                if not ckpt_p.exists():
                    ckpt_p = ckpt_dir / "checkpoints" / f"{name}_latest.pt"
                if ckpt_p.exists():
                    payload = torch.load(ckpt_p, map_location="cpu", weights_only=False)
                    raw_cfg = payload.get("config")
                    if isinstance(raw_cfg, dict):
                        cfg = ArmadaV6Config(**{k: v for k, v in raw_cfg.items() if k in ArmadaV6Config.__dataclass_fields__})
                    elif isinstance(raw_cfg, ArmadaV6Config):
                        cfg = raw_cfg
                    else:
                        cfg = ArmadaV6Config(name=name)
                    sd = payload.get("model_state_dict") or payload.get("model") or payload
                    mod = ArmadaV6Model(cfg)
                    mod.load_state_dict(sd, strict=False)
                    self.register_model(name, mod, k_loops=self.k_loops_override, max_slots=self.max_slots_override, tokenizer=tok_eff)
                    loaded += 1

        if loaded == 0 and ckpt_dir.exists():
            for name in DEFAULT_MODEL_NAMES:
                found = False
                for sdir in search_dirs:
                    for fname in (f"{name}_latest.pt", f"{name}.pt", f"{name}.pth", f"{name}.bin"):
                        cand = sdir / fname
                        if cand.exists():
                            payload = torch.load(cand, map_location="cpu", weights_only=False)
                            raw_cfg = payload.get("config") if isinstance(payload, dict) else None
                            if isinstance(raw_cfg, dict):
                                cfg = ArmadaV6Config(**{k: v for k, v in raw_cfg.items() if k in ArmadaV6Config.__dataclass_fields__})
                            elif isinstance(raw_cfg, ArmadaV6Config):
                                cfg = raw_cfg
                            else:
                                cfg = ArmadaV6Config(name=name)
                            sd = (payload.get("model_state_dict") or payload.get("model") or payload) if isinstance(payload, dict) else payload
                            mod = ArmadaV6Model(cfg)
                            mod.load_state_dict(sd, strict=False)
                            self.register_model(name, mod, k_loops=self.k_loops_override, max_slots=self.max_slots_override, tokenizer=tok_eff)
                            loaded += 1
                            found = True
                            break
                    if found:
                        break
        if loaded == 0:
            for name in DEFAULT_MODEL_NAMES:
                self.register_model(
                    name,
                    ArmadaV6Model(ArmadaV6Config(name=name)),
                    k_loops=self.k_loops_override,
                    max_slots=self.max_slots_override,
                    tokenizer=tok_eff,
                )

    def register_model(
        self,
        name: str,
        model: ArmadaV6Model,
        k_loops: Optional[int] = None,
        max_slots: Optional[int] = None,
        tokenizer: Optional[Any] = None,
    ) -> None:
        mod = model.to(device=self.device, dtype=self.dtype).eval()
        k_eff = int(k_loops if k_loops is not None else (self.k_loops_override or mod.cfg.k_loops_train))
        slots_eff = int(max_slots if max_slots is not None else (self.max_slots_override or _auto_max_slots(self.device)))
        pool = PagedRecurrentStatePool(mod, max_slots=slots_eff, k_loops=k_eff, device=self.device, dtype=self.dtype)
        runner = BucketedCUDAGraphRunner(
            mod,
            pool,
            buckets=self.buckets,
            compile_buckets=self.compile_buckets,
            use_cuda_graph=self.use_cuda_graph,
        )
        self.models[name] = mod
        self.pools[name] = pool
        self.runners[name] = runner
        self.codecs[name] = ArmadaDSLCodec(mod.cfg.vocab_size, tokenizer=tokenizer)
        self._model_locks[name] = threading.RLock()
        self.ttt_adapters[name] = BondCoreTTTSkillAdapter(mod)
        self.pto_trainers[name] = DualFieldPTOTrainer()
        self.zone_banks[name] = PersistentZoneReplayBank(num_zones=4, max_per_zone=12)
        self.mv_engines[name] = GeneralizationMultiverseGradEngine(num_universes=4, rank=8)
        self.ttt_active[name] = False

    def _resolve_model_name(self, model_name: Optional[str]) -> str:
        if model_name is None:
            return next(iter(self.models.keys()))
        if model_name not in self.models:
            raise KeyError(f"Model {model_name!r} not registered. Available: {list(self.models.keys())}")
        return model_name

    def _to_prompt_tensor(self, prompt_ids: Sequence[int] | torch.Tensor, vocab_size: int) -> torch.Tensor:
        if isinstance(prompt_ids, torch.Tensor):
            t = prompt_ids.to(device=self.device, dtype=torch.long)
            if t.dim() == 1:
                t = t.unsqueeze(0)
        else:
            ids = [int(x) % vocab_size for x in prompt_ids]
            if not ids:
                ids = [ArmadaDSLCodec.BOS_ID % vocab_size]
            t = torch.tensor([ids], dtype=torch.long, device=self.device)
        return t.clamp(0, vocab_size - 1)

    @torch.inference_mode()
    def prefill_prompt(
        self,
        model_name: str,
        token_ids: Sequence[int] | torch.Tensor,
        slot_id: Optional[int] = None,
        swarm_feedback: Optional[torch.Tensor] = None,
    ) -> Dict[str, Any]:
        """Prefill a single prompt into `slot_id` (allocating one if None) using O(1) pool state."""
        mname = self._resolve_model_name(model_name)
        with self._gpu_lock, self._model_locks[mname]:
            pool = self.pools[mname]
            runner = self.runners[mname]
            pt = self._to_prompt_tensor(token_ids, self.models[mname].cfg.vocab_size)
            assert pt.shape[0] == 1, "prefill_prompt expects a single prompt sequence"
            if slot_id is None:
                slot_id = pool.alloc_slot()
            logits, info = runner.prefill_slots(pt, [slot_id], swarm_feedback=swarm_feedback)
            return {
                "slot_id": int(slot_id),
                "next_logits": logits[0],
                "h1_energy": float(info["h1_energy"][0].item()),
                "olde_energy": float(info["olde_energy"][0].item()),
                "beta_mean": float(info["beta_mean"][0].item()),
                "cur_pos": pool.slot_pos[slot_id],
            }

    @torch.inference_mode()
    def fork_and_decode(
        self,
        model_name: str,
        prompt_ids: Sequence[int] | torch.Tensor,
        n_branches: int = 8,
        max_new_tokens: int = 64,
        temp: float = 0.8,
        top_p: float = 0.95,
        eos_id: int = 2,
        force_eager: bool = False,
        swarm_feedback: Optional[torch.Tensor] = None,
    ) -> List[Dict[str, Any]]:
        """Prefill once -> instant D2D fork_slot -> decode `n_branches` trajectories in parallel."""
        mname = self._resolve_model_name(model_name)
        n_branches = max(1, int(n_branches))
        t0 = time.perf_counter()

        with self._gpu_lock, self._model_locks[mname]:
            pool = self.pools[mname]
            runner = self.runners[mname]
            codec = self.codecs[mname]
            pt = self._to_prompt_tensor(prompt_ids, self.models[mname].cfg.vocab_size)
            if pt.shape[0] != 1:
                pt = pt[:1]

            src_slot = pool.alloc_slot()
            dst_slots: List[int] = []
            try:
                logits_src, info = runner.prefill_slots(pt, [src_slot], swarm_feedback=swarm_feedback)
                dst_slots = pool.alloc_slots(n_branches)
                pool.fork_slot(src_slot, dst_slots)
                pool.free_slot(src_slot)
                src_slot = -1

                first_logits = logits_src.expand(n_branches, -1).clone()
                gen_ids, _ = runner.decode_slots(
                    dst_slots,
                    first_logits,
                    max_new_tokens=max_new_tokens,
                    temperature=temp,
                    top_p=top_p,
                    eos_id=eos_id,
                    force_eager=force_eager,
                )
                olde_e = runner.compute_slot_olde_energy(dst_slots)
                idx_t = torch.as_tensor(dst_slots, dtype=torch.long, device=self.device)
                h1_e = pool.h1_prev.index_select(0, idx_t).squeeze(-1).float().cpu().tolist()
                beta_m = pool.last_beta.index_select(0, idx_t).squeeze(-1).float().cpu().tolist()
                olde_list = olde_e.float().cpu().tolist()
            finally:
                if src_slot >= 0:
                    pool.free_slot(src_slot)
                if dst_slots:
                    pool.free_slots(dst_slots)

        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        gen_cpu = gen_ids.cpu().tolist()
        total_toks = sum(len(row) for row in gen_cpu)
        agg_tps = total_toks / max(1e-6, elapsed_ms / 1000.0)

        self.metrics["total_requests"] += 1
        self.metrics["total_fork_searches"] += 1
        self.metrics["total_tokens_generated"] += total_toks

        results: List[Dict[str, Any]] = []
        for b_idx, toks in enumerate(gen_cpu):
            if eos_id in toks:
                toks_trim = toks[: toks.index(eos_id) + 1]
            else:
                toks_trim = toks
            results.append({
                "branch_id": b_idx,
                "raw_decoded_dsl": codec.decode(toks_trim),
                "token_ids": toks_trim,
                "h1_energy": round(float(h1_e[b_idx]), 6),
                "olde_energy": round(float(olde_list[b_idx]), 6),
                "beta_mean": round(float(beta_m[b_idx]), 5),
                "elapsed_ms": round(elapsed_ms, 3),
                "tok_per_sec": round(agg_tps, 2),
            })
        return results

    @torch.inference_mode()
    def generate_batch(
        self,
        model_name: str,
        prompts: Sequence[Sequence[int] | str],
        max_new_tokens: int = 64,
        temperature: float | torch.Tensor = 0.0,
        top_p: float = 1.0,
        eos_id: int = 2,
        force_eager: bool = False,
    ) -> Dict[str, Any]:
        """High-throughput batched prefill + O(1) CUDA-Graph decode for up to 256+ prompts."""
        mname = self._resolve_model_name(model_name)
        codec = self.codecs[mname]
        vocab_size = self.models[mname].cfg.vocab_size
        encoded: List[List[int]] = [
            codec.encode(p) if isinstance(p, str) else [int(x) % vocab_size for x in p]
            for p in prompts
        ]
        if not encoded:
            return {"outputs": [], "total_tokens": 0, "elapsed_ms": 0.0, "tok_per_sec": 0.0}

        t0 = time.perf_counter()
        N = len(encoded)
        pool = self.pools[mname]
        runner = self.runners[mname]

        with self._gpu_lock, self._model_locks[mname]:
            # If N exceeds pool.max_slots, process in pool.max_slots chunks transparently
            chunk_lim = max(1, pool.max_slots)
            all_gen: List[Optional[List[int]]] = [None] * N
            all_h1: List[float] = [0.0] * N
            all_olde: List[float] = [0.0] * N
            all_beta: List[float] = [1.0] * N

            for c_start in range(0, N, chunk_lim):
                c_end = min(N, c_start + chunk_lim)
                c_count = c_end - c_start
                sids = pool.alloc_slots(c_count)
                try:
                    # Group prefill by exact prompt length so zero pad contamination occurs
                    by_len: Dict[int, List[int]] = {}
                    for local_i in range(c_count):
                        by_len.setdefault(len(encoded[c_start + local_i]), []).append(local_i)

                    first_logits = torch.empty((c_count, vocab_size), dtype=self.dtype, device=self.device)
                    for plen, local_indices in by_len.items():
                        pt = torch.tensor(
                            [encoded[c_start + li] for li in local_indices], dtype=torch.long, device=self.device
                        )
                        sub_sids = [sids[li] for li in local_indices]
                        lg, _ = runner.prefill_slots(pt, sub_sids)
                        idx_l = torch.as_tensor(local_indices, dtype=torch.long, device=self.device)
                        first_logits.index_copy_(0, idx_l, lg)

                    gen_t, _ = runner.decode_slots(
                        sids,
                        first_logits,
                        max_new_tokens=max_new_tokens,
                        temperature=temperature,
                        top_p=top_p,
                        eos_id=eos_id,
                        force_eager=force_eager,
                    )
                    olde_t = runner.compute_slot_olde_energy(sids)
                    idx_s = torch.as_tensor(sids, dtype=torch.long, device=self.device)
                    h1_list = pool.h1_prev.index_select(0, idx_s).squeeze(-1).float().cpu().tolist()
                    beta_list = pool.last_beta.index_select(0, idx_s).squeeze(-1).float().cpu().tolist()
                    olde_list = olde_t.float().cpu().tolist()
                    gen_cpu = gen_t.cpu().tolist()

                    for local_i in range(c_count):
                        g_i = c_start + local_i
                        toks = gen_cpu[local_i]
                        if eos_id in toks:
                            toks = toks[: toks.index(eos_id) + 1]
                        all_gen[g_i] = toks
                        all_h1[g_i] = float(h1_list[local_i])
                        all_olde[g_i] = float(olde_list[local_i])
                        all_beta[g_i] = float(beta_list[local_i])
                finally:
                    pool.free_slots(sids)

        if self.device.type == "cuda":
            torch.cuda.synchronize(self.device)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        total_tokens = sum(len(x or []) for x in all_gen)
        tok_per_sec = total_tokens / max(1e-6, elapsed_ms / 1000.0)

        self.metrics["total_requests"] += N
        self.metrics["total_tokens_generated"] += total_tokens

        outputs = []
        for i in range(N):
            toks = all_gen[i] or []
            outputs.append({
                "index": i,
                "token_ids": toks,
                "raw_decoded_dsl": codec.decode(toks),
                "h1_energy": round(all_h1[i], 6),
                "olde_energy": round(all_olde[i], 6),
                "beta_mean": round(all_beta[i], 5),
            })
        return {
            "model": mname,
            "batch_size": N,
            "outputs": outputs,
            "total_tokens": total_tokens,
            "elapsed_ms": round(elapsed_ms, 3),
            "tok_per_sec": round(tok_per_sec, 2),
        }

    @torch.inference_mode()
    def consensus_decode(
        self,
        prompt_ids: Sequence[int] | torch.Tensor,
        max_new_tokens: int = 48,
        n_branches_per_model: int = 2,
        temp: float = 0.6,
        top_p: float = 0.95,
        eos_id: int = 2,
    ) -> Dict[str, Any]:
        """Run all co-resident models + ArmadaV6SwarmBus coupling, returning consensus & H^1 gap."""
        t0 = time.perf_counter()
        with self._gpu_lock:
            model_names = list(self.models.keys())[:5]
            active_models = [self.models[n] for n in model_names]
            if len(active_models) >= 2 and (not self._custom_swarm_bus):
                expected_dims = tuple(m.cfg.d_model for m in active_models)
                if self.swarm_bus.d_models != expected_dims:
                    self.swarm_bus = ArmadaV6SwarmBus.from_models(active_models, bus_dim=128).to(
                        device=self.device, dtype=self.dtype
                    ).eval()
            first_m = active_models[0]
            pt = self._to_prompt_tensor(prompt_ids, first_m.cfg.vocab_size)

            # 1. Latent swarm pass through ArmadaV6SwarmBus (supports 5 models natively; pads if <5)
            hiddens: List[torch.Tensor] = []
            for mname in model_names:
                with self._model_locks[mname]:
                    mod = self.models[mname].eval()
                    pool = self.pools[mname]
                    runner = self.runners[mname]
                    if pt.shape[1] >= mod.ngram_prior.max_order:
                        _, aux = mod(pt, k_loops=pool.K, return_aux=True)
                        hiddens.append(aux["hidden_final"])
                    else:
                        tmp_s = pool.alloc_slot()
                        try:
                            _, p_info = runner.prefill_slots(pt, [tmp_s])
                            hiddens.append(p_info["hidden_final"])
                        finally:
                            pool.free_slot(tmp_s)
            while len(hiddens) < self.swarm_bus.n_models:
                hiddens.append(hiddens[-1])

            bus_out = self.swarm_bus(hiddens[: self.swarm_bus.n_models])
            h1_con = float(bus_out["swarm_h1_consensus"].item())
            h1_adv = float(bus_out["swarm_h1_adversarial"].item())
            h1_gap = h1_adv - h1_con
            feedbacks = bus_out["feedbacks"]

            # 2. Fork & decode per co-resident model conditioned on swarm feedback
            per_model_outputs: Dict[str, List[Dict[str, Any]]] = {}
            candidate_map: Dict[Tuple[int, ...], Dict[str, Any]] = {}

            for m_idx, mname in enumerate(model_names):
                branches = self.fork_and_decode(
                    mname,
                    pt,
                    n_branches=n_branches_per_model,
                    max_new_tokens=max_new_tokens,
                    temp=temp,
                    top_p=top_p,
                    eos_id=eos_id,
                    swarm_feedback=feedbacks[m_idx],
                )
                per_model_outputs[mname] = branches
                for br in branches:
                    key = tuple(br["token_ids"])
                    entry = candidate_map.setdefault(
                        key,
                        {
                            "token_ids": br["token_ids"],
                            "raw_decoded_dsl": br["raw_decoded_dsl"],
                            "discovered_by_models": [],
                            "votes": 0,
                            "h1_energies": [],
                            "olde_energies": [],
                        },
                    )
                    if mname not in entry["discovered_by_models"]:
                        entry["discovered_by_models"].append(mname)
                    entry["votes"] += 1
                    entry["h1_energies"].append(br["h1_energy"])
                    entry["olde_energies"].append(br["olde_energy"])

        # Rank consensus candidates by distinct model agreement, vote count, and lowest H^1 + OLDE energy
        ranked = sorted(
            candidate_map.values(),
            key=lambda e: (
                len(e["discovered_by_models"]),
                e["votes"],
                -(sum(e["h1_energies"]) / len(e["h1_energies"])),
                -(sum(e["olde_energies"]) / len(e["olde_energies"])),
            ),
            reverse=True,
        )
        discoveries = []
        n_models = max(1, len(model_names))
        for e in ranked[:5]:
            discoveries.append({
                "raw_decoded_dsl": e["raw_decoded_dsl"],
                "token_ids": e["token_ids"],
                "discovered_by_models": e["discovered_by_models"],
                "inter_model_agreement": round(len(e["discovered_by_models"]) / float(n_models), 4),
                "vote_count": e["votes"],
                "mean_h1_energy": round(sum(e["h1_energies"]) / len(e["h1_energies"]), 6),
                "mean_olde_energy": round(sum(e["olde_energies"]) / len(e["olde_energies"]), 6),
            })

        # Token-level pairwise agreement of top-1 greedy/primary branch across models
        top_seqs = [per_model_outputs[m][0]["token_ids"] for m in model_names if per_model_outputs[m]]
        if len(top_seqs) >= 2:
            min_len = max(1, min(len(s) for s in top_seqs))
            matches = [
                sum(1 for t in range(min_len) if top_seqs[0][t] == s[t]) / float(min_len)
                for s in top_seqs[1:]
            ]
            tok_agree = sum(matches) / len(matches)
        else:
            tok_agree = 1.0

        self.metrics["total_consensus_decodes"] += 1
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return {
            "models": model_names,
            "discoveries": discoveries,
            "top_discovery": discoveries[0] if discoveries else None,
            "inter_model_token_agreement": round(float(tok_agree), 4),
            "swarm_h1_consensus": round(h1_con, 6),
            "swarm_h1_adversarial": round(h1_adv, 6),
            "h1_sheaf_gap": round(h1_gap, 6),
            "per_model_outputs": per_model_outputs,
            "elapsed_ms": round(elapsed_ms, 3),
        }

    def online_ttt_rl_step(
        self,
        model_name: str,
        prompt_ids: Sequence[int] | torch.Tensor,
        target_ids: Sequence[int] | torch.Tensor,
        reward: float | Sequence[float],
        zone: int = 0,
        val_prompt_ids: Optional[Sequence[int] | torch.Tensor] = None,
        val_target_ids: Optional[Sequence[int] | torch.Tensor] = None,
        ttt_steps: int = 4,
        ttt_lr: float = 5e-3,
        mv_steps: int = 3,
        mv_lr: float = 1e-3,
        pto_lr: float = 2e-4,
        keep_bond_cores: bool = True,
    ) -> Dict[str, Any]:
        """Thread-safe online RL/TTT/MultiverseGrad weight update without restarting CUDA Graphs."""
        mname = self._resolve_model_name(model_name)
        t0 = time.perf_counter()

        with self._gpu_lock, self._model_locks[mname]:
            mod = self.models[mname]
            runner = self.runners[mname]
            vocab_size = mod.cfg.vocab_size
            runner.invalidate_cache()

            p_t = self._to_prompt_tensor(prompt_ids, vocab_size)[:, -128:]
            tgt_t = self._to_prompt_tensor(target_ids, vocab_size)[:, :128]
            if tgt_t.shape[0] != p_t.shape[0]:
                tgt_t = tgt_t.expand(p_t.shape[0], -1)

            seqs = torch.cat([p_t, tgt_t], dim=1)
            plen = p_t.shape[1]
            action_mask = torch.zeros_like(seqs, dtype=torch.bool)
            action_mask[:, plen:] = True

            labels = seqs.clone()
            labels[:, :plen] = -100

            if isinstance(reward, (list, tuple)):
                adv = torch.tensor(reward, dtype=torch.float32, device=self.device)
            else:
                adv = torch.full((seqs.shape[0],), float(reward), dtype=torch.float32, device=self.device)

            # 1. Persistent 4-Zone Replay Bank + AsymmetricSoftNullspaceBank + DualFieldPTOTrainer (CISPO)
            if mname not in self.optimizers:
                self.optimizers[mname] = RiemannianAdamW(mod.parameters(), lr=pto_lr)
            opt = self.optimizers[mname]
            zbank = self.zone_banks[mname]
            pto = self.pto_trainers[mname]

            z_id = int(zone) % 4
            zbank.add(z_id, seqs)
            nb_stats = {"num_projected_layers": 0, "mean_selectivity": 1.0}
            if len(zbank.as_dict()) >= 2:
                nb_stats = pto.null_bank.fit_from_batches(mod, zbank.as_dict())

            pto_stats = pto.cispo_step(mod, opt, seqs, action_mask, adv, active_zone=z_id)

            # 2. GeneralizationMultiverseGradEngine if held-out validation split is provided
            mv_stats: Dict[str, Any] = {"mv_delta_norm": 0.0, "mv_best_loss": 0.0, "boltz_weights": []}
            if val_prompt_ids is not None and val_target_ids is not None:
                vp_t = self._to_prompt_tensor(val_prompt_ids, vocab_size)
                vt_t = self._to_prompt_tensor(val_target_ids, vocab_size)
                if vt_t.shape[0] != vp_t.shape[0]:
                    vt_t = vt_t.expand(vp_t.shape[0], -1)
                val_seqs = torch.cat([vp_t, vt_t], dim=1)
                val_labels = val_seqs.clone()
                val_labels[:, : vp_t.shape[1]] = -100
                mv_stats = self.mv_engines[mname].run_burst(
                    mod,
                    seqs,
                    labels,
                    steps=mv_steps,
                    lr=mv_lr,
                    val_ids=val_seqs,
                    val_targets=val_labels,
                )

            # 3. BondCoreTTTSkillAdapter: adapts compact MPO bond cores and KEEPS them merged!
            ttt_loss = self.ttt_adapters[mname].adapt(seqs, labels, steps=ttt_steps, lr=ttt_lr)
            if not keep_bond_cores:
                self.ttt_adapters[mname].unmerge()
                self.ttt_active[mname] = False
            else:
                self.ttt_active[mname] = True

            mod.eval()
            # 4. In-place _hoist_ops() refresh preserves all CUDA Graph pointers!
            runner.refresh_weights()

        self.metrics["total_ttt_updates"] += 1
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return {
            "model": mname,
            "zone": z_id,
            "ttt_loss": ttt_loss,
            "bond_cores_active": self.ttt_active[mname],
            "pto_cispo_loss": pto_stats["pto_cispo_loss"],
            "pto_entropy": pto_stats["pto_entropy"],
            "pto_grad_retention": pto_stats["pto_grad_retention"],
            "nullspace_selectivity": nb_stats["mean_selectivity"],
            "nullspace_layers": nb_stats["num_projected_layers"],
            "mv_delta_norm": mv_stats["mv_delta_norm"],
            "mv_best_loss": mv_stats["mv_best_loss"],
            "boltz_weights": mv_stats["boltz_weights"],
            "elapsed_ms": round(elapsed_ms, 3),
        }

    def unmerge_ttt(self, model_name: str) -> None:
        mname = self._resolve_model_name(model_name)
        with self._model_locks[mname]:
            self.runners[mname].invalidate_cache()
            self.ttt_adapters[mname].unmerge()
            self.ttt_active[mname] = False
            self.runners[mname].refresh_weights()

    def status_summary(self) -> Dict[str, Any]:
        vram_alloc_mb = torch.cuda.memory_allocated(self.device) / 1e6 if self.device.type == "cuda" else 0.0
        vram_peak_mb = torch.cuda.max_memory_allocated(self.device) / 1e6 if self.device.type == "cuda" else 0.0
        return {
            "status": "ok",
            "device": str(self.device),
            "dtype": str(self.dtype),
            "vram_allocated_mb": round(vram_alloc_mb, 2),
            "vram_peak_mb": round(vram_peak_mb, 2),
            "models": {
                name: {
                    "k_loops": self.pools[name].K,
                    "pool": self.pools[name].memory_stats(),
                    "captured_buckets": self.runners[name].captured_buckets(),
                    "ttt_active": self.ttt_active[name],
                }
                for name in self.models
            },
            "metrics": dict(self.metrics),
        }


# ---------------------------------------------------------------------------
# FastAPI OpenAI / vLLM-compatible + Armada-Native HTTP Server
# ---------------------------------------------------------------------------

class CompletionRequest(BaseModel):
    model: Optional[str] = None
    prompt: Optional[str | List[str]] = None
    prompt_ids: Optional[List[int]] = None
    max_tokens: int = Field(default=64, ge=1, le=4096)
    temperature: float = Field(default=0.7, ge=0.0, le=5.0)
    top_p: float = Field(default=0.95, ge=0.0, le=1.0)
    n: int = Field(default=1, ge=1, le=256)
    eos_id: int = 2


class ChatMessage(BaseModel):
    role: str
    content: str


class ChatCompletionRequest(BaseModel):
    model: Optional[str] = None
    messages: List[ChatMessage]
    max_tokens: int = Field(default=64, ge=1, le=4096)
    temperature: float = Field(default=0.7, ge=0.0, le=5.0)
    top_p: float = Field(default=0.95, ge=0.0, le=1.0)
    n: int = Field(default=1, ge=1, le=256)
    eos_id: int = 2


class GenerateBatchRequest(BaseModel):
    model: Optional[str] = None
    prompts: Optional[List[str]] = None
    prompt_ids_batch: Optional[List[List[int]]] = None
    max_new_tokens: int = Field(default=64, ge=1, le=4096)
    temperature: float = Field(default=0.0, ge=0.0, le=5.0)
    top_p: float = Field(default=1.0, ge=0.0, le=1.0)
    eos_id: int = 2


class ForkSearchRequest(BaseModel):
    model: Optional[str] = None
    prompt: Optional[str] = None
    prompt_ids: Optional[List[int]] = None
    n_branches: int = Field(default=16, ge=1, le=512)
    n_candidates: Optional[int] = Field(default=None, ge=1, le=512)
    max_new_tokens: int = Field(default=64, ge=1, le=4096)
    max_tokens: Optional[int] = Field(default=None, ge=1, le=4096)
    temperature: float = Field(default=0.8, ge=0.0, le=5.0)
    top_p: float = Field(default=0.95, ge=0.0, le=1.0)
    eos_id: int = 2
    track: Optional[str] = None
    problem_id: Optional[str] = None


class TTTUpdateRequest(BaseModel):
    model: Optional[str] = None
    prompt: Optional[str] = None
    completion: Optional[str] = None
    prompt_ids: Optional[List[int]] = None
    target_ids: Optional[List[int]] = None
    reward: float = 1.0
    zone: int = 0
    track: Optional[str] = None
    problem_id: Optional[str] = None
    val_prompt_ids: Optional[List[int]] = None
    val_target_ids: Optional[List[int]] = None
    ttt_steps: int = 4
    ttt_lr: float = 5e-3
    mv_steps: int = 3
    keep_bond_cores: bool = True


class ConsensusDecodeRequest(BaseModel):
    prompt: Optional[str] = None
    prompt_ids: Optional[List[int]] = None
    max_new_tokens: int = Field(default=48, ge=1, le=2048)
    n_branches_per_model: int = Field(default=2, ge=1, le=32)
    temperature: float = Field(default=0.6, ge=0.0, le=5.0)
    top_p: float = Field(default=0.95, ge=0.0, le=1.0)
    eos_id: int = 2


def create_app(engine: ArmadaVLLMEngine) -> Any:
    """Create the OpenAI/vLLM + Armada-native FastAPI (or Starlette-compat) HTTP server."""

    async def health() -> Dict[str, Any]:
        return engine.status_summary()

    async def list_models() -> Dict[str, Any]:
        now = int(time.time())
        data = []
        for name, mod in engine.models.items():
            pb = mod.parameter_breakdown()
            data.append({
                "id": name,
                "object": "model",
                "created": now,
                "owned_by": "armada-v6",
                "parameter_breakdown": pb,
                "k_loops": engine.pools[name].K,
                "max_slots": engine.pools[name].max_slots,
            })
        return {"object": "list", "data": data}

    async def metrics() -> Dict[str, Any]:
        return engine.status_summary()

    async def completions(req: CompletionRequest) -> Dict[str, Any]:
        try:
            mname = engine._resolve_model_name(req.model)
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

        codec = engine.codecs[mname]
        if req.prompt_ids is not None:
            pids = req.prompt_ids
        elif isinstance(req.prompt, list):
            batch_res = await asyncio.to_thread(
                engine.generate_batch,
                mname,
                req.prompt,
                req.max_tokens,
                req.temperature,
                req.top_p,
                req.eos_id,
            )
            return {
                "id": f"cmpl-{uuid.uuid4().hex[:12]}",
                "object": "text_completion",
                "created": int(time.time()),
                "model": mname,
                "choices": [
                    {
                        "index": o["index"],
                        "text": o["raw_decoded_dsl"],
                        "token_ids": o["token_ids"],
                        "finish_reason": "length",
                    }
                    for o in batch_res["outputs"]
                ],
                "usage": {"completion_tokens": batch_res["total_tokens"]},
            }
        else:
            pids = codec.encode(req.prompt or "")

        branches = await asyncio.to_thread(
            engine.fork_and_decode,
            mname,
            pids,
            req.n,
            req.max_tokens,
            req.temperature,
            req.top_p,
            req.eos_id,
        )
        comp_toks = sum(len(b["token_ids"]) for b in branches)
        return {
            "id": f"cmpl-{uuid.uuid4().hex[:12]}",
            "object": "text_completion",
            "created": int(time.time()),
            "model": mname,
            "choices": [
                {
                    "index": b["branch_id"],
                    "text": b["raw_decoded_dsl"],
                    "token_ids": b["token_ids"],
                    "h1_energy": b["h1_energy"],
                    "olde_energy": b["olde_energy"],
                    "beta_mean": b["beta_mean"],
                    "finish_reason": "stop" if (b["token_ids"] and b["token_ids"][-1] == req.eos_id) else "length",
                }
                for b in branches
            ],
            "usage": {
                "prompt_tokens": len(pids),
                "completion_tokens": comp_toks,
                "total_tokens": len(pids) + comp_toks,
            },
        }

    async def chat_completions(req: ChatCompletionRequest) -> Dict[str, Any]:
        try:
            mname = engine._resolve_model_name(req.model)
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

        codec = engine.codecs[mname]
        joined = "\n".join(f"{m.role}: {m.content}" for m in req.messages)
        pids = codec.encode(joined)
        branches = await asyncio.to_thread(
            engine.fork_and_decode,
            mname,
            pids,
            req.n,
            req.max_tokens,
            req.temperature,
            req.top_p,
            req.eos_id,
        )
        comp_toks = sum(len(b["token_ids"]) for b in branches)
        return {
            "id": f"chatcmpl-{uuid.uuid4().hex[:12]}",
            "object": "chat.completion",
            "created": int(time.time()),
            "model": mname,
            "choices": [
                {
                    "index": b["branch_id"],
                    "message": {"role": "assistant", "content": b["raw_decoded_dsl"]},
                    "token_ids": b["token_ids"],
                    "finish_reason": "stop" if (b["token_ids"] and b["token_ids"][-1] == req.eos_id) else "length",
                }
                for b in branches
            ],
            "usage": {
                "prompt_tokens": len(pids),
                "completion_tokens": comp_toks,
                "total_tokens": len(pids) + comp_toks,
            },
        }

    async def armada_generate_batch(req: GenerateBatchRequest) -> Dict[str, Any]:
        try:
            mname = engine._resolve_model_name(req.model)
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc
        items: Sequence[Sequence[int] | str]
        if req.prompt_ids_batch is not None:
            items = req.prompt_ids_batch
        elif req.prompts is not None:
            items = req.prompts
        else:
            raise HTTPException(status_code=400, detail="Provide `prompts` or `prompt_ids_batch`.")
        return await asyncio.to_thread(
            engine.generate_batch,
            mname,
            items,
            req.max_new_tokens,
            req.temperature,
            req.top_p,
            req.eos_id,
        )

    async def armada_fork_search(req: ForkSearchRequest) -> Dict[str, Any]:
        try:
            mname = engine._resolve_model_name(req.model)
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc
        codec = engine.codecs[mname]
        pids = req.prompt_ids if req.prompt_ids is not None else codec.encode(req.prompt or "")
        n_br = int(req.n_candidates if req.n_candidates is not None else req.n_branches)
        max_nt = int(req.max_tokens if req.max_tokens is not None else req.max_new_tokens)
        branches = await asyncio.to_thread(
            engine.fork_and_decode,
            mname,
            pids,
            n_br,
            max_nt,
            req.temperature,
            req.top_p,
            req.eos_id,
        )
        for b in branches:
            if "discovered_by_model" not in b:
                b["discovered_by_model"] = mname
        return {
            "model": mname,
            "n_branches": len(branches),
            "branches": branches,
        }

    async def armada_ttt_update(req: TTTUpdateRequest) -> Dict[str, Any]:
        try:
            mname = engine._resolve_model_name(req.model)
        except KeyError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc
        codec = engine.codecs[mname]
        pids = req.prompt_ids if req.prompt_ids is not None else codec.encode(req.prompt or "<PROB>")
        tids = req.target_ids if req.target_ids is not None else codec.encode(req.completion or "")
        if not tids:
            tids = list(pids[-min(len(pids), 16):])
        return await asyncio.to_thread(
            engine.online_ttt_rl_step,
            mname,
            pids,
            tids,
            req.reward,
            req.zone,
            req.val_prompt_ids,
            req.val_target_ids,
            req.ttt_steps,
            req.ttt_lr,
            req.mv_steps,
            1e-3,
            2e-4,
            req.keep_bond_cores,
        )

    async def armada_consensus_decode(req: ConsensusDecodeRequest) -> Dict[str, Any]:
        first_name = next(iter(engine.models.keys()))
        pids = req.prompt_ids if req.prompt_ids is not None else engine.codecs[first_name].encode(req.prompt or "")
        return await asyncio.to_thread(
            engine.consensus_decode,
            pids,
            req.max_new_tokens,
            req.n_branches_per_model,
            req.temperature,
            req.top_p,
            req.eos_id,
        )

    try:
        app = FastAPI(title="Armada-vLLM Non-Transformer Serving API", version="6.0.0")
        app.state.engine = engine
        app.add_api_route("/health", health, methods=["GET"])
        app.add_api_route("/v1/models", list_models, methods=["GET"])
        app.add_api_route("/metrics", metrics, methods=["GET"])
        app.add_api_route("/v1/completions", completions, methods=["POST"])
        app.add_api_route("/v1/chat/completions", chat_completions, methods=["POST"])
        app.add_api_route("/v1/armada/generate_batch", armada_generate_batch, methods=["POST"])
        app.add_api_route("/v1/armada/fork_search", armada_fork_search, methods=["POST"])
        app.add_api_route("/v1/armada/ttt_update", armada_ttt_update, methods=["POST"])
        app.add_api_route("/v1/armada/consensus_decode", armada_consensus_decode, methods=["POST"])
        return app
    except TypeError:
        # Clean Starlette ASGI fallback when local fastapi <0.116 is paired with starlette >=1.0
        def _wrap_get(fn):
            async def _ep(_request: Request) -> JSONResponse:
                return JSONResponse(await fn())
            return _ep

        def _wrap_post(fn, schema_cls: type[BaseModel]):
            async def _ep(request: Request) -> JSONResponse:
                try:
                    raw = await request.json()
                    parsed = schema_cls.model_validate(raw)
                    return JSONResponse(await fn(parsed))
                except ValidationError as exc:
                    return JSONResponse({"detail": exc.errors()}, status_code=422)
                except HTTPException as exc:
                    return JSONResponse({"detail": exc.detail}, status_code=exc.status_code)
            return _ep

        app = Starlette(
            routes=[
                Route("/health", _wrap_get(health), methods=["GET"]),
                Route("/v1/models", _wrap_get(list_models), methods=["GET"]),
                Route("/metrics", _wrap_get(metrics), methods=["GET"]),
                Route("/v1/completions", _wrap_post(completions, CompletionRequest), methods=["POST"]),
                Route("/v1/chat/completions", _wrap_post(chat_completions, ChatCompletionRequest), methods=["POST"]),
                Route("/v1/armada/generate_batch", _wrap_post(armada_generate_batch, GenerateBatchRequest), methods=["POST"]),
                Route("/v1/armada/fork_search", _wrap_post(armada_fork_search, ForkSearchRequest), methods=["POST"]),
                Route("/v1/armada/ttt_update", _wrap_post(armada_ttt_update, TTTUpdateRequest), methods=["POST"]),
                Route("/v1/armada/consensus_decode", _wrap_post(armada_consensus_decode, ConsensusDecodeRequest), methods=["POST"]),
            ]
        )
        app.state.engine = engine
        return app


def main() -> None:
    import argparse
    import uvicorn

    ap = argparse.ArgumentParser(description="Armada-vLLM High-Throughput Non-Transformer Serving Server")
    ap.add_argument("--checkpoint_dir", type=str, default=None)
    ap.add_argument("--host", type=str, default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8000)
    ap.add_argument("--max_slots", type=int, default=None)
    ap.add_argument("--k_loops", type=int, default=None)
    ap.add_argument("--buckets", type=str, default="1,4,8,16,32,64,128,256")
    ap.add_argument("--warmup_buckets", type=str, default="1,8,32,64")
    ap.add_argument("--heterogeneous", action="store_true")
    ap.add_argument("--no_cuda_graph", action="store_true")
    args = ap.parse_args()

    buckets = tuple(int(x.strip()) for x in args.buckets.split(",") if x.strip())
    warmup = tuple(int(x.strip()) for x in args.warmup_buckets.split(",") if x.strip())

    engine = ArmadaVLLMEngine.create_five_model_fleet(
        checkpoint_dir=args.checkpoint_dir,
        max_slots=args.max_slots,
        k_loops=args.k_loops,
        buckets=buckets,
        use_cuda_graph=not args.no_cuda_graph,
        heterogeneous=args.heterogeneous,
    )
    if warmup and not args.no_cuda_graph:
        for runner in engine.runners.values():
            runner.warmup(warmup)

    app = create_app(engine)
    uvicorn.run(app, host=args.host, port=args.port, log_level="info")


if __name__ == "__main__":
    main()

