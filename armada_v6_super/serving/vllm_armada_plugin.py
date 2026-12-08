"""Custom vLLM Model & O(1) State-Cache Plugin for Armada V6.

Designed to be imported directly inside `/workspace/vllm_armada_fork` or standalone:
  - Registers `ArmadaV6ForCausalLM` with `vllm.model_executor.models.registry.ModelRegistry`
    when `vllm` is installed.
  - Provides `ArmadaV6StateCache`, an O(1) recurrent state-cache adapter mirroring
    vLLM's Mamba/SSM linear-state caching (zero Transformer KV-cache pages).
  - Implements `ArmadaV6ForCausalLM` (`forward`, `compute_logits`, `load_weights`).
"""

from __future__ import annotations

import importlib.util
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model
from core.manifolds import rms_norm
from serving.armada_vllm import BucketedCUDAGraphRunner, PagedRecurrentStatePool


VLLM_AVAILABLE: bool = importlib.util.find_spec("vllm") is not None


class ArmadaV6StateCache:
    """O(1) recurrent state cache adapter mirroring Mamba/SSM linear-state caching in vLLM.

    Wraps `PagedRecurrentStatePool` + `BucketedCUDAGraphRunner` behind a Mamba/SSM-style
    slot-indexed cache manager interface (`allocate_slots`, `fork_slot`, `free_slot`,
    `copy_state`, `get_state_tensors`).
    """

    def __init__(
        self,
        model: ArmadaV6Model,
        max_slots: Optional[int] = None,
        k_loops: Optional[int] = None,
        use_cuda_graph: bool = True,
    ):
        self.model = model
        self.pool = PagedRecurrentStatePool(model, max_slots=max_slots, k_loops=k_loops)
        self.runner = BucketedCUDAGraphRunner(model, self.pool, use_cuda_graph=use_cuda_graph)

    @property
    def max_slots(self) -> int:
        return self.pool.max_slots

    @property
    def num_free_slots(self) -> int:
        return self.pool.num_free

    def allocate_slots(self, num_requests: int = 1) -> List[int]:
        slots = self.pool.alloc_slots(num_requests)
        self.pool.reset_slots(slots)
        return slots

    def free_slot(self, slot_id: int) -> None:
        self.runner.invalidate_cache()
        self.pool.free_slot(slot_id)

    def fork_slot(self, src_slot: int, dst_slots: Sequence[int] | int) -> List[int]:
        self.runner.flush_all()
        return self.pool.fork_slot(src_slot, dst_slots)

    def copy_state(self, src_slot: int, dst_slot: int) -> None:
        self.fork_slot(src_slot, [dst_slot])

    def get_state_tensors(self, slot_id: int) -> Dict[str, torch.Tensor]:
        """Return zero-copy views of all O(1) recurrent state tensors for `slot_id`."""
        return {
            "delta_S": self.pool.delta_S[slot_id],
            "fast_W1": self.pool.fast_W1[slot_id],
            "fast_W2": self.pool.fast_W2[slot_id],
            "kuramoto_z_re": self.pool.kuramoto_z_re[slot_id],
            "kuramoto_z_im": self.pool.kuramoto_z_im[slot_id],
            "spectral_carrier_z_re": self.pool.spectral_carrier_z_re[slot_id],
            "spectral_carrier_z_im": self.pool.spectral_carrier_z_im[slot_id],
            "sheaf_hubs": self.pool.sheaf_hubs[slot_id],
            "core_hyp_ring": self.pool.core_hyp_ring[slot_id],
            "core_nca_ring": self.pool.core_nca_ring[slot_id],
            "ngram_win": self.pool.ngram_win[slot_id],
            "h1_prev": self.pool.h1_prev[slot_id],
        }

    def memory_stats(self) -> Dict[str, Any]:
        return self.pool.memory_stats()


def _extract_armada_config(vllm_config: Any, armada_config: Optional[ArmadaV6Config]) -> ArmadaV6Config:
    if armada_config is not None:
        return armada_config
    if vllm_config is None:
        return ArmadaV6Config()
    hf_cfg = getattr(getattr(vllm_config, "model_config", None), "hf_config", None) or vllm_config
    defaults = ArmadaV6Config()
    kwargs: Dict[str, Any] = {}
    for field_name in defaults.__dataclass_fields__:
        if hasattr(hf_cfg, field_name):
            kwargs[field_name] = getattr(hf_cfg, field_name)
    return ArmadaV6Config(**kwargs)


class ArmadaV6ForCausalLM(nn.Module):
    """vLLM-compatible CausalLM wrapper for non-transformer Armada V6 models."""

    has_inner_state = True
    is_attention_free = True

    def __init__(
        self,
        vllm_config: Any = None,
        armada_config: Optional[ArmadaV6Config] = None,
        max_slots: Optional[int] = None,
        k_loops: Optional[int] = None,
        prefix: str = "",
    ):
        super().__init__()
        self.vllm_config = vllm_config
        self.prefix = prefix
        self.config = _extract_armada_config(vllm_config, armada_config)
        self.model = ArmadaV6Model(self.config)
        self.k_loops = int(k_loops if k_loops is not None else self.config.k_loops_train)
        self._state_cache: Optional[ArmadaV6StateCache] = None
        self._max_slots = max_slots

    def get_or_create_state_cache(self, use_cuda_graph: bool = True) -> ArmadaV6StateCache:
        if self._state_cache is None:
            self._state_cache = ArmadaV6StateCache(
                self.model,
                max_slots=self._max_slots,
                k_loops=self.k_loops,
                use_cuda_graph=use_cuda_graph,
            )
        return self._state_cache

    def _forward_hidden_sequence(self, input_ids: torch.Tensor) -> torch.Tensor:
        """Compute final normalized hidden representations `[B, T, d_model]` without materializing logits."""
        m = self.model
        c = self.config
        K = self.k_loops
        h_embed = m.embed.embed(input_ids)
        h = m.ngram_prior(input_ids, h_embed)
        h, _ = m.pre_block(h, return_state=False)

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        h1_prev: Optional[torch.Tensor] = None
        for l_idx in range(K):
            q, p, h1_prev, _, _ = m._run_one_symplectic_loop(
                q, p, u_inject, q.new_tensor(l_idx), h1_prev,
                mu_stuck=None, repulsion_strength=0.0, compute_metrics=False, loop_idx_int=l_idx,
            )

        h = q + m.branch_up(F.silu(m.branch_down(q)))
        h, _ = m.post_block(h, return_state=False)
        carrier_out, _ = m.spectral_carrier(h_embed, compute_metrics=False, return_state=False)
        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        return h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

    @torch.inference_mode()
    def forward(
        self,
        input_ids: torch.Tensor,
        positions: Optional[torch.Tensor] = None,
        kv_caches: Optional[Any] = None,
        attn_metadata: Optional[Any] = None,
        intermediate_tensors: Optional[Any] = None,
        state_slot_ids: Optional[Sequence[int]] = None,
        **kwargs: Any,
    ) -> torch.Tensor:
        """vLLM-compatible forward returning hidden states `[..., d_model]`.

        When `state_slot_ids` (or an `ArmadaV6StateCache` in `kv_caches`) is passed:
          - `T > 1` executes exact prefill into those O(1) slots.
          - `T == 1` executes the O(1) recurrent step using `ArmadaV6StateCache`.
        Otherwise runs stateless sequence forward over `[B, T]` (or `[1, N]` for flat vLLM inputs).
        """
        _ = (positions, attn_metadata, intermediate_tensors, kwargs)
        was_1d = (input_ids.dim() == 1)
        ids_2d = input_ids.unsqueeze(0) if was_1d else input_ids

        cache: Optional[ArmadaV6StateCache] = kv_caches if isinstance(kv_caches, ArmadaV6StateCache) else self._state_cache
        if state_slot_ids is not None:
            if cache is None:
                cache = self.get_or_create_state_cache()
            if ids_2d.shape[1] == 1:
                # Run 1-token O(1) step in pool and extract hidden state proxy via logits/embed?
                # Wait: compute_logits calls model.embed.logits, so if we run runner.step_slots we also have logits;
                # to preserve vLLM forward->compute_logits separation cleanly, run O(1) hidden step directly:
                hidden = self._step_hidden_with_cache(cache, state_slot_ids, ids_2d)
            else:
                _, info = cache.runner.prefill_slots(ids_2d, state_slot_ids)
                hidden = info["hidden_final"]
        else:
            hidden = self._forward_hidden_sequence(ids_2d)

        return hidden.squeeze(0) if was_1d else hidden

    @torch.inference_mode()
    def _step_hidden_with_cache(
        self,
        cache: ArmadaV6StateCache,
        slot_ids: Sequence[int],
        tok_2d: torch.Tensor,
    ) -> torch.Tensor:
        """Execute O(1)-state 1-token hidden transition on `cache` slots for `ArmadaV6ForCausalLM`."""
        m = self.model
        pool = cache.pool
        ops = cache.runner.hoisted_ops
        n = len(slot_ids)
        idx = torch.as_tensor(list(slot_ids), dtype=torch.long, device=pool.device)

        pos_val = pool.slot_pos[slot_ids[0]]
        pos = torch.tensor([pos_val], dtype=torch.long, device=pool.device)

        # Gather slices for `slot_ids`
        ng_win = pool.ngram_win.index_select(0, idx)
        pre_S = pool.pre_delta_S.index_select(0, idx)[:, 0]
        pre_W1 = pool.pre_W1.index_select(0, idx)[:, 0]
        pre_W2 = pool.pre_W2.index_select(0, idx)[:, 0]
        pre_a1 = pool.pre_acc1.index_select(0, idx)[:, 0]
        pre_a2 = pool.pre_acc2.index_select(0, idx)[:, 0]

        h_embed = m.embed.embed(tok_2d)
        h = m.ngram_prior.step_with_window(tok_2d, ng_win, h_embed)
        h = m.pre_block.step_with_state(h, pos, pre_S, pre_W1, pre_W2, pre_a1, pre_a2)
        pool.ngram_win.index_copy_(0, idx, ng_win)
        pool.pre_delta_S[:, 0].index_copy_(0, idx, pre_S)
        pool.pre_W1[:, 0].index_copy_(0, idx, pre_W1)
        pool.pre_W2[:, 0].index_copy_(0, idx, pre_W2)
        pool.pre_acc1[:, 0].index_copy_(0, idx, pre_a1)
        pool.pre_acc2[:, 0].index_copy_(0, idx, pre_a2)

        q = h
        p = torch.zeros_like(h)
        u_inject = h_embed
        h1_cur: Optional[torch.Tensor] = pool.h1_prev.index_select(0, idx)
        L = pool.L

        for l_idx in range(pool.K):
            q = m.loop_clock(q, l_idx, cached_table=ops["clock"])
            for j, blk in enumerate(m.core_layers):
                slot = l_idx * L + j
                cS = pool.delta_S[idx, slot]
                cW1 = pool.fast_W1[idx, slot]
                cW2 = pool.fast_W2[idx, slot]
                ca1 = pool.core_acc1[idx, slot]
                ca2 = pool.core_acc2[idx, slot]
                czr = pool.kuramoto_z_re[idx, slot]
                czi = pool.kuramoto_z_im[idx, slot]
                csheaf = pool.sheaf_hubs[idx, slot]
                chyp = pool.core_hyp_ring[idx, slot]
                use_prev = h1_cur if (l_idx > 0 or j > 0) else None
                q, p, h1_next, _ = blk.step_with_state(
                    q, p, u_inject, pos, use_prev,
                    cS, cW1, cW2, ca1, ca2, czr, czi, csheaf, chyp,
                    ops["kuramoto"][j], ops["cayley"][j],
                )
                pool.delta_S[idx, slot] = cS
                pool.fast_W1[idx, slot] = cW1
                pool.fast_W2[idx, slot] = cW2
                pool.core_acc1[idx, slot] = ca1
                pool.core_acc2[idx, slot] = ca2
                pool.kuramoto_z_re[idx, slot] = czr
                pool.kuramoto_z_im[idx, slot] = czi
                pool.sheaf_hubs[idx, slot] = csheaf
                pool.core_hyp_ring[idx, slot] = chyp
                h1_cur = h1_next
            nca_r = pool.core_nca_ring[idx, l_idx]
            q = m.nca.step_with_cache(q, nca_r)
            pool.core_nca_ring[idx, l_idx] = nca_r

        if h1_cur is not None:
            pool.h1_prev.index_copy_(0, idx, h1_cur.float())

        h = q + m.branch_up(F.silu(m.branch_down(q)))
        post_S = pool.post_delta_S.index_select(0, idx)[:, 0]
        post_W1 = pool.post_W1.index_select(0, idx)[:, 0]
        post_W2 = pool.post_W2.index_select(0, idx)[:, 0]
        post_a1 = pool.post_acc1.index_select(0, idx)[:, 0]
        post_a2 = pool.post_acc2.index_select(0, idx)[:, 0]
        h = m.post_block.step_with_state(h, pos, post_S, post_W1, post_W2, post_a1, post_a2)
        pool.post_delta_S[:, 0].index_copy_(0, idx, post_S)
        pool.post_W1[:, 0].index_copy_(0, idx, post_W1)
        pool.post_W2[:, 0].index_copy_(0, idx, post_W2)
        pool.post_acc1[:, 0].index_copy_(0, idx, post_a1)
        pool.post_acc2[:, 0].index_copy_(0, idx, post_a2)

        car_zr = pool.spectral_carrier_z_re.index_select(0, idx)
        car_zi = pool.spectral_carrier_z_im.index_select(0, idx)
        carrier_out, _ = m.spectral_carrier.step_with_state(h_embed, car_zr, car_zi, ops["carrier"])
        pool.spectral_carrier_z_re.index_copy_(0, idx, car_zr)
        pool.spectral_carrier_z_im.index_copy_(0, idx, car_zi)

        carrier_delta = carrier_out - h_embed
        h_rms = h.float().pow(2).mean(dim=-1, keepdim=True).add(1e-6).sqrt()
        h = h + (rms_norm(carrier_delta).float() * h_rms * torch.tanh(m.carrier_scale.float())).to(h.dtype)

        for sid in slot_ids:
            pool.slot_pos[sid] += 1
        return h

    def compute_logits(
        self,
        hidden_states: torch.Tensor,
        sampling_metadata: Optional[Any] = None,
    ) -> torch.Tensor:
        """Compute vocabulary logits from hidden states using single-beta PTO field."""
        h = hidden_states
        if sampling_metadata is not None and hasattr(sampling_metadata, "selected_token_indices"):
            sel = sampling_metadata.selected_token_indices
            if sel is not None:
                h = h.index_select(0, sel)
        beta_h = self.model.pto_field(h)
        return self.model.embed.logits(h, beta_h=beta_h)

    @torch.no_grad()
    def load_weights(self, weights: Iterable[Tuple[str, torch.Tensor]]) -> Set[str]:
        """Load PyTorch/safetensors weights into `self.model` cleanly."""
        params_dict = dict(self.model.named_parameters())
        buffers_dict = dict(self.model.named_buffers())
        loaded: Set[str] = set()

        for raw_name, tensor in weights:
            name = raw_name[6:] if raw_name.startswith("model.") else raw_name
            if name == "embed.lm_head_emb" and self.model.embed.lm_head_emb is None:
                self.model.embed.lm_head_emb = nn.Parameter(
                    torch.empty_like(self.model.embed.emb_table)
                )
                params_dict["embed.lm_head_emb"] = self.model.embed.lm_head_emb

            if name in params_dict:
                p = params_dict[name]
                if p.shape == tensor.shape:
                    p.data.copy_(tensor.to(device=p.device, dtype=p.dtype))
                    loaded.add(raw_name)
            elif name in buffers_dict:
                b = buffers_dict[name]
                if b.shape == tensor.shape:
                    b.data.copy_(tensor.to(device=b.device, dtype=b.dtype))
                    loaded.add(raw_name)

        if self._state_cache is not None:
            self._state_cache.runner.refresh_weights()
        return loaded


def register_armada_vllm_model() -> bool:
    """Register `ArmadaV6ForCausalLM` with vLLM ModelRegistry when `vllm` is installed."""
    if not VLLM_AVAILABLE:
        return False
    try:
        from vllm.model_executor.models.registry import ModelRegistry

        ModelRegistry.register_model("ArmadaV6ForCausalLM", ArmadaV6ForCausalLM)
        return True
    except Exception:
        return False
