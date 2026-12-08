"""Wave 5 Supreme Adaptive BondCoreTTT, Zero-NaN GRPO/CISPO & 2-Cycle 6-Format RSI.

Standalone pure-math DSL module (`vocab_size=512`, zero Lean 4) designed for
16-model co-resident Armada V6+ fleets:
  1. `apply_supreme_coach_ttt`:
       - 2.5x action-payload weighted cross-entropy over `<ACT>...</ACT>` spans
       - Cosine LR schedule across fast BondCoreTTT + up to 6-step Nullspace-projected
         Riemannian SFT with early-stop at `ce < 0.03`
       - 100% Zero-NaN parameter snapshot & rollback guard (on non-finite loss,
         grad_norm, or post-step weights -> immediate restore + zero_grad + halve LR)
  2. `safe_rl_update`:
       - Wraps CISPO / GRPO + 4-Zone Nullspace + MultiverseGrad with pre-step
         parameter snapshot & finite-check rollback guard
       - Uses `unbiased=False` std, clamps advantages to `[-3.0, 3.0]` and grad
         norms to `0.5` so C5-C7 GRPO NaN stalls are 100% impossible
  3. `ingest_batch_coach_inbox`:
       - Supports both legacy single-problem lesson JSONs and batch-all-slots JSONs
         (`{"batch": [...]}`) so one file updates all 16 active unsolved slots in
         a single cycle while immediately skipping/archiving solved `problem_id`s
  4. `run_supreme_6format_rsi`:
       - Fast 2-cycle 6-Format Native RSI (`compile_verified_traces_to_6format` +
         `run_v6_six_format_native_step`) across up to 14 specialist slots with
         full parameter snapshot & finite-check rollback protection.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import shutil
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import torch
import torch.nn.functional as F

from rl.generalization_engine import (
    run_v6_six_format_native_step,
    vectorized_obs_target_mask,
)
from pure_math_sprint.rsi_6format_compiler import compile_verified_traces_to_6format

__all__ = [
    "ACTION_PAYLOAD_WEIGHT",
    "TTT_EARLY_STOP_CE",
    "snapshot_params",
    "restore_params",
    "all_params_finite",
    "all_grads_finite",
    "sanitize_optimizer_state",
    "build_action_span_mask",
    "compute_action_weighted_ce",
    "apply_supreme_coach_ttt",
    "safe_rl_update",
    "ingest_batch_coach_inbox",
    "run_supreme_6format_rsi",
]

ACTION_PAYLOAD_WEIGHT: float = 2.5
TTT_EARLY_STOP_CE: float = 0.03


# ---------------------------------------------------------------------------
# Low-level Zero-NaN Snapshot, Rollback & Utility Primitives
# ---------------------------------------------------------------------------

def _pad_batch(seqs: Sequence[Sequence[int]], pad_id: int, max_len: int = 192) -> torch.Tensor:
    L = min(max_len, max(len(s) for s in seqs))
    L = max(8, L)
    out = torch.full((len(seqs), L), pad_id, dtype=torch.long)
    for i, s in enumerate(seqs):
        n = min(len(s), L)
        out[i, :n] = torch.tensor(s[:n], dtype=torch.long)
    return out


def _cosine_lr(base_lr: float, step_idx: int, total_steps: int, min_ratio: float = 0.15) -> float:
    if total_steps <= 1:
        return float(base_lr)
    progress = min(1.0, max(0.0, float(step_idx) / float(total_steps - 1)))
    scale = min_ratio + (1.0 - min_ratio) * 0.5 * (1.0 + math.cos(math.pi * progress))
    return float(base_lr) * scale


@torch.no_grad()
def snapshot_params(params: Sequence[torch.nn.Parameter], offload_cpu: bool = True) -> List[torch.Tensor]:
    """Snapshot parameter tensors before an update. Offloads CUDA params to CPU to avoid VRAM spikes."""
    snap: List[torch.Tensor] = []
    for p in params:
        if offload_cpu and p.is_cuda:
            snap.append(p.data.detach().to("cpu", copy=True))
        else:
            snap.append(p.data.detach().clone())
    return snap


@torch.no_grad()
def restore_params(params: Sequence[torch.nn.Parameter], snap: Sequence[torch.Tensor]) -> None:
    """Restore parameter tensors from a snapshot in-place."""
    for p, orig in zip(params, snap):
        p.data.copy_(orig.to(device=p.device, dtype=p.dtype))


@torch.no_grad()
def all_params_finite(params: Iterable[torch.nn.Parameter]) -> bool:
    for p in params:
        if not bool(torch.isfinite(p.data).all().item()):
            return False
    return True


@torch.no_grad()
def all_grads_finite(params: Iterable[torch.nn.Parameter]) -> bool:
    for p in params:
        if p.grad is not None and not bool(torch.isfinite(p.grad).all().item()):
            return False
    return True


def _iter_sub_optimizers(optimizer: Any) -> List[Any]:
    subs: List[Any] = []
    if hasattr(optimizer, "euclid_opt") or hasattr(optimizer, "stiefel_opt"):
        if getattr(optimizer, "euclid_opt", None) is not None:
            subs.append(optimizer.euclid_opt)
        if getattr(optimizer, "stiefel_opt", None) is not None:
            subs.append(optimizer.stiefel_opt)
    elif hasattr(optimizer, "param_groups"):
        subs.append(optimizer)
    return subs


def _iter_param_groups(optimizer: Any) -> List[Dict[str, Any]]:
    groups: List[Dict[str, Any]] = []
    for sub in _iter_sub_optimizers(optimizer):
        groups.extend(sub.param_groups)
    return groups


@torch.no_grad()
def sanitize_optimizer_state(optimizer: Any) -> None:
    """Zero out any non-finite tensors in optimizer state so Adam/RiemannianAdamW never replays NaNs."""
    for sub in _iter_sub_optimizers(optimizer):
        state = getattr(sub, "state", None)
        if not isinstance(state, dict):
            continue
        for st in state.values():
            if not isinstance(st, dict):
                continue
            for k, v in list(st.items()):
                if torch.is_tensor(v) and not bool(torch.isfinite(v).all().item()):
                    st[k] = torch.zeros_like(v)


def _resolve_act_token_ids(tok: Any) -> Tuple[Optional[int], Optional[int]]:
    """Resolve `<ACT>` and `</ACT>` token IDs from tokenizer attributes, vocab map, or encode()."""
    act_open = getattr(tok, "act_open_id", None)
    act_close = getattr(tok, "act_close_id", None)
    tok_to_id = getattr(tok, "tok_to_id", None)
    if act_open is None and isinstance(tok_to_id, dict):
        act_open = tok_to_id.get("<ACT>")
    if act_close is None and isinstance(tok_to_id, dict):
        act_close = tok_to_id.get("</ACT>")
    if act_open is None and hasattr(tok, "encode"):
        enc = tok.encode("<ACT>", add_bos=False, add_eos=False)
        if len(enc) == 1:
            act_open = int(enc[0])
    if act_close is None and hasattr(tok, "encode"):
        enc = tok.encode("</ACT>", add_bos=False, add_eos=False)
        if len(enc) == 1:
            act_close = int(enc[0])
    return (
        int(act_open) if act_open is not None else None,
        int(act_close) if act_close is not None else None,
    )


def build_action_span_mask(
    seq_ids: torch.Tensor,
    tok: Any,
) -> torch.Tensor:
    """Return boolean mask `(B, T)` marking tokens inside `<ACT>...</ACT>` (inclusive of tags)."""
    act_open_id, act_close_id = _resolve_act_token_ids(tok)
    if act_open_id is None:
        return torch.zeros_like(seq_ids, dtype=torch.bool)
    is_open = (seq_ids == act_open_id).to(torch.int32)
    if act_close_id is not None:
        is_close = (seq_ids == act_close_id).to(torch.int32)
        depth = is_open.cumsum(dim=-1) - is_close.cumsum(dim=-1)
        return (depth > 0) | (seq_ids == act_open_id) | (seq_ids == act_close_id)
    depth = is_open.cumsum(dim=-1)
    return (depth > 0) | (seq_ids == act_open_id)


def compute_action_weighted_ce(
    logits: torch.Tensor,
    labels: torch.Tensor,
    action_mask: Optional[torch.Tensor] = None,
    action_weight: float = ACTION_PAYLOAD_WEIGHT,
) -> torch.Tensor:
    """Causal cross-entropy with `action_weight` (2.5x) on target tokens inside `<ACT>...</ACT>`."""
    B, T, V = logits.shape
    shift_logits = logits[:, :-1, :].float()
    shift_labels = labels[:, 1:].long()
    valid = shift_labels != -100
    if not bool(valid.any().item()):
        return shift_logits.sum() * 0.0

    safe_labels = shift_labels.clamp(min=0, max=V - 1)
    per_tok_ce = F.cross_entropy(
        shift_logits.reshape(-1, V),
        safe_labels.reshape(-1),
        reduction="none",
    ).view(B, T - 1)

    if action_mask is not None:
        weights = torch.where(
            action_mask[:, 1:].to(device=logits.device, dtype=torch.bool),
            torch.tensor(float(action_weight), device=logits.device, dtype=torch.float32),
            torch.tensor(1.0, device=logits.device, dtype=torch.float32),
        )
    else:
        weights = torch.ones((B, T - 1), device=logits.device, dtype=torch.float32)

    weights = weights * valid.float()
    return (per_tok_ce * weights).sum() / weights.sum().clamp(min=1.0)


def _refresh_slot_runner(slot: Any) -> None:
    runner = getattr(slot, "runner", None)
    if runner is not None and hasattr(runner, "refresh_weights"):
        runner.refresh_weights()


# ---------------------------------------------------------------------------
# 1. Supreme Adaptive BondCoreTTT + Nullspace Riemannian SFT
# ---------------------------------------------------------------------------

def apply_supreme_coach_ttt(
    slot: Any,
    examples: Sequence[Dict[str, Any]],
    steps: int = 3,
    lr: float = 2.5e-3,
    action_weight: float = ACTION_PAYLOAD_WEIGHT,
    sft_max_steps: int = 6,
    early_stop_ce: float = TTT_EARLY_STOP_CE,
) -> float:
    """Action-weighted BondCoreTTT + 6-step Nullspace Riemannian SFT with Cosine LR & Zero-NaN Rollback."""
    if not examples:
        return 0.0

    tok = slot.tok
    device = slot.device
    active_prob = getattr(slot, "active_problem", None)
    default_prompt = active_prob.goal_dsl() if active_prob is not None else "<GOAL>"

    seqs_list: List[List[int]] = []
    prompt_lens: List[int] = []
    for ex in examples[:8]:
        p_str = str(ex.get("prompt") or default_prompt)
        c_str = str(ex.get("completion") or "")
        if not c_str.strip():
            continue
        p_ids = tok.encode(p_str, add_bos=True, add_eos=False)
        c_ids = tok.encode(c_str, add_bos=False, add_eos=True)
        seqs_list.append(p_ids + c_ids)
        prompt_lens.append(len(p_ids))
    if not seqs_list:
        return 0.0

    seqs = _pad_batch(seqs_list, tok.pad_id, max_len=192).to(device)
    labels = seqs.clone()
    labels[labels == tok.pad_id] = -100
    for i, pl in enumerate(prompt_lens):
        labels[i, : min(pl, labels.shape[1])] = -100
    act_mask = build_action_span_mask(seqs, tok)

    bs_cap = 2 if getattr(slot, "tier", "specialist") == "flagship" else min(4, seqs.shape[0])
    seqs_b = seqs[:bs_cap]
    labels_b = labels[:bs_cap]
    act_mask_b = act_mask[:bs_cap]

    last_ce: float = 0.0

    # ------------------------------------------------------------------
    # Phase 1: Fast Adaptive BondCoreTTT (Cosine LR + 2.5x <ACT> weight)
    # ------------------------------------------------------------------
    ttt_adapter = getattr(slot, "ttt", None)
    bond_params: List[torch.nn.Parameter] = []
    if ttt_adapter is not None and hasattr(ttt_adapter, "bond_params"):
        ttt_adapter.unmerge()
        bond_params = list(ttt_adapter.bond_params)
        with torch.no_grad():
            ttt_adapter.saved_snapshot = [p.data.detach().clone() for p in bond_params]
    elif hasattr(slot.model, "mpo_bond_parameters"):
        bond_params = list(slot.model.mpo_bond_parameters())

    ttt_steps = max(1, min(int(steps), 4))
    cur_bond_lr = min(float(lr) * 2.0, 5e-3)

    if bond_params:
        all_model_params = list(slot.model.parameters())
        saved_req = [p.requires_grad for p in all_model_params]
        for p in all_model_params:
            p.requires_grad_(False)
        for p in bond_params:
            p.requires_grad_(True)

        bond_opt = torch.optim.AdamW(bond_params, lr=cur_bond_lr, weight_decay=0.0)
        try:
            slot.model.train()
            for step_idx in range(ttt_steps):
                step_lr = _cosine_lr(cur_bond_lr, step_idx, ttt_steps, min_ratio=0.35)
                for pg in bond_opt.param_groups:
                    pg["lr"] = step_lr

                step_snap = snapshot_params(bond_params, offload_cpu=False)
                bond_opt.zero_grad(set_to_none=True)

                logits = slot.model(seqs_b, return_aux=False)
                ce = compute_action_weighted_ce(logits, labels_b, act_mask_b, action_weight=action_weight)

                if not bool(torch.isfinite(ce).item()):
                    bond_opt.zero_grad(set_to_none=True)
                    cur_bond_lr *= 0.5
                    continue

                ce.backward()
                if not all_grads_finite(bond_params):
                    bond_opt.zero_grad(set_to_none=True)
                    bond_opt.state.clear()
                    cur_bond_lr *= 0.5
                    continue

                grad_norm = torch.nn.utils.clip_grad_norm_(bond_params, 2.0)
                if not bool(torch.isfinite(grad_norm).item()):
                    bond_opt.zero_grad(set_to_none=True)
                    bond_opt.state.clear()
                    cur_bond_lr *= 0.5
                    continue

                bond_opt.step()
                if not all_params_finite(bond_params):
                    restore_params(bond_params, step_snap)
                    bond_opt.zero_grad(set_to_none=True)
                    bond_opt.state.clear()
                    cur_bond_lr *= 0.5
                    continue

                last_ce = float(ce.detach().item())
                if last_ce < early_stop_ce:
                    break
        finally:
            for p, rq in zip(all_model_params, saved_req):
                p.requires_grad_(rq)

    # ------------------------------------------------------------------
    # Phase 2: Up to 6-Step Nullspace-Projected Riemannian SFT
    # ------------------------------------------------------------------
    if last_ce == 0.0 or last_ce >= early_stop_ce:
        z = active_prob.zone if active_prob is not None else 0
        model_params = list(slot.model.parameters())
        param_groups = _iter_param_groups(slot.optimizer)
        orig_lrs = [float(pg["lr"]) for pg in param_groups]
        is_flagship = getattr(slot, "tier", "specialist") == "flagship"
        target_peak = min(float(lr), 1.2e-3) if is_flagship else min(float(lr), 2.5e-3)
        sft_peak_lrs = [max(bl, target_peak) for bl in orig_lrs]
        sft_lr_scale = 1.0
        last_good_snap = snapshot_params(model_params, offload_cpu=True)
        any_sft_step = False

        try:
            slot.model.train()
            n_sft = max(1, int(sft_max_steps))
            for step_idx in range(n_sft):
                cos_factor = _cosine_lr(1.0, step_idx, n_sft, min_ratio=0.35)
                for pg, peak_lr in zip(param_groups, sft_peak_lrs):
                    pg["lr"] = peak_lr * cos_factor * sft_lr_scale

                slot.optimizer.zero_grad(set_to_none=True)
                logits, aux = slot.model(seqs_b, return_aux=True)
                ce = compute_action_weighted_ce(logits, labels_b, act_mask_b, action_weight=action_weight)
                aux_loss = aux["aux_loss"].float() if isinstance(aux, dict) and "aux_loss" in aux else 0.0
                loss = ce + 0.02 * aux_loss

                if not bool(torch.isfinite(loss).item()):
                    slot.optimizer.zero_grad(set_to_none=True)
                    sft_lr_scale *= 0.5
                    continue

                loss.backward()
                pto = getattr(slot, "pto", None)
                if pto is not None and hasattr(pto, "null_bank"):
                    pto.null_bank.project_gradients(slot.model, active_zone=z)

                if not all_grads_finite(model_params):
                    slot.optimizer.zero_grad(set_to_none=True)
                    sanitize_optimizer_state(slot.optimizer)
                    sft_lr_scale *= 0.5
                    continue

                grad_norm = torch.nn.utils.clip_grad_norm_(model_params, 2.0)
                if not bool(torch.isfinite(grad_norm).item()):
                    slot.optimizer.zero_grad(set_to_none=True)
                    sanitize_optimizer_state(slot.optimizer)
                    sft_lr_scale *= 0.5
                    continue

                slot.optimizer.step()
                if not all_params_finite(model_params):
                    restore_params(model_params, last_good_snap)
                    slot.optimizer.zero_grad(set_to_none=True)
                    sanitize_optimizer_state(slot.optimizer)
                    sft_lr_scale *= 0.5
                    continue

                # Step succeeded cleanly with 100% finite weights: advance snapshot
                last_good_snap = snapshot_params(model_params, offload_cpu=True)
                any_sft_step = True
                last_ce = float(ce.detach().item())
                if last_ce < early_stop_ce:
                    break

            if any_sft_step and last_ce >= early_stop_ce:
                with torch.no_grad():
                    post_logits = slot.model(seqs_b, return_aux=False)
                    post_ce = compute_action_weighted_ce(post_logits, labels_b, act_mask_b, action_weight=action_weight)
                    if bool(torch.isfinite(post_ce).item()):
                        last_ce = float(post_ce.item())
        finally:
            for pg, base_lr in zip(param_groups, orig_lrs):
                pg["lr"] = base_lr

    _refresh_slot_runner(slot)
    final_ce = round(last_ce if math.isfinite(last_ce) else 0.0, 4)
    slot.last_ttt_loss = final_ce
    return final_ce


# ---------------------------------------------------------------------------
# 2. Zero-NaN Safe CISPO / GRPO + 4-Zone Nullspace + MultiverseGrad Update
# ---------------------------------------------------------------------------

def safe_rl_update(
    slot: Any,
    prompt_ids: Sequence[int],
    gen_tok_lists: Sequence[Sequence[int]],
    rewards: Sequence[float],
    run_multiverse: bool = False,
) -> Dict[str, Any]:
    """Zero-NaN CISPO/GRPO + 4-Zone Nullspace + MultiverseGrad with pre-step snapshot & rollback."""
    if not gen_tok_lists or not rewards:
        return {}

    n = min(len(gen_tok_lists), len(rewards))
    clean_rewards = [float(r) if math.isfinite(float(r)) else 0.0 for r in rewards[:n]]

    active_prob = getattr(slot, "active_problem", None)
    z = active_prob.zone if active_prob is not None else 0

    indexed = sorted(enumerate(clean_rewards), key=lambda kv: kv[1], reverse=True)
    chosen_idx = list(dict.fromkeys([i for i, _ in indexed[:4]] + [i for i, _ in indexed[-4:]]))[:8]
    seqs_list = [list(prompt_ids) + list(gen_tok_lists[i]) for i in chosen_idx]
    r_vec = torch.tensor([clean_rewards[i] for i in chosen_idx], dtype=torch.float32, device=slot.device)

    # unbiased=False guarantees std >= 0.0 even when len(chosen_idx) == 1 (never NaN!)
    r_std = r_vec.std(unbiased=False).clamp(min=0.05)
    adv = ((r_vec - r_vec.mean()) / r_std).clamp(-3.0, 3.0)
    adv = torch.nan_to_num(adv, nan=0.0, posinf=3.0, neginf=-3.0)

    seqs = _pad_batch(seqs_list, slot.tok.pad_id, max_len=128).to(slot.device)
    pl_t = torch.full((seqs.shape[0],), len(prompt_ids), dtype=torch.long, device=slot.device)
    action_mask = vectorized_obs_target_mask(
        seqs,
        obs_open_id=slot.tok.obs_open_id,
        obs_close_id=slot.tok.obs_close_id,
        pad_id=slot.tok.pad_id,
        prompt_lens=pl_t,
    )

    slot.zone_bank.add(z, seqs)
    nb_stats: Dict[str, Any] = {"num_projected_layers": 0, "mean_selectivity": 1.0}
    if len(slot.zone_bank.as_dict()) >= 2:
        try:
            nb_stats = slot.pto.null_bank.fit_from_batches(slot.model, slot.zone_bank.as_dict())
        except Exception:
            nb_stats = {"num_projected_layers": 0, "mean_selectivity": 1.0}

    bs_cap = 2 if getattr(slot, "tier", "specialist") == "flagship" else 8
    seqs_b = seqs[:bs_cap]
    mask_b = action_mask[:bs_cap]
    adv_b = adv[:bs_cap]

    model_params = list(slot.model.parameters())
    pre_snap = snapshot_params(model_params, offload_cpu=True)

    rolled_back = False
    pto_stats: Dict[str, float] = {
        "pto_cispo_loss": 0.0,
        "pto_entropy": 0.0,
        "pto_grad_retention": 1.0,
    }

    try:
        slot.model.train()
        slot.optimizer.zero_grad(set_to_none=True)
        logits, aux = slot.model(seqs_b, return_aux=True)

        if not bool(torch.isfinite(logits).all().item()):
            rolled_back = True
        else:
            scaled = logits[:, :-1, :].float()
            logp_all = F.log_softmax(scaled, dim=-1)
            tgt = seqs_b[:, 1:].long().clamp(0, scaled.shape[-1] - 1)
            cur_lp = logp_all.gather(-1, tgt.unsqueeze(-1)).squeeze(-1)
            old_lp = cur_lp.detach()

            mask = mask_b[:, 1:].float()
            mask_denom = mask.sum().clamp(min=1.0)
            ratio = torch.exp((cur_lp - old_lp).clamp(-4.0, 4.0))
            clipped_ratio = ratio.clamp(1.0 - slot.pto.clip_low, 1.0 + slot.pto.clip_high).detach()
            adv_col = adv_b.to(cur_lp.device, dtype=torch.float32).clamp(-3.0, 3.0).unsqueeze(1)
            cispo_loss = -(clipped_ratio * adv_col * cur_lp.clamp(min=-12.0) * mask).sum() / mask_denom

            probs = logp_all.exp()
            ent = -(probs * logp_all).sum(dim=-1)
            mean_ent = (ent * mask).sum() / mask_denom
            ent_err = float(mean_ent.detach().item()) - slot.pto.target_entropy
            if math.isfinite(ent_err):
                slot.pto.alpha_dual = max(0.005, min(0.25, slot.pto.alpha_dual + 0.01 * abs(ent_err)))
            ent_reg = slot.pto.alpha_dual * (mean_ent - slot.pto.target_entropy).pow(2)

            aux_loss = aux["aux_loss"].float() if isinstance(aux, dict) and "aux_loss" in aux else 0.0
            loss = 0.02 * cispo_loss + ent_reg + 0.02 * aux_loss

            if not bool(torch.isfinite(loss).item()):
                slot.optimizer.zero_grad(set_to_none=True)
                rolled_back = True
            else:
                loss.backward()
                grad_ret = slot.pto.null_bank.project_gradients(slot.model, active_zone=z)
                if not all_grads_finite(model_params):
                    slot.optimizer.zero_grad(set_to_none=True)
                    sanitize_optimizer_state(slot.optimizer)
                    rolled_back = True
                else:
                    grad_norm = torch.nn.utils.clip_grad_norm_(model_params, 0.5)
                    if not bool(torch.isfinite(grad_norm).item()):
                        slot.optimizer.zero_grad(set_to_none=True)
                        sanitize_optimizer_state(slot.optimizer)
                        rolled_back = True
                    else:
                        slot.optimizer.step()
                        if not all_params_finite(model_params):
                            restore_params(model_params, pre_snap)
                            slot.optimizer.zero_grad(set_to_none=True)
                            sanitize_optimizer_state(slot.optimizer)
                            rolled_back = True
                        else:
                            c_val = float(cispo_loss.detach().item())
                            e_val = float(mean_ent.detach().item())
                            pto_stats = {
                                "pto_cispo_loss": round(c_val if math.isfinite(c_val) else 0.0, 4),
                                "pto_entropy": round(e_val if math.isfinite(e_val) else 0.0, 4),
                                "pto_grad_retention": float(grad_ret) if math.isfinite(float(grad_ret)) else 1.0,
                            }
    except Exception:
        restore_params(model_params, pre_snap)
        slot.optimizer.zero_grad(set_to_none=True)
        sanitize_optimizer_state(slot.optimizer)
        rolled_back = True

    mv_stats: Dict[str, Any] = {}
    mv_rolled_back = False
    if run_multiverse and not rolled_back and seqs.shape[0] >= 4 and float(r_vec.max().item()) >= 0.20:
        mv_snap = snapshot_params(model_params, offload_cpu=True)
        try:
            labels = seqs.clone()
            labels[~action_mask] = -100
            mv_out = slot.mv.run_burst(
                slot.model,
                seqs[:2],
                labels[:2],
                steps=2,
                lr=8e-4,
                val_ids=seqs[2:4],
                val_targets=labels[2:4],
            )
            bad_mv = (not all_params_finite(model_params)) or (
                not math.isfinite(float(mv_out.get("mv_best_loss", 0.0)))
            ) or (
                not math.isfinite(float(mv_out.get("mv_delta_norm", 0.0)))
            )
            if bad_mv:
                restore_params(model_params, mv_snap)
                mv_rolled_back = True
            else:
                mv_stats = mv_out
        except Exception:
            restore_params(model_params, mv_snap)
            mv_rolled_back = True

    _refresh_slot_runner(slot)
    stats: Dict[str, Any] = {
        **pto_stats,
        "rolled_back": rolled_back,
        "mv_rolled_back": mv_rolled_back,
        "null_sel": nb_stats.get("mean_selectivity", 1.0),
        "null_layers": nb_stats.get("num_projected_layers", 0),
        "grpo_mean_r": round(float(r_vec.mean().item()), 4),
        "grpo_max_r": round(float(r_vec.max().item()), 4),
        **mv_stats,
    }
    slot.last_rl_stats = stats
    return stats


# ---------------------------------------------------------------------------
# 3. Batch-All-Slots & Legacy Single-Problem Coach Inbox Ingestion
# ---------------------------------------------------------------------------

def _atomic_write_json(path: Path, data: Any) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def ingest_batch_coach_inbox(
    coach_inbox: Path | str,
    coach_archive: Path | str,
    slots: Sequence[Any],
    solved_ids: Set[str],
    cycle: int,
) -> int:
    """Ingest both legacy single-problem JSONs and batch-all-slots JSONs (`{"batch": [...]}`).

    Updates all matching active unsolved slots in a single cycle and immediately
    skips/archives any `problem_id in solved_ids`.
    Returns the total number of slot TTT lessons applied.
    """
    inbox = Path(coach_inbox)
    archive = Path(coach_archive)
    if not inbox.exists():
        return 0
    archive.mkdir(parents=True, exist_ok=True)

    active_by_pid = {
        s.active_problem.problem_id: s
        for s in slots
        if getattr(s, "active_problem", None) is not None
    }
    applied_total = 0

    for jf in sorted(inbox.glob("*.json")):
        try:
            payload = json.loads(jf.read_text(encoding="utf-8-sig"))

            # Batch-all-slots format: {"batch": [...]} or top-level [...]
            if isinstance(payload, list) or (isinstance(payload, dict) and isinstance(payload.get("batch"), list)):
                items = payload if isinstance(payload, list) else payload["batch"]
                default_steps = int(payload.get("ttt_steps", 3)) if isinstance(payload, dict) else 3
                default_lr = float(payload.get("ttt_lr", 2.5e-3)) if isinstance(payload, dict) else 2.5e-3

                remaining: List[Dict[str, Any]] = []
                applied_items: List[Dict[str, Any]] = []
                file_applied = 0
                file_skipped = 0

                for item in items:
                    if not isinstance(item, dict):
                        continue
                    pid = str(item.get("problem_id", "")).strip()
                    if not pid or pid in solved_ids:
                        file_skipped += 1
                        continue
                    target_slot = active_by_pid.get(pid)
                    if target_slot is not None:
                        if item.get("hint"):
                            target_slot.coach_hint = str(item["hint"])[:120]
                        exs = item.get("examples", [])
                        tl = apply_supreme_coach_ttt(
                            target_slot,
                            exs,
                            steps=int(item.get("ttt_steps", default_steps)),
                            lr=float(item.get("ttt_lr", default_lr)),
                        )
                        file_applied += 1
                        applied_total += 1
                        applied_items.append({"problem_id": pid, "slot": target_slot.name, "ttt_loss": tl})
                        print(f"[COACH BATCH TTT] C{cycle}: {pid} -> {target_slot.name} | ttt_loss={tl:.4f}")
                    else:
                        remaining.append(item)

                if not remaining:
                    dst_name = jf.name if file_applied > 0 else f"skip_{jf.name}"
                    shutil.move(str(jf), str(archive / dst_name))
                elif file_applied > 0 or file_skipped > 0:
                    # Keep unactivated lessons queued in inbox; archive applied summary
                    _atomic_write_json(
                        archive / f"part_c{cycle:03d}_{jf.name}",
                        {"cycle": cycle, "applied": applied_items, "skipped_solved": file_skipped},
                    )
                    new_payload = {"batch": remaining, "ttt_steps": default_steps, "ttt_lr": default_lr}
                    _atomic_write_json(jf, new_payload)

            # Legacy single-problem format: {"problem_id": ..., "examples": [...]}
            elif isinstance(payload, dict):
                pid = str(payload.get("problem_id", "")).strip()
                if not pid or pid in solved_ids:
                    shutil.move(str(jf), str(archive / f"skip_{jf.name}"))
                    continue
                target_slot = active_by_pid.get(pid)
                if target_slot is not None:
                    if payload.get("hint"):
                        target_slot.coach_hint = str(payload["hint"])[:120]
                    exs = payload.get("examples", [])
                    tl = apply_supreme_coach_ttt(
                        target_slot,
                        exs,
                        steps=int(payload.get("ttt_steps", 3)),
                        lr=float(payload.get("ttt_lr", 2.5e-3)),
                    )
                    applied_total += 1
                    print(f"[COACH TTT] C{cycle}: {pid} -> {target_slot.name} | ttt_loss={tl:.4f}")
                    shutil.move(str(jf), str(archive / jf.name))
            else:
                shutil.move(str(jf), str(archive / f"err_{jf.name}"))
        except Exception as exc:
            print(f"[COACH WARN] {jf.name}: {exc}")
            try:
                shutil.move(str(jf), str(archive / f"err_{jf.name}"))
            except Exception:
                pass

    return applied_total


# ---------------------------------------------------------------------------
# 4. Fast 2-Cycle 6-Format Native RSI with Zero-NaN Rollback Protection
# ---------------------------------------------------------------------------

def run_supreme_6format_rsi(
    slots: Sequence[Any],
    verified_rsi_buffer: Sequence[Dict[str, Any]],
    tok: Any,
    rsi_dir: Path | str,
    cycle: int,
    max_specialists: int = 14,
    every_n_cycles: int = 2,
    min_traces: int = 2,
    batch_size: int = 4,
    grad_clip: float = 0.5,
) -> Tuple[int, int]:
    """Run fast 2-cycle 6-Format Native RSI across specialist slots with finite-check rollback.

    Returns `(num_shards_compiled, num_slots_updated)`.
    """
    if every_n_cycles > 1 and (int(cycle) % int(every_n_cycles) != 0):
        return (0, 0)
    if len(verified_rsi_buffer) < int(min_traces):
        return (0, 0)

    rsi_path = Path(rsi_dir)
    rsi_path.mkdir(parents=True, exist_ok=True)
    shards = compile_verified_traces_to_6format(
        list(verified_rsi_buffer)[-24:],
        tok,
        rsi_path,
        shard_tag=f"cycle_{int(cycle):03d}",
        max_len=128,
    )
    if not shards:
        return (0, 0)

    specialists = [s for s in slots if getattr(s, "tier", "specialist") == "specialist"][: int(max_specialists)]
    if not specialists:
        specialists = list(slots)[: int(max_specialists)]

    updated_slots = 0
    for s in specialists:
        model_params = list(s.model.parameters())
        head_params = list(s.native_heads.parameters())
        m_snap = snapshot_params(model_params, offload_cpu=True)
        h_snap = snapshot_params(head_params, offload_cpu=True)
        try:
            rsi_st = run_v6_six_format_native_step(
                s.model,
                s.native_heads,
                [rsi_path],
                s.optimizer,
                steps_per_fmt=1,
                batch_size=int(batch_size),
                grad_clip=float(grad_clip),
            )
            stats_finite = all(math.isfinite(float(v)) for v in rsi_st.values())
            if (not stats_finite) or (not all_params_finite(model_params)) or (not all_params_finite(head_params)):
                restore_params(model_params, m_snap)
                restore_params(head_params, h_snap)
                s.optimizer.zero_grad(set_to_none=True)
                sanitize_optimizer_state(s.optimizer)
                print(f"[RSI ROLLBACK] {s.name}: non-finite weights/loss detected -> restored snapshot")
                continue

            s.last_rsi_stats = rsi_st
            _refresh_slot_runner(s)
            updated_slots += 1
        except Exception as exc:
            restore_params(model_params, m_snap)
            restore_params(head_params, h_snap)
            s.optimizer.zero_grad(set_to_none=True)
            sanitize_optimizer_state(s.optimizer)
            print(f"[RSI ROLLBACK] {s.name}: {exc}")

    return (len(shards), updated_slots)
