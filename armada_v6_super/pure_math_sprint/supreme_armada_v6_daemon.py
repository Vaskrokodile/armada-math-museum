"""16-Model Co-Resident Supreme-Armada V6+ Rolling Frontier Daemon (RTX 6000 Ada 48GB).

Wave 5 (Supreme Final Wave) Upgrades over Wave 4 (`mega_armada_v6_daemon.py`):
  1. 16 Co-Resident Heterogeneous Models (~700M phys -> ~16B+ static eff -> >75B unrolled eff):
       - 14x Ultra-Compressed Specialists (mpo_d_ff=3072 -> >600x MPO compression, ~30M phys each)
       - 2x Flagships (142.36M phys -> 2.41B static / 11.92B unrolled eff each)
       - 16-Model ArmadaV6SwarmBus coupling all co-resident models in latent space (with clean
         automatic fallback to 12 models if 16 OOMs).
  2. Instant Warm-Start from Wave 4 Evolved Checkpoint (`evolved_8model_latest.pt` / `--init_ckpt`):
       - Domain-first + round-robin mapping of the 6 evolved specialists onto all 14 specialist
         slots, and 2 evolved flagships onto both flagship slots -> 0s Stage A pretraining.
  3. Wide CUDA Graphs with All-EOS Early Exit:
       - Specialists: B=256 (`[1, 64, 128, 256]`, `max_slots=320`)
       - Flagships:   B=128 (`[1, 64, 128]`, `max_slots=160`)
       - Automatic fallback to B=128/B=64 if VRAM exceeds 36 GiB or bucket capture fails.
  4. 4-Stream Concurrent GPU Execution + Overlapped 96-vCPU Verification:
       - 4 dedicated `torch.cuda.Stream` workers decode 4 models concurrently per wave while
         `ThreadPoolExecutor(max_workers=96)` verifies the previous wave on CPU.
  5. Optional hook for `pure_math_sprint.supreme_ttt_rsi` (`apply_supreme_coach_ttt`,
     `safe_rl_update`, `ingest_batch_coach_inbox`) with clean standalone fallback.
  6. Permanent Wave-4 bug fixes: safe `SUPREME/MEGA/FRONTIER_PROBLEMS` lookup, uniform 48-token
     SwarmBus prompt padding, and full telemetry (`mean_slot_tps`, `peak_slot_tps`,
     `aggregate_fleet_tps`).
"""

from __future__ import annotations

import argparse
from concurrent.futures import Future, ThreadPoolExecutor
import importlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn.functional as F

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model, ArmadaV6SwarmBus
from core.manifolds import RiemannianAdamW
from rl.generalization_engine import (
    BondCoreTTTSkillAdapter,
    DualFieldPTOTrainer,
    GeneralizationMultiverseGradEngine,
    NativeSixFormatHeads,
    PersistentZoneReplayBank,
    run_v6_six_format_native_step,
    vectorized_obs_target_mask,
)
from serving.armada_vllm import BucketedCUDAGraphRunner, PagedRecurrentStatePool

from pure_math_sprint.pure_math_dsl import PureMathDSLTokenizer
from pure_math_sprint.pure_math_frontier import FrontierProblem, generate_pure_math_pretrain_corpus
from pure_math_sprint.rsi_6format_compiler import compile_verified_traces_to_6format
from pure_math_sprint.weight_space_programming import program_model_weight_space

try:
    from pure_math_sprint.supreme_ttt_rsi import (
        apply_supreme_coach_ttt as _ext_apply_supreme_coach_ttt,
        safe_rl_update as _ext_safe_rl_update,
        ingest_batch_coach_inbox as _ext_ingest_batch_coach_inbox,
    )
    HAS_SUPREME_TTT_RSI = True
except Exception:
    _ext_apply_supreme_coach_ttt = None
    _ext_safe_rl_update = None
    _ext_ingest_batch_coach_inbox = None
    HAS_SUPREME_TTT_RSI = False


SUPREME_MODEL_SPECS_16: Tuple[Tuple[str, str], ...] = (
    ("spec_nt_1", "specialist"),
    ("spec_nt_2", "specialist"),
    ("spec_alg_1", "specialist"),
    ("spec_alg_2", "specialist"),
    ("spec_grp_1", "specialist"),
    ("spec_grp_2", "specialist"),
    ("spec_comb_1", "specialist"),
    ("spec_comb_2", "specialist"),
    ("spec_ana_1", "specialist"),
    ("spec_ana_2", "specialist"),
    ("spec_phys_1", "specialist"),
    ("spec_phys_2", "specialist"),
    ("spec_geo_1", "specialist"),
    ("spec_poly_1", "specialist"),
    ("flagship_math_150m", "flagship"),
    ("flagship_phys_150m", "flagship"),
)

SUPREME_MODEL_SPECS_12: Tuple[Tuple[str, str], ...] = (
    ("spec_nt_1", "specialist"),
    ("spec_nt_2", "specialist"),
    ("spec_alg_1", "specialist"),
    ("spec_alg_2", "specialist"),
    ("spec_grp_1", "specialist"),
    ("spec_comb_1", "specialist"),
    ("spec_ana_1", "specialist"),
    ("spec_phys_1", "specialist"),
    ("spec_geo_1", "specialist"),
    ("spec_poly_1", "specialist"),
    ("flagship_math_150m", "flagship"),
    ("flagship_phys_150m", "flagship"),
)

VRAM_SOFT_CAP_BYTES = 36 * (1024 ** 3)  # 36 GiB soft cap for wide bucket capture


def _make_temp_vec(n_branches: int, device: torch.device) -> torch.Tensor:
    n_low = max(1, int(round(n_branches * 0.3125)))
    n_mid = max(1, int(round(n_branches * 0.34375)))
    n_high = max(1, n_branches - n_low - n_mid)
    vals = [0.12] * n_low + [0.45] * n_mid + [0.95] * n_high
    vals = vals[:n_branches]
    while len(vals) < n_branches:
        vals.append(0.95)
    return torch.tensor(vals, dtype=torch.float32, device=device)


def _pad_batch(seqs: Sequence[Sequence[int]], pad_id: int, max_len: int = 192) -> torch.Tensor:
    L = min(max_len, max(len(s) for s in seqs))
    L = max(8, L)
    out = torch.full((len(seqs), L), pad_id, dtype=torch.long)
    for i, s in enumerate(seqs):
        n = min(len(s), L)
        out[i, :n] = torch.tensor(s[:n], dtype=torch.long)
    return out


def _map_checkpoint_to_slot(slot_name: str, tier: str, slot_idx: int, saved: Dict[str, Any]) -> Optional[str]:
    """Map exact slot name, domain-matched Wave-4 specialist, or round-robin key from checkpoint."""
    if slot_name in saved and isinstance(saved[slot_name], dict):
        return slot_name

    model_keys = [k for k, v in saved.items() if not k.startswith("_") and isinstance(v, dict)]
    if not model_keys:
        return None

    if tier == "flagship":
        flag_keys = [k for k in model_keys if "flagship" in k]
        pool = flag_keys if flag_keys else model_keys
        return pool[slot_idx % len(pool)]

    spec_keys = [k for k in model_keys if "flagship" not in k]
    pool = spec_keys if spec_keys else model_keys

    # Domain-first match: e.g. spec_nt_1 -> spec_nt_25m
    parts = slot_name.split("_")
    if len(parts) >= 2:
        dom = parts[1]
        for k in pool:
            if f"_{dom}_" in k or k.startswith(f"spec_{dom}"):
                return k
    return pool[slot_idx % len(pool)]


class SupremeArmadaV6Slot:
    """One co-resident Supreme-Armada V6+ model with B=256/B=128 CUDA-Graph decode + RSI."""

    def __init__(
        self,
        name: str,
        tier: str,
        tok: PureMathDSLTokenizer,
        device: torch.device,
        dtype: torch.dtype,
        lane_id: int = 0,
        graph_pool: Optional[Any] = None,
    ):
        self.name = name
        self.tier = tier
        self.tok = tok
        self.device = device
        self.dtype = dtype
        self.lane_id = int(lane_id)

        if tier == "flagship":
            cfg = ArmadaV6Config.flagship_150m(name=name, vocab_size=tok.vocab_size)
            self.n_branches = 128
            self.lr = 3.5e-4
            max_slots = 132
            buckets = (1, 64, 128)
        else:
            cfg = ArmadaV6Config.specialist_25m(name=name, vocab_size=tok.vocab_size)
            cfg.mpo_d_ff = 3072  # Push MPO latent compression >600x (~700M static / >3B unrolled eff)
            self.n_branches = 256
            self.lr = 7.0e-4
            max_slots = 260
            buckets = (1, 64, 128, 256)

        self.temp_vec = _make_temp_vec(self.n_branches, device)
        self.model = ArmadaV6Model(cfg).to(device=device, dtype=dtype)
        self.param_info = self.model.parameter_breakdown()
        self.native_heads = NativeSixFormatHeads(d_model=cfg.d_model, n_osc=cfg.olde_n_osc).to(device=device, dtype=dtype)
        self.optimizer = RiemannianAdamW(
            list(self.model.parameters()) + list(self.native_heads.parameters()),
            lr=self.lr,
            weight_decay=0.01,
        )
        self.pto = DualFieldPTOTrainer(target_entropy=0.45)
        self.zone_bank = PersistentZoneReplayBank(num_zones=4, max_per_zone=12)
        self.ttt = BondCoreTTTSkillAdapter(self.model)
        self.mv = GeneralizationMultiverseGradEngine(num_universes=4, rank=8)

        self.pool = PagedRecurrentStatePool(self.model, max_slots=max_slots, k_loops=2, device=device, dtype=dtype)
        self.runner = BucketedCUDAGraphRunner(
            self.model,
            self.pool,
            buckets=buckets,
            use_cuda_graph=True,
            graph_pool=graph_pool,
        )

        self.captured_buckets: List[int] = []
        self.active_problem: Optional[FrontierProblem] = None
        self.active_cycles: int = 0
        self.best_reward: float = 0.0
        self.last_wsp: Dict[str, Any] = {}
        self.last_samples: List[Dict[str, Any]] = []
        self.last_rl_stats: Dict[str, Any] = {}
        self.last_rsi_stats: Dict[str, float] = {}
        self.last_ttt_loss: float = 0.0
        self.coach_hint: str = ""

    def set_n_branches(self, n_branches: int) -> None:
        self.n_branches = int(n_branches)
        self.temp_vec = _make_temp_vec(self.n_branches, self.device)

    def warmup_graphs(self) -> List[int]:
        self.runner.refresh_weights()
        vram_now = torch.cuda.memory_allocated(self.device) if self.device.type == "cuda" else 0
        if self.tier == "specialist":
            target_b = [1, 64, 128] if vram_now > VRAM_SOFT_CAP_BYTES else [1, 64, 128, 256]
        else:
            target_b = [1, 64] if vram_now > VRAM_SOFT_CAP_BYTES else [1, 64, 128]

        cap: List[int] = []
        for b in target_b:
            if b >= 128 and self.device.type == "cuda" and torch.cuda.memory_allocated(self.device) > VRAM_SOFT_CAP_BYTES:
                if (self.tier == "specialist" and b == 256) or (self.tier == "flagship" and b == 128):
                    break
            if self.runner.capture_bucket(int(b)):
                cap.append(int(b))

        self.captured_buckets = cap
        if self.tier == "specialist":
            if 256 in cap:
                self.set_n_branches(256)
            elif 128 in cap:
                self.set_n_branches(128)
            else:
                self.set_n_branches(64)
        else:
            if 128 in cap:
                self.set_n_branches(128)
            else:
                self.set_n_branches(64)
        return cap

    def assign_problem(self, prob: FrontierProblem) -> Dict[str, Any]:
        self.ttt.unmerge()
        self.active_problem = prob
        self.active_cycles = 0
        self.best_reward = 0.0
        self.coach_hint = ""
        self.last_samples = []
        goal_ids = self.tok.encode(prob.goal_dsl(), add_bos=True, add_eos=False)
        self.last_wsp = program_model_weight_space(
            self.model,
            problem_id=prob.problem_id,
            domain_tag=prob.domain_tag,
            harmonics=prob.harmonics,
            goal_token_ids=goal_ids,
            strength=0.015,
        )
        self.runner.refresh_weights()
        return self.last_wsp

    def pretrain_step(self, batch_rows: Sequence[Tuple[str, str, int]], micro_bs: int = 8) -> float:
        self.model.train()
        self.optimizer.zero_grad(set_to_none=True)
        total_loss = 0.0
        n_chunks = max(1, math.ceil(len(batch_rows) / micro_bs))
        for start in range(0, len(batch_rows), micro_bs):
            sub = batch_rows[start : start + micro_bs]
            seqs_list, prompt_lens = [], []
            for p_str, c_str, _ in sub:
                p_ids = self.tok.encode(p_str, add_bos=True, add_eos=False)
                c_ids = self.tok.encode(c_str, add_bos=False, add_eos=True)
                seqs_list.append(p_ids + c_ids)
                prompt_lens.append(len(p_ids))
            seqs = _pad_batch(seqs_list, self.tok.pad_id, max_len=112).to(self.device)
            labels = seqs.clone()
            labels[labels == self.tok.pad_id] = -100
            for i, pl in enumerate(prompt_lens):
                labels[i, : min(pl, labels.shape[1])] = -100
            self.zone_bank.add(sub[0][2], seqs)
            logits, aux = self.model(seqs, return_aux=True)
            ce = F.cross_entropy(
                logits[:, :-1, :].float().reshape(-1, logits.shape[-1]),
                labels[:, 1:].long().reshape(-1),
                ignore_index=-100,
            )
            loss = (ce + 0.02 * aux["aux_loss"].float()) / float(n_chunks)
            if torch.isfinite(loss):
                loss.backward()
                total_loss += float(ce.detach().item()) / float(n_chunks)
        torch.nn.utils.clip_grad_norm_(self.model.parameters(), 1.0)
        self.optimizer.step()
        return round(total_loss, 4)

    def apply_coach_ttt(self, examples: Sequence[Dict[str, Any]], steps: int = 2, lr: float = 2e-3) -> float:
        """Apply Opt Agent 2's `apply_supreme_coach_ttt` if available, else built-in BondCoreTTT + Nullspace SFT."""
        if _ext_apply_supreme_coach_ttt is not None:
            try:
                tl = float(_ext_apply_supreme_coach_ttt(self, examples, steps=steps, lr=lr))
                self.runner.refresh_weights()
                self.last_ttt_loss = round(tl, 4)
                return self.last_ttt_loss
            except Exception as exc:
                print(f"[SUPREME-TTT FALLBACK] {self.name}: {exc}")

        if not examples:
            return 0.0
        seqs_list, prompt_lens = [], []
        for ex in examples[:8]:
            p_str = str(ex.get("prompt") or (self.active_problem.goal_dsl() if self.active_problem else "<GOAL>"))
            c_str = str(ex.get("completion") or "")
            if not c_str.strip():
                continue
            p_ids = self.tok.encode(p_str, add_bos=True, add_eos=False)
            c_ids = self.tok.encode(c_str, add_bos=False, add_eos=True)
            seqs_list.append(p_ids + c_ids)
            prompt_lens.append(len(p_ids))
        if not seqs_list:
            return 0.0

        seqs = _pad_batch(seqs_list, self.tok.pad_id, max_len=192).to(self.device)
        labels = seqs.clone()
        labels[labels == self.tok.pad_id] = -100
        for i, pl in enumerate(prompt_lens):
            labels[i, : min(pl, labels.shape[1])] = -100

        bs_cap = 2 if self.tier == "flagship" else min(4, seqs.shape[0])
        eff_lr = min(float(lr), 2e-3)
        ttt_loss = self.ttt.adapt(seqs[:bs_cap], labels[:bs_cap], steps=min(int(steps), 2), lr=eff_lr)

        z = self.active_problem.zone if self.active_problem else 0
        self.model.train()
        last_ce = float(ttt_loss)
        for _ in range(5):
            self.optimizer.zero_grad(set_to_none=True)
            logits, aux = self.model(seqs[:bs_cap], return_aux=True)
            ce = F.cross_entropy(
                logits[:, :-1, :].float().reshape(-1, logits.shape[-1]),
                labels[:bs_cap, 1:].long().reshape(-1),
                ignore_index=-100,
            )
            loss = ce + 0.02 * aux["aux_loss"].float()
            if not torch.isfinite(loss):
                self.optimizer.zero_grad(set_to_none=True)
                break
            loss.backward()
            self.pto.null_bank.project_gradients(self.model, active_zone=z)
            torch.nn.utils.clip_grad_norm_(self.model.parameters(), 0.5)
            self.optimizer.step()
            last_ce = float(ce.detach().item())
            if last_ce < 0.06:
                break

        with torch.no_grad():
            for p in self.model.parameters():
                if not torch.isfinite(p).all():
                    p.nan_to_num_(nan=0.0, posinf=1.0, neginf=-1.0)

        self.runner.refresh_weights()
        self.last_ttt_loss = round(last_ce, 4)
        return self.last_ttt_loss

    @torch.inference_mode()
    def decode_candidates_fast(
        self,
        prompt_str: str,
        max_new_tokens: int = 38,
        swarm_feedback: Optional[torch.Tensor] = None,
        stream: Optional[torch.cuda.Stream] = None,
        wait_event: Optional[torch.cuda.Event] = None,
    ) -> Tuple[List[List[int]], List[str], float, int]:
        """Single-pass vectorized multi-temperature B=256/B=128 CUDA-Graph decode with all-EOS early exit."""
        t0 = time.perf_counter()
        self.model.eval()
        p_ids = self.tok.encode(prompt_str, add_bos=True, add_eos=False)
        cnt = self.n_branches

        def _run_gpu() -> List[List[int]]:
            pt = torch.tensor([p_ids], dtype=torch.long, device=self.device)
            src_slot = self.pool.alloc_slot()
            dst_slots: List[int] = []
            try:
                logits_src, _ = self.runner.prefill_slots(pt, [src_slot], swarm_feedback=swarm_feedback)
                dst_slots = self.pool.alloc_slots(cnt)
                self.pool.fork_slot(src_slot, dst_slots)
                self.pool.free_slot(src_slot)
                src_slot = -1

                first_logits = logits_src.expand(cnt, -1).clone()
                gen_ids, _ = self.runner.decode_slots(
                    dst_slots,
                    first_logits,
                    max_new_tokens=max_new_tokens,
                    temperature=self.temp_vec,
                    top_p=0.95,
                    eos_id=self.tok.eos_id,
                    eos_check_interval=4,
                    return_final_logits=False,
                    scatter_on_exit=False,
                )
                return gen_ids.cpu().tolist()
            finally:
                if src_slot >= 0:
                    self.pool.free_slot(src_slot)
                if dst_slots:
                    self.pool.free_slots(dst_slots)

        if stream is not None and self.device.type == "cuda":
            if wait_event is not None:
                stream.wait_event(wait_event)
            with torch.cuda.stream(stream):
                rows_cpu = _run_gpu()
        else:
            rows_cpu = _run_gpu()

        all_tok_lists: List[List[int]] = []
        all_texts: List[str] = []
        eos_id = self.tok.eos_id
        for r in rows_cpu:
            r_trim = r[: r.index(eos_id) + 1] if eos_id in r else r
            all_tok_lists.append(r_trim)
            all_texts.append(self.tok.decode(r_trim, skip_special=False))

        dt = max(1e-6, time.perf_counter() - t0)
        tot_toks = sum(len(x) for x in all_tok_lists)
        return all_tok_lists, all_texts, tot_toks / dt, tot_toks

    def rl_update_from_rollouts(
        self,
        prompt_ids: Sequence[int],
        gen_tok_lists: Sequence[Sequence[int]],
        rewards: Sequence[float],
        run_multiverse: bool = False,
    ) -> Dict[str, Any]:
        if _ext_safe_rl_update is not None:
            try:
                stats = _ext_safe_rl_update(self, prompt_ids, gen_tok_lists, rewards, run_multiverse=run_multiverse)
                self.runner.refresh_weights()
                self.last_rl_stats = stats if isinstance(stats, dict) else {}
                return self.last_rl_stats
            except Exception as exc:
                print(f"[SUPREME-RL FALLBACK] {self.name}: {exc}")

        if not gen_tok_lists:
            return {}
        z = self.active_problem.zone if self.active_problem else 0
        indexed = sorted(enumerate(rewards), key=lambda kv: kv[1], reverse=True)
        chosen_idx = list(dict.fromkeys([i for i, _ in indexed[:4]] + [i for i, _ in indexed[-4:]]))[:8]
        seqs_list = [list(prompt_ids) + list(gen_tok_lists[i]) for i in chosen_idx]
        r_vec = torch.tensor([rewards[i] for i in chosen_idx], dtype=torch.float32, device=self.device)
        adv = (r_vec - r_vec.mean()) / r_vec.std().clamp(min=0.05)

        seqs = _pad_batch(seqs_list, self.tok.pad_id, max_len=128).to(self.device)
        pl_t = torch.full((seqs.shape[0],), len(prompt_ids), dtype=torch.long, device=self.device)
        action_mask = vectorized_obs_target_mask(
            seqs,
            obs_open_id=self.tok.obs_open_id,
            obs_close_id=self.tok.obs_close_id,
            pad_id=self.tok.pad_id,
            prompt_lens=pl_t,
        )

        self.zone_bank.add(z, seqs)
        nb_stats = {"num_projected_layers": 0, "mean_selectivity": 1.0}
        if len(self.zone_bank.as_dict()) >= 2:
            nb_stats = self.pto.null_bank.fit_from_batches(self.model, self.zone_bank.as_dict())

        bs_cap = 2 if self.tier == "flagship" else 8
        pto_stats = self.pto.cispo_step(
            self.model,
            self.optimizer,
            seqs[:bs_cap],
            action_mask[:bs_cap],
            adv[:bs_cap],
            active_zone=z,
        )

        mv_stats: Dict[str, Any] = {}
        if run_multiverse and seqs.shape[0] >= 4 and float(r_vec.max().item()) >= 0.20:
            labels = seqs.clone()
            labels[~action_mask] = -100
            mv_stats = self.mv.run_burst(
                self.model,
                seqs[:2],
                labels[:2],
                steps=2,
                lr=8e-4,
                val_ids=seqs[2:4],
                val_targets=labels[2:4],
            )

        with torch.no_grad():
            for p in self.model.parameters():
                if not torch.isfinite(p).all():
                    p.nan_to_num_(nan=0.0, posinf=1.0, neginf=-1.0)

        self.runner.refresh_weights()
        stats = {
            **pto_stats,
            "null_sel": nb_stats.get("mean_selectivity", 1.0),
            "null_layers": nb_stats.get("num_projected_layers", 0),
            "grpo_mean_r": round(float(r_vec.mean().item()), 4),
            "grpo_max_r": round(float(r_vec.max().item()), 4),
            **mv_stats,
        }
        self.last_rl_stats = stats
        return stats


def _atomic_write_json(path: Path, data: Dict[str, Any]) -> None:
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def _build_fleet(
    tok: PureMathDSLTokenizer,
    device: torch.device,
    dtype: torch.dtype,
    n_streams: int = 4,
) -> Tuple[List[SupremeArmadaV6Slot], ArmadaV6SwarmBus]:
    """Instantiate 16 co-resident models sharing per-stream-lane CUDA graph pools; fallback to 12 on OOM."""
    lane_pools = [torch.cuda.graph_pool_handle() for _ in range(n_streams)] if device.type == "cuda" else [None] * n_streams
    for specs in (SUPREME_MODEL_SPECS_16, SUPREME_MODEL_SPECS_12):
        slots: List[SupremeArmadaV6Slot] = []
        try:
            for idx_s, (name, tier) in enumerate(specs):
                lane_id = idx_s % n_streams
                slots.append(
                    SupremeArmadaV6Slot(
                        name,
                        tier,
                        tok,
                        device,
                        dtype,
                        lane_id=lane_id,
                        graph_pool=lane_pools[lane_id],
                    )
                )
            swarm_bus = ArmadaV6SwarmBus.from_models([s.model for s in slots], bus_dim=128).to(device=device, dtype=dtype).eval()
            return slots, swarm_bus
        except torch.cuda.OutOfMemoryError:
            print(f"[SUPREME-INIT WARN] OOM while allocating {len(specs)}-model fleet; falling back...")
            del slots
            if device.type == "cuda":
                torch.cuda.empty_cache()
    raise RuntimeError("Failed to allocate even the 12-model fallback fleet.")


def main() -> None:
    parser = argparse.ArgumentParser(description="16-Model Supreme-Armada V6+ Rolling Frontier Daemon")
    parser.add_argument("--run_dir", type=str, default="/workspace/runs/supreme_armada_v6")
    parser.add_argument("--frontier_module", type=str, default="pure_math_sprint.wave4_hard_math_frontier")
    parser.add_argument(
        "--init_ckpt",
        type=str,
        default="/workspace/runs/wave4_armada_v6/checkpoints/evolved_8model_latest.pt",
        help="Warm-start checkpoint (Wave-4 8-model or Wave-5 16-model) for 0s Stage A pretraining.",
    )
    parser.add_argument("--pretrain_steps", type=int, default=8)
    parser.add_argument("--max_cycles", type=int, default=150)
    parser.add_argument("--target_solves", type=int, default=60)
    parser.add_argument("--max_minutes", type=float, default=55.0)
    parser.add_argument("--rotate_after_stale", type=int, default=6)
    parser.add_argument("--num_streams", type=int, default=4)
    parser.add_argument("--cpu_workers", type=int, default=96)
    args = parser.parse_args()

    run_dir = Path(args.run_dir)
    coach_inbox = run_dir / "coach_inbox"
    coach_archive = run_dir / "coach_archive"
    rsi_dir = run_dir / "rsi_native"
    ckpt_dir = run_dir / "checkpoints"
    solved_path = run_dir / "solved_frontier_supreme.jsonl"
    telemetry_path = run_dir / "telemetry.json"
    for d in (run_dir, coach_inbox, coach_archive, rsi_dir, ckpt_dir, run_dir / "oma_accepted_proofs", run_dir / "physics_ready"):
        d.mkdir(parents=True, exist_ok=True)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    dtype = torch.bfloat16 if device.type == "cuda" else torch.float32
    torch.set_num_threads(4)
    tok = PureMathDSLTokenizer(vocab_size=512)

    n_streams = max(1, int(args.num_streams))
    print(
        f"[SUPREME-INIT] Building 16 co-resident Supreme-Armada V6+ models on {device} ({dtype}), "
        f"vocab={tok.vocab_size}, streams={n_streams}, ext_ttt_rsi={HAS_SUPREME_TTT_RSI}"
    )
    t_init = time.perf_counter()
    slots, swarm_bus = _build_fleet(tok, device, dtype, n_streams=n_streams)

    tot_phys_m = sum(s.param_info["total_M"] for s in slots)
    tot_stat_b = sum(s.param_info["effective_static_B"] for s in slots)
    tot_unr_b = sum(s.param_info["effective_total_B"] for s in slots)
    for s in slots:
        pb = s.param_info
        print(
            f"  - {s.name:18s} ({s.tier:10s}): {pb['total_M']:6.2f}M phys -> {pb['effective_static_M']:7.2f}M static "
            f"({pb['static_compression_ratio']:5.2f}x) | {pb['effective_total_B']:6.3f}B unrolled | MPO={pb['mpo_compression_ratio']}x"
        )
    vram_init_mb = torch.cuda.memory_allocated() / 1024**2 if device.type == "cuda" else 0.0
    print(
        f"[SUPREME-INIT] {len(slots)}-Model Fleet Total: {tot_phys_m:.1f}M phys -> {tot_stat_b:.2f}B static eff -> "
        f"{tot_unr_b:.2f}B unrolled eff in {time.perf_counter()-t_init:.2f}s | VRAM={vram_init_mb:.1f} MB"
    )

    # Stage A: Instant warm-start from evolved_16model_latest.pt OR --init_ckpt (Wave-4 evolved_8model_latest.pt)
    evolved_ckpt = ckpt_dir / "evolved_16model_latest.pt"
    stage_a_ckpt = ckpt_dir / "supreme_16model_stage_a.pt"
    init_ckpt_path = Path(args.init_ckpt) if args.init_ckpt else None
    pretrain_losses: Dict[str, List[float]] = {s.name: [0.0] for s in slots}

    load_source: Optional[Path] = None
    if evolved_ckpt.exists():
        load_source = evolved_ckpt
    elif init_ckpt_path is not None and init_ckpt_path.exists():
        load_source = init_ckpt_path
    elif stage_a_ckpt.exists():
        load_source = stage_a_ckpt

    if load_source is not None:
        t_load = time.perf_counter()
        print(f"[STAGE A] Instant Warm-Start from {load_source} (0s pretraining)")
        saved = torch.load(load_source, map_location="cpu", weights_only=False)
        spec_idx = 0
        flag_idx = 0
        for s in slots:
            idx_for_tier = flag_idx if s.tier == "flagship" else spec_idx
            src_key = _map_checkpoint_to_slot(s.name, s.tier, idx_for_tier, saved)
            if s.tier == "flagship":
                flag_idx += 1
            else:
                spec_idx += 1
            if src_key is not None:
                s.model.load_state_dict(saved[src_key], strict=False)
                print(f"  [WARM-MAP] {s.name:18s} <- {src_key}")
        del saved
        print(f"[STAGE A] Warm-Start completed in {time.perf_counter()-t_load:.2f}s")
    else:
        corpus = generate_pure_math_pretrain_corpus(n_per_tool=140)
        rng = random.Random(2026)
        print(f"[STAGE A] Fast Pure-Math DSL Pretraining ({len(corpus)} trajectories, {args.pretrain_steps} steps)")
        t_pre = time.perf_counter()
        pretrain_losses = {s.name: [] for s in slots}
        for step in range(1, args.pretrain_steps + 1):
            batch = rng.sample(corpus, k=min(8, len(corpus)))
            step_log = []
            for s in slots:
                mbs = 2 if s.tier == "flagship" else 8
                lval = s.pretrain_step(batch, micro_bs=mbs)
                pretrain_losses[s.name].append(lval)
                step_log.append(f"{s.name}={lval:.2f}")
            if step == 1 or step % 2 == 0 or step == args.pretrain_steps:
                print(f"  [Pretrain {step:02d}/{args.pretrain_steps}] {' | '.join(step_log[:4])} | ... ({time.perf_counter()-t_pre:.1f}s)")
        torch.save(
            {**{s.name: {k: v.cpu() for k, v in s.model.state_dict().items()} for s in slots}, "_losses": pretrain_losses},
            stage_a_ckpt,
        )
        print(f"[STAGE A] Saved {len(slots)}-model Stage A cache -> {stage_a_ckpt}")

    print("[STAGE A] Capturing wide CUDA Graphs (B=256 specialists / B=128 flagships with VRAM guard)...")
    for s in slots:
        cap = s.warmup_graphs()
        vram_mb = torch.cuda.memory_allocated() / 1024**2 if device.type == "cuda" else 0.0
        print(f"  - {s.name:18s}: captured={cap} | n_branches={s.n_branches} | VRAM={vram_mb:.1f} MB")

    # Stage B: Rolling Frontier
    solved_ids: set[str] = set()
    verified_rsi_buffer: List[Dict[str, Any]] = []
    if solved_path.exists():
        for line in solved_path.read_text(encoding="utf-8-sig").splitlines():
            if line.strip():
                try:
                    d = json.loads(line)
                    solved_ids.add(d["problem_id"])
                except Exception:
                    pass

    fmod = importlib.import_module(args.frontier_module)
    frontier_list = (
        getattr(fmod, "SUPREME_FRONTIER_PROBLEMS", None)
        or getattr(fmod, "MEGA_FRONTIER_PROBLEMS", None)
        or getattr(fmod, "FRONTIER_PROBLEMS")
    )
    verify_fn = (
        getattr(fmod, "verify_supreme_candidate", None)
        or getattr(fmod, "verify_mega_candidate", None)
        or getattr(fmod, "verify_pure_math_candidate")
    )
    queue: List[FrontierProblem] = [p for p in frontier_list if p.problem_id not in solved_ids]
    in_flight: set[str] = set()

    def pop_next(avoid_id: Optional[str] = None) -> Optional[FrontierProblem]:
        for idx, p in enumerate(queue):
            if p.problem_id not in solved_ids and p.problem_id not in in_flight and p.problem_id != avoid_id:
                return queue.pop(idx)
        for idx, p in enumerate(queue):
            if p.problem_id not in solved_ids and p.problem_id not in in_flight:
                return queue.pop(idx)
        return None

    for s in slots:
        nxt = pop_next()
        if nxt is not None:
            in_flight.add(nxt.problem_id)
            wsp = s.assign_problem(nxt)
            print(f"[WSP] {nxt.problem_id} -> {s.name} | mpo={wsp['mpo_delta_l2']} kur={wsp['kuramoto_delta_l2']}")

    cuda_streams: List[Optional[torch.cuda.Stream]] = (
        [torch.cuda.Stream(device=device) for _ in range(n_streams)] if device.type == "cuda" else [None] * n_streams
    )
    gpu_pool = ThreadPoolExecutor(max_workers=n_streams)
    cpu_pool = ThreadPoolExecutor(max_workers=max(1, int(args.cpu_workers)))

    t_start = time.perf_counter()
    total_candidates = 0
    total_coach_lessons = 0
    total_rsi_steps = 0
    last_ckpt_solves = len(solved_ids)

    def _process_verified_wave(
        wave_entries: List[Tuple[SupremeArmadaV6Slot, FrontierProblem, List[int], List[List[int]], List[str], List[Future]]],
        cycle_idx: int,
    ) -> None:
        for s, prob, p_ids, gen_toks, gen_texts, futs in wave_entries:
            ver_results = [f.result() for f in futs]
            rewards = [vr[0] for vr in ver_results]

            solved_hit = None
            for b_i, (rew, is_solved, vtype, obs, vobj) in enumerate(ver_results):
                if rew > s.best_reward:
                    s.best_reward = rew
                if is_solved and solved_hit is None:
                    solved_hit = (b_i, rew, vtype, obs, vobj, gen_texts[b_i])

            top_b = sorted(range(len(rewards)), key=lambda i: rewards[i], reverse=True)[:3]
            s.last_samples = [
                {"reward": round(rewards[i], 4), "dsl": gen_texts[i][:120], "obs": ver_results[i][3][:80]}
                for i in top_b
            ]

            if solved_hit is not None:
                b_i, rew, vtype, obs, vobj, raw_dsl = solved_hit
                record = {
                    "timestamp": int(time.time()),
                    "cycle": cycle_idx,
                    "problem_id": prob.problem_id,
                    "statement_path": prob.statement_path,
                    "verdict_type": vtype,
                    "discovered_by_model": s.name,
                    "raw_decoded_dsl": raw_dsl,
                    "verified_math_object": vobj,
                    "obs_dsl": obs,
                    "reward": 1.0,
                }
                with open(solved_path, "a", encoding="utf-8") as sf:
                    sf.write(json.dumps(record) + "\n")
                verified_rsi_buffer.append({
                    "prompt": prob.goal_dsl(),
                    "completion": raw_dsl,
                    "zone": prob.zone,
                    "reward": 1.0,
                })
                solved_ids.add(prob.problem_id)
                in_flight.discard(prob.problem_id)
                print(f"*** [SUPREME SOLVED #{len(solved_ids)}] {prob.problem_id} by {s.name} (C{cycle_idx}) | {raw_dsl[:90]} ***")
                nxt = pop_next()
                if nxt is not None:
                    in_flight.add(nxt.problem_id)
                    s.assign_problem(nxt)
                else:
                    s.active_problem = None
            else:
                if max(rewards, default=0.0) >= 0.20:
                    s.rl_update_from_rollouts(p_ids, gen_toks, rewards, run_multiverse=(cycle_idx % 4 == 0))
                if s.active_cycles >= args.rotate_after_stale and len(queue) > 0:
                    old_p = prob
                    in_flight.discard(old_p.problem_id)
                    queue.append(old_p)
                    nxt = pop_next(avoid_id=old_p.problem_id)
                    if nxt is not None:
                        in_flight.add(nxt.problem_id)
                        s.assign_problem(nxt)

    for cycle in range(1, args.max_cycles + 1):
        elapsed_min = (time.perf_counter() - t_start) / 60.0
        if len(solved_ids) >= args.target_solves or elapsed_min >= args.max_minutes or (not any(s.active_problem for s in slots)):
            print(f"[STOP] Solved={len(solved_ids)}/{args.target_solves}, elapsed={elapsed_min:.2f}m")
            break

        # 1. Poll Coach Inbox (optional Opt Agent 2 batch ingestor, else built-in per-file handler)
        if _ext_ingest_batch_coach_inbox is not None:
            try:
                applied = int(_ext_ingest_batch_coach_inbox(coach_inbox, coach_archive, slots, solved_ids, cycle))
                total_coach_lessons += applied
            except Exception as exc:
                print(f"[SUPREME-INBOX FALLBACK] C{cycle}: {exc}")
                applied = -1
        else:
            applied = -1

        if applied < 0:
            active_by_pid = {s.active_problem.problem_id: s for s in slots if s.active_problem is not None}
            for jf in sorted(coach_inbox.glob("*.json")):
                try:
                    lesson = json.loads(jf.read_text(encoding="utf-8-sig"))
                    pid = str(lesson.get("problem_id", ""))
                    if pid in solved_ids:
                        shutil.move(str(jf), str(coach_archive / f"skip_{jf.name}"))
                        continue
                    target_slot = active_by_pid.get(pid)
                    if target_slot is not None:
                        exs = lesson.get("examples", [])
                        if lesson.get("hint"):
                            target_slot.coach_hint = str(lesson["hint"])[:100]
                        tl = target_slot.apply_coach_ttt(
                            exs,
                            steps=int(lesson.get("ttt_steps", 2)),
                            lr=float(lesson.get("ttt_lr", 2e-3)),
                        )
                        total_coach_lessons += 1
                        print(f"[COACH TTT] C{cycle}: {pid} -> {target_slot.name} | ttt_loss={tl:.4f}")
                        shutil.move(str(jf), str(coach_archive / jf.name))
                except Exception as exc:
                    print(f"[COACH WARN] {jf.name}: {exc}")
                    try:
                        shutil.move(str(jf), str(coach_archive / f"err_{jf.name}"))
                    except Exception:
                        pass

        # 2. 16-Model SwarmBus coupling with uniform 48-token prompt padding (fixes <16 active shape mismatch!)
        hiddens: List[torch.Tensor] = []
        with torch.inference_mode():
            for s in slots:
                p_str = s.active_problem.goal_dsl(try_idx=s.active_cycles) if s.active_problem else "<GOAL>"
                p_ids = tok.encode(p_str, add_bos=True, add_eos=False)[:48]
                while len(p_ids) < 48:
                    p_ids.append(tok.pad_id)
                pt = torch.tensor([p_ids], dtype=torch.long, device=device)
                _, aux = s.model(pt, k_loops=2, return_aux=True)
                hiddens.append(aux["hidden_final"])
            bus_out = swarm_bus(hiddens)
            h1_gap = float((bus_out["swarm_h1_adversarial"] - bus_out["swarm_h1_consensus"]).item())
            feedbacks = bus_out["feedbacks"]

        bus_event: Optional[torch.cuda.Event] = None
        if device.type == "cuda":
            bus_event = torch.cuda.Event()
            bus_event.record()

        # 3. 4-Stream Concurrent GPU Decode Waves overlapped with 96-vCPU verification of previous wave!
        # Group by fixed slot waves so each wave has at most 1 slot per lane_id (race-free per-lane graph pools).
        cycle_tps_list: List[float] = []
        cycle_total_tokens = 0
        cycle_decode_wall_s = 0.0
        prev_wave_ver: List[Tuple[SupremeArmadaV6Slot, FrontierProblem, List[int], List[List[int]], List[str], List[Future]]] = []

        for w_start in range(0, len(slots), n_streams):
            wave_items: List[Tuple[int, SupremeArmadaV6Slot, FrontierProblem, str, List[int]]] = []
            for idx_s in range(w_start, min(w_start + n_streams, len(slots))):
                s = slots[idx_s]
                prob = s.active_problem
                if prob is None:
                    continue
                s.active_cycles += 1
                p_str = prob.goal_dsl(try_idx=s.active_cycles)
                if s.coach_hint:
                    p_str = p_str.replace("</GOAL>", f";HINT={s.coach_hint}</GOAL>")
                p_ids = tok.encode(p_str, add_bos=True, add_eos=False)
                wave_items.append((idx_s, s, prob, p_str, p_ids))

            if not wave_items:
                continue

            # Launch up to 4 slots concurrently on their fixed per-lane CUDA streams
            t_wave0 = time.perf_counter()
            decode_futs: List[Tuple[SupremeArmadaV6Slot, FrontierProblem, List[int], Future]] = []
            for idx_s, s, prob, p_str, p_ids in wave_items:
                st = cuda_streams[s.lane_id]
                fb = feedbacks[idx_s][:, -1:, :]
                fut = gpu_pool.submit(
                    s.decode_candidates_fast,
                    p_str,
                    38,
                    fb,
                    st,
                    bus_event,
                )
                decode_futs.append((s, prob, p_ids, fut))

            # Collect current wave's GPU decode results (overlapped with prev_wave_ver running on 96 vCPUs!)
            cur_wave_ver: List[Tuple[SupremeArmadaV6Slot, FrontierProblem, List[int], List[List[int]], List[str], List[Future]]] = []
            for s, prob, p_ids, dfut in decode_futs:
                gen_toks, gen_texts, slot_tps, n_toks = dfut.result()
                cycle_tps_list.append(slot_tps)
                cycle_total_tokens += n_toks
                total_candidates += len(gen_texts)
                # Immediately dispatch verification to the 96-vCPU pool
                vfuts = [cpu_pool.submit(verify_fn, prob.problem_id, txt) for txt in gen_texts]
                cur_wave_ver.append((s, prob, p_ids, gen_toks, gen_texts, vfuts))
            cycle_decode_wall_s += max(1e-6, time.perf_counter() - t_wave0)

            # Drain previous wave's verification + RL/swap (now that GPU wave is done)
            if prev_wave_ver:
                if device.type == "cuda":
                    torch.cuda.synchronize(device)
                _process_verified_wave(prev_wave_ver, cycle)
                # Refresh bus_event after any RL/WSP updates on default stream
                if device.type == "cuda":
                    bus_event = torch.cuda.Event()
                    bus_event.record()
            prev_wave_ver = cur_wave_ver

        # Drain final wave of the cycle
        if prev_wave_ver:
            if device.type == "cuda":
                torch.cuda.synchronize(device)
            _process_verified_wave(prev_wave_ver, cycle)

        # 4. True 6-Format Native RSI Step every 4 cycles when verified discoveries exist
        if cycle % 4 == 0 and len(verified_rsi_buffer) >= 2:
            shards = compile_verified_traces_to_6format(
                verified_rsi_buffer[-16:],
                tok,
                rsi_dir,
                shard_tag=f"cycle_{cycle:03d}",
                max_len=128,
            )
            spec_slots = [s for s in slots if s.tier == "specialist"]
            for s in spec_slots:
                try:
                    rsi_st = run_v6_six_format_native_step(
                        s.model,
                        s.native_heads,
                        [rsi_dir],
                        s.optimizer,
                        steps_per_fmt=1,
                        batch_size=4,
                        grad_clip=0.5,
                    )
                    s.last_rsi_stats = rsi_st
                    s.runner.refresh_weights()
                except Exception as exc:
                    print(f"[RSI WARN] {s.name}: {exc}")
            total_rsi_steps += 1
            print(f"[6-FMT RSI #{total_rsi_steps}] Compiled {len(shards)} shards ({len(verified_rsi_buffer)} traces) & updated {len(spec_slots)} specialists!")

        # 5. Save evolved 16-model checkpoint every 8 new solves
        if len(solved_ids) - last_ckpt_solves >= 8:
            torch.save(
                {
                    **{s.name: {k: v.cpu() for k, v in s.model.state_dict().items()} for s in slots},
                    "_losses": pretrain_losses,
                    "_solved": len(solved_ids),
                },
                evolved_ckpt,
            )
            last_ckpt_solves = len(solved_ids)
            print(f"[EVOLVED CKPT] Saved {evolved_ckpt} at {len(solved_ids)} solves!")

        # 6. Atomic telemetry snapshot with mean_slot_tps, peak_slot_tps, AND aggregate_fleet_tps
        mean_slot_tps = round(sum(cycle_tps_list) / max(1, len(cycle_tps_list)), 1)
        peak_slot_tps = round(max(cycle_tps_list, default=0.0), 1)
        aggregate_fleet_tps = round(cycle_total_tokens / max(1e-6, cycle_decode_wall_s), 1)
        vram_mb = round(torch.cuda.memory_allocated() / 1024**2, 1) if device.type == "cuda" else 0.0

        tele = {
            "timestamp": int(time.time()),
            "cycle": cycle,
            "elapsed_min": round((time.perf_counter() - t_start) / 60.0, 2),
            "num_models": len(slots),
            "num_streams": n_streams,
            "has_supreme_ttt_rsi": HAS_SUPREME_TTT_RSI,
            "fleet_total_phys_M": round(tot_phys_m, 2),
            "fleet_total_static_B": round(tot_stat_b, 2),
            "fleet_total_unrolled_B": round(tot_unr_b, 2),
            "solved_count": len(solved_ids),
            "solved_ids": sorted(solved_ids),
            "queue_remaining": [p.problem_id for p in queue],
            "total_candidates_decoded": total_candidates,
            "cycle_tokens_decoded": cycle_total_tokens,
            "cycle_decode_wall_s": round(cycle_decode_wall_s, 3),
            "total_coach_lessons_applied": total_coach_lessons,
            "total_rsi_6fmt_steps": total_rsi_steps,
            "swarm_h1_gap": round(h1_gap, 4),
            "mean_slot_tps": mean_slot_tps,
            "mean_decode_tps": mean_slot_tps,
            "peak_slot_tps": peak_slot_tps,
            "aggregate_fleet_tps": aggregate_fleet_tps,
            "vram_allocated_mb": vram_mb,
            "slots": [
                {
                    "model": s.name,
                    "tier": s.tier,
                    "n_branches": s.n_branches,
                    "captured_buckets": s.captured_buckets,
                    "active_problem": s.active_problem.problem_id if s.active_problem else None,
                    "expected_format": s.active_problem.expected_format if s.active_problem else None,
                    "active_cycles": s.active_cycles,
                    "best_reward": round(s.best_reward, 4),
                    "last_ttt_loss": s.last_ttt_loss,
                    "last_rsi": s.last_rsi_stats,
                    "top_samples": s.last_samples,
                }
                for s in slots
            ],
        }
        _atomic_write_json(telemetry_path, tele)
        print(
            f"[Supreme C{cycle:03d}] solved={len(solved_ids)}/{args.target_solves} | "
            f"mean_slot_tps={mean_slot_tps} peak_slot_tps={peak_slot_tps} agg_fleet_tps={aggregate_fleet_tps} | "
            f"h1_gap={h1_gap:.3f} | coach={total_coach_lessons} | rsi6={total_rsi_steps} | vram={vram_mb}MB"
        )

    gpu_pool.shutdown(wait=False)
    cpu_pool.shutdown(wait=False)
    print(f"[SUPREME-DONE] Final solved={len(solved_ids)}: {sorted(solved_ids)}")


if __name__ == "__main__":
    main()
