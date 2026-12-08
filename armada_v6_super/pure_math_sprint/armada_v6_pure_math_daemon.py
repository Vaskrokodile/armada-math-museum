"""5-Model Co-Resident Armada V6 Pure-Math Rolling Frontier Daemon (RTX 6000 Ada).

Strictly enforces Local-Armada-First pure-math discovery:
  - ZERO Lean syntax inside the 5 local models (compact 512-token Pure-Math DSL ONLY).
  - 5 co-resident heterogeneous Armada V6 models:
      4x specialist_25m (30.52M phys -> 484.61M static eff / 708.95M total eff)
      1x flagship_150m  (144.20M phys -> 2.41B static eff / 3.764B total eff)
  - Stage A: Focused pure-math DSL pre-training (~60s on RTX 6000 Ada) on active tool grammar.
  - Stage B: Rolling Frontier Loop:
      1. Weight Space Programming (MPO bond cores + Kuramoto omega + Sheaf prototypes) on every new problem.
      2. Live Coach Inbox polling -> BondCoreTTT + focused active-problem updates ONLY.
      3. Real GPU CUDA-Graph decoding (PagedRecurrentStatePool + BucketedCUDAGraphRunner + SwarmBus).
      4. Deterministic parallel CPU pure-math verification.
      5. ALL V6 RL algorithms active: IG-TreeGRPO + DualFieldPTO (CISPO + 4-Zone Nullspace) +
         GeneralizationMultiverseGradEngine (held-out split).
      6. Instant solve logging (`solved_frontier.jsonl` with verbatim `discovered_by_model` +
         `raw_decoded_dsl` + `verified_math_object`) and immediate rolling swap to next unsolved problem.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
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
    PersistentZoneReplayBank,
    vectorized_obs_target_mask,
)
from serving.armada_vllm import BucketedCUDAGraphRunner, PagedRecurrentStatePool

from pure_math_sprint.pure_math_dsl import PureMathDSLTokenizer
from pure_math_sprint.pure_math_frontier import (
    FRONTIER_BY_ID,
    FRONTIER_PROBLEMS,
    FrontierProblem,
    generate_pure_math_pretrain_corpus,
    verify_pure_math_candidate,
)
from pure_math_sprint.weight_space_programming import program_model_weight_space


MODEL_SPECS: Tuple[Tuple[str, str], ...] = (
    ("spec_nt_25m", "specialist"),
    ("spec_alg_25m", "specialist"),
    ("spec_grp_25m", "specialist"),
    ("spec_comb_25m", "specialist"),
    ("flagship_150m", "flagship"),
)


def _pad_batch(seqs: Sequence[Sequence[int]], pad_id: int, max_len: int = 128) -> torch.Tensor:
    L = min(max_len, max(len(s) for s in seqs))
    L = max(8, L)
    out = torch.full((len(seqs), L), pad_id, dtype=torch.long)
    for i, s in enumerate(seqs):
        n = min(len(s), L)
        out[i, :n] = torch.tensor(s[:n], dtype=torch.long)
    return out


class ArmadaV6Slot:
    """One co-resident Armada V6 model with CUDA-Graph decoder + full RL/TTT/WSP stack."""

    def __init__(
        self,
        name: str,
        tier: str,
        tok: PureMathDSLTokenizer,
        device: torch.device,
        dtype: torch.dtype,
    ):
        self.name = name
        self.tier = tier
        self.tok = tok
        self.device = device
        self.dtype = dtype

        if tier == "flagship":
            cfg = ArmadaV6Config.flagship_150m(name=name, vocab_size=tok.vocab_size)
            self.n_branches = 32
            self.lr = 3.5e-4
        else:
            cfg = ArmadaV6Config.specialist_25m(name=name, vocab_size=tok.vocab_size)
            self.n_branches = 64
            self.lr = 7.0e-4

        self.model = ArmadaV6Model(cfg).to(device=device, dtype=dtype)
        self.param_info = self.model.parameter_breakdown()
        self.optimizer = RiemannianAdamW(self.model.parameters(), lr=self.lr, weight_decay=0.01)
        self.pto = DualFieldPTOTrainer(target_entropy=0.45)
        self.zone_bank = PersistentZoneReplayBank(num_zones=4, max_per_zone=12)
        self.ttt = BondCoreTTTSkillAdapter(self.model)
        self.mv = GeneralizationMultiverseGradEngine(num_universes=4, rank=8)

        self.pool = PagedRecurrentStatePool(self.model, max_slots=128, k_loops=2, device=device, dtype=dtype)
        self.runner = BucketedCUDAGraphRunner(
            self.model,
            self.pool,
            buckets=(1, 16, 32, 64),
            use_cuda_graph=True,
        )

        self.active_problem: Optional[FrontierProblem] = None
        self.active_cycles: int = 0
        self.best_reward: float = 0.0
        self.last_wsp: Dict[str, Any] = {}
        self.last_samples: List[Dict[str, Any]] = []
        self.last_rl_stats: Dict[str, Any] = {}
        self.last_ttt_loss: float = 0.0
        self.coach_hint: str = ""
        self.state_cache: Dict[str, Any] = {}

    def assign_problem(self, prob: FrontierProblem) -> Dict[str, Any]:
        """Unmerge old TTT adapter, assign fresh problem, and run Weight Space Programming."""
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

    def pretrain_step(
        self,
        batch_rows: Sequence[Tuple[str, str, int]],
        micro_bs: int = 8,
    ) -> float:
        self.model.train()
        self.optimizer.zero_grad(set_to_none=True)
        total_loss = 0.0
        n_chunks = max(1, math.ceil(len(batch_rows) / micro_bs))

        for start in range(0, len(batch_rows), micro_bs):
            sub = batch_rows[start : start + micro_bs]
            seqs_list: List[List[int]] = []
            prompt_lens: List[int] = []
            for p_str, c_str, z in sub:
                p_ids = self.tok.encode(p_str, add_bos=True, add_eos=False)
                c_ids = self.tok.encode(c_str, add_bos=False, add_eos=True)
                seqs_list.append(p_ids + c_ids)
                prompt_lens.append(len(p_ids))
            seqs = _pad_batch(seqs_list, self.tok.pad_id, max_len=112).to(self.device)
            labels = seqs.clone()
            labels[labels == self.tok.pad_id] = -100
            for i, pl in enumerate(prompt_lens):
                labels[i, : min(pl, labels.shape[1])] = -100

            # Populate zone bank for 4-zone nullspace protection
            z0 = sub[0][2]
            self.zone_bank.add(z0, seqs)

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

    def apply_coach_ttt(self, examples: Sequence[Dict[str, Any]], steps: int = 5, lr: float = 4e-3) -> float:
        """Apply live Test-Time Training ONLY on the active problem's pure-math Coach lessons."""
        if not examples:
            return 0.0
        seqs_list: List[List[int]] = []
        prompt_lens: List[int] = []
        for ex in examples[:16]:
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

        # 1. BondCore TTT adaptation (fast 2-step MPO bond core adaptation, stays active!)
        eff_lr = min(float(lr), 5e-3)
        ttt_loss = self.ttt.adapt(seqs[:2], labels[:2], steps=2, lr=eff_lr)

        # 2. Multi-step Riemannian SFT with Nullspace projection on the active problem's pure-math grammar
        sft_steps = max(1, min(int(steps), 5))
        self.model.train()
        z = self.active_problem.zone if self.active_problem else 0
        for _ in range(sft_steps):
            self.optimizer.zero_grad(set_to_none=True)
            logits, aux = self.model(seqs[:2], return_aux=True)
            ce = F.cross_entropy(
                logits[:, :-1, :].float().reshape(-1, logits.shape[-1]),
                labels[:2, 1:].long().reshape(-1),
                ignore_index=-100,
            )
            loss = ce + 0.02 * aux["aux_loss"].float()
            if torch.isfinite(loss):
                loss.backward()
                self.pto.null_bank.project_gradients(self.model, active_zone=z)
                torch.nn.utils.clip_grad_norm_(self.model.parameters(), 0.5)
                self.optimizer.step()
                ttt_loss = round(float(ce.detach().item()), 4)
                with torch.no_grad():
                    for p in self.model.parameters():
                        if not torch.isfinite(p).all():
                            p.nan_to_num_(nan=0.0, posinf=1.0, neginf=-1.0)
                if ttt_loss < 0.06:
                    break

        self.runner.refresh_weights()
        self.last_ttt_loss = float(ttt_loss)
        return float(ttt_loss)

    @torch.inference_mode()
    def decode_candidates(
        self,
        prompt_str: str,
        max_new_tokens: int = 48,
        swarm_feedback: Optional[torch.Tensor] = None,
    ) -> Tuple[List[List[int]], List[str], float]:
        """Real GPU CUDA-Graph fork-and-decode across 3 temperature tiers (Explorer/DeepReason/Certifier)."""
        t0 = time.perf_counter()
        self.model.eval()
        p_ids = self.tok.encode(prompt_str, add_bos=True, add_eos=False)
        pt = torch.tensor([p_ids], dtype=torch.long, device=self.device)

        all_tok_lists: List[List[int]] = []
        all_texts: List[str] = []
        # Split branches across 3 role temperatures (Certifier low, DeepReason mid, Explorer high)
        n_tot = self.n_branches
        n_each = max(8, n_tot // 3)
        temps = [(0.15, n_each), (0.55, n_each), (1.05, n_tot - 2 * n_each)]

        src_slot = self.pool.alloc_slot()
        try:
            logits_src, _ = self.runner.prefill_slots(pt, [src_slot], swarm_feedback=swarm_feedback)
            for temp, cnt in temps:
                if cnt <= 0:
                    continue
                dst_slots = self.pool.alloc_slots(cnt)
                try:
                    self.pool.fork_slot(src_slot, dst_slots)
                    first_logits = logits_src.expand(cnt, -1).clone()
                    gen_ids, _ = self.runner.decode_slots(
                        dst_slots,
                        first_logits,
                        max_new_tokens=max_new_tokens,
                        temperature=temp,
                        top_p=0.95,
                        eos_id=self.tok.eos_id,
                    )
                    rows_cpu = gen_ids.cpu().tolist()
                    for r in rows_cpu:
                        if self.tok.eos_id in r:
                            r_trim = r[: r.index(self.tok.eos_id) + 1]
                        else:
                            r_trim = r
                        all_tok_lists.append(r_trim)
                        all_texts.append(self.tok.decode(r_trim, skip_special=False))
                finally:
                    self.pool.free_slots(dst_slots)
        finally:
            self.pool.free_slot(src_slot)

        dt = max(1e-6, time.perf_counter() - t0)
        tot_toks = sum(len(x) for x in all_tok_lists)
        return all_tok_lists, all_texts, tot_toks / dt

    def rl_update_from_rollouts(
        self,
        prompt_ids: Sequence[int],
        gen_tok_lists: Sequence[Sequence[int]],
        rewards: Sequence[float],
        run_multiverse: bool = False,
    ) -> Dict[str, Any]:
        """Run IG-TreeGRPO + DualFieldPTO (CISPO + 4-Zone Nullspace) + optional MultiverseGrad."""
        if not gen_tok_lists:
            return {}
        z = self.active_problem.zone if self.active_problem else 0
        # Select top-4 highest reward + 4 diverse rollouts for group-relative RL
        indexed = sorted(enumerate(rewards), key=lambda kv: kv[1], reverse=True)
        chosen_idx = [i for i, _ in indexed[:4]] + [i for i, _ in indexed[-4:]]
        chosen_idx = list(dict.fromkeys(chosen_idx))[:8]

        seqs_list = [list(prompt_ids) + list(gen_tok_lists[i]) for i in chosen_idx]
        r_vec = torch.tensor([rewards[i] for i in chosen_idx], dtype=torch.float32, device=self.device)
        # Group-relative advantages (IG-TreeGRPO)
        std = r_vec.std().clamp(min=0.05)
        adv = (r_vec - r_vec.mean()) / std

        seqs = _pad_batch(seqs_list, self.tok.pad_id, max_len=192).to(self.device)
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

        # Cap batch for flagship to avoid OOM
        bs_cap = 4 if self.tier == "flagship" else 8
        pto_stats = self.pto.cispo_step(
            self.model,
            self.optimizer,
            seqs[:bs_cap],
            action_mask[:bs_cap],
            adv[:bs_cap],
            active_zone=z,
        )

        mv_stats: Dict[str, Any] = {}
        if run_multiverse and seqs.shape[0] >= 4 and float(r_vec.max().item()) >= 0.15:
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


def main() -> None:
    parser = argparse.ArgumentParser(description="Armada V6 Pure-Math Rolling Frontier Daemon")
    parser.add_argument("--run_dir", type=str, default="/workspace/runs/pure_math_sprint")
    parser.add_argument("--pretrain_steps", type=int, default=45)
    parser.add_argument("--max_cycles", type=int, default=160)
    parser.add_argument("--target_solves", type=int, default=12)
    parser.add_argument("--max_minutes", type=float, default=52.0)
    parser.add_argument("--rotate_after_stale", type=int, default=14)
    args = parser.parse_args()

    run_dir = Path(args.run_dir)
    coach_inbox = run_dir / "coach_inbox"
    coach_archive = run_dir / "coach_archive"
    solved_path = run_dir / "solved_frontier.jsonl"
    telemetry_path = run_dir / "telemetry.json"
    for d in (run_dir, coach_inbox, coach_archive, run_dir / "checkpoints", run_dir / "verified_lean"):
        d.mkdir(parents=True, exist_ok=True)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    dtype = torch.bfloat16 if device.type == "cuda" else torch.float32
    tok = PureMathDSLTokenizer(vocab_size=512)

    print(f"[INIT] Building 5 co-resident Armada V6 Pure-Math models on {device} ({dtype}), vocab={tok.vocab_size}")
    t_init = time.perf_counter()
    slots: List[ArmadaV6Slot] = [ArmadaV6Slot(name, tier, tok, device, dtype) for name, tier in MODEL_SPECS]
    swarm_bus = ArmadaV6SwarmBus.from_models([s.model for s in slots], bus_dim=128).to(device=device, dtype=dtype).eval()

    for s in slots:
        pb = s.param_info
        print(
            f"  - {s.name} ({s.tier}): {pb['total_M']}M phys -> {pb['effective_static_M']}M static eff "
            f"({pb['static_compression_ratio']}x) | {pb['effective_total_B']}B unrolled ({pb['whole_model_compression_ratio']}x)"
        )
    print(f"[INIT] Fleet ready in {time.perf_counter() - t_init:.2f}s | VRAM={torch.cuda.memory_allocated()/1024**2:.1f} MB")

    # =========================================================================
    # STAGE A: Focused Pure-Math-Only Pre-Training (~60s on RTX 6000 Ada)
    # =========================================================================
    stage_a_ckpt = run_dir / "checkpoints" / "stage_a_fleet.pt"
    pretrain_losses: Dict[str, List[float]] = {s.name: [0.0] for s in slots}
    if stage_a_ckpt.exists():
        print(f"[STAGE A] Loading cached Stage A pure-math fleet from {stage_a_ckpt}")
        saved = torch.load(stage_a_ckpt, map_location="cpu", weights_only=False)
        for s in slots:
            if s.name in saved:
                s.model.load_state_dict(saved[s.name], strict=False)
        pretrain_losses = saved.get("_losses", pretrain_losses)
    else:
        corpus = generate_pure_math_pretrain_corpus(n_per_tool=140)
        rng = random.Random(42)
        print(f"[STAGE A] Pure-Math DSL Pre-Training ONLY ({len(corpus)} toy/grammar trajectories, {args.pretrain_steps} steps)")
        t_pre = time.perf_counter()
        pretrain_losses = {s.name: [] for s in slots}
        for step in range(1, args.pretrain_steps + 1):
            batch = rng.sample(corpus, k=min(8, len(corpus)))
            step_log = []
            for s in slots:
                mbs = 4 if s.tier == "flagship" else 8
                lval = s.pretrain_step(batch, micro_bs=mbs)
                pretrain_losses[s.name].append(lval)
                step_log.append(f"{s.name}={lval:.3f}")
            if step == 1 or step % 3 == 0 or step == args.pretrain_steps:
                print(f"  [Pretrain {step:02d}/{args.pretrain_steps}] {' | '.join(step_log)} ({time.perf_counter()-t_pre:.1f}s)")
        torch.save({**{s.name: {k: v.cpu() for k, v in s.model.state_dict().items()} for s in slots}, "_losses": pretrain_losses}, stage_a_ckpt)
        print(f"[STAGE A] Cached pure-math fleet checkpoint -> {stage_a_ckpt}")

    # Capture CUDA graphs AFTER focused pre-training
    print("[STAGE A] Warming up CUDA Graph buckets [1, 16, 32, 64] for all 5 models...")
    for s in slots:
        s.runner.refresh_weights()
        cap = s.runner.warmup([1, 16, 32, 64])
        print(f"  - {s.name}: captured={cap}")

    # =========================================================================
    # STAGE B: Rolling Frontier Queue + Weight Space Programming + Live Coach TTT + ALL RL
    # =========================================================================
    solved_ids: set[str] = set()
    if solved_path.exists():
        for line in solved_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                try:
                    solved_ids.add(json.loads(line)["problem_id"])
                except Exception:
                    pass

    queue: List[FrontierProblem] = [p for p in FRONTIER_PROBLEMS if p.problem_id not in solved_ids]
    in_flight: set[str] = set()

    def pop_next_problem(avoid_id: Optional[str] = None) -> Optional[FrontierProblem]:
        for idx, p in enumerate(queue):
            if p.problem_id not in solved_ids and p.problem_id not in in_flight and p.problem_id != avoid_id:
                return queue.pop(idx)
        # Re-check without avoid_id if queue is tight
        for idx, p in enumerate(queue):
            if p.problem_id not in solved_ids and p.problem_id not in in_flight:
                return queue.pop(idx)
        return None

    for s in slots:
        nxt = pop_next_problem()
        if nxt is not None:
            in_flight.add(nxt.problem_id)
            wsp = s.assign_problem(nxt)
            print(
                f"[WSP] Assigned {nxt.problem_id} -> {s.name} | "
                f"mpo_delta={wsp['mpo_delta_l2']} kur_delta={wsp['kuramoto_delta_l2']} sheaf_delta={wsp['sheaf_delta_l2']}"
            )

    t_start = time.perf_counter()
    cpu_pool = ThreadPoolExecutor(max_workers=48)
    total_candidates = 0
    total_coach_lessons = 0

    for cycle in range(1, args.max_cycles + 1):
        elapsed_min = (time.perf_counter() - t_start) / 60.0
        if len(solved_ids) >= args.target_solves or elapsed_min >= args.max_minutes:
            print(f"[STOP] Solved={len(solved_ids)}/{args.target_solves}, elapsed={elapsed_min:.1f}m")
            break

        # 1. Poll Coach Inbox (strictly ONLY for currently active unsolved problems!)
        active_by_pid = {s.active_problem.problem_id: s for s in slots if s.active_problem is not None}
        for jf in sorted(coach_inbox.glob("*.json")):
            try:
                lesson = json.loads(jf.read_text(encoding="utf-8"))
                pid = str(lesson.get("problem_id", ""))
                if pid in solved_ids:
                    shutil.move(str(jf), str(coach_archive / f"skip_solved_{jf.name}"))
                    continue
                target_slot = active_by_pid.get(pid)
                if target_slot is not None:
                    exs = lesson.get("examples", [])
                    if lesson.get("hint"):
                        target_slot.coach_hint = str(lesson["hint"])[:120]
                    tl = target_slot.apply_coach_ttt(
                        exs,
                        steps=int(lesson.get("ttt_steps", 6)),
                        lr=float(lesson.get("ttt_lr", 4e-3)),
                    )
                    total_coach_lessons += 1
                    print(f"[COACH TTT] Cycle {cycle}: {pid} -> {target_slot.name} | {len(exs)} exs | ttt_loss={tl:.4f}")
                    shutil.move(str(jf), str(coach_archive / jf.name))
            except Exception as exc:
                print(f"[COACH WARN] {jf.name}: {exc}")
                try:
                    shutil.move(str(jf), str(coach_archive / f"err_{jf.name}"))
                except Exception:
                    pass

        # 2. SwarmBus cross-model latent coupling across all 5 active goals
        hiddens: List[torch.Tensor] = []
        with torch.inference_mode():
            for s in slots:
                p_str = s.active_problem.goal_dsl(try_idx=s.active_cycles) if s.active_problem else "<GOAL>"
                if s.coach_hint:
                    p_str = p_str.replace("</GOAL>", f";HINT={s.coach_hint}</GOAL>")
                p_ids = tok.encode(p_str, add_bos=True, add_eos=False)[:48]
                pt = torch.tensor([p_ids], dtype=torch.long, device=device)
                _, aux = s.model(pt, k_loops=2, return_aux=True)
                hiddens.append(aux["hidden_final"])
            bus_out = swarm_bus(hiddens)
            h1_gap = float((bus_out["swarm_h1_adversarial"] - bus_out["swarm_h1_consensus"]).item())
            feedbacks = bus_out["feedbacks"]

        # 3. Real GPU CUDA-Graph decoding + 48-thread deterministic pure-math verification + RL + Rolling Swap
        cycle_tps_list: List[float] = []
        for idx_s, s in enumerate(slots):
            prob = s.active_problem
            if prob is None:
                continue
            s.active_cycles += 1
            p_str = prob.goal_dsl(try_idx=s.active_cycles)
            if s.coach_hint:
                p_str = p_str.replace("</GOAL>", f";HINT={s.coach_hint}</GOAL>")
            p_ids = tok.encode(p_str, add_bos=True, add_eos=False)

            gen_toks, gen_texts, tps = s.decode_candidates(
                p_str,
                max_new_tokens=38,
                swarm_feedback=feedbacks[idx_s][:, -1:, :],
            )
            cycle_tps_list.append(tps)
            total_candidates += len(gen_texts)

            # Verify all branches in parallel on CPU
            futs = [
                cpu_pool.submit(verify_pure_math_candidate, prob.problem_id, txt, s.state_cache)
                for txt in gen_texts
            ]
            ver_results = [f.result() for f in futs]
            rewards = [vr[0] for vr in ver_results]

            solved_hit = None
            for b_i, (rew, is_solved, vtype, obs, vobj) in enumerate(ver_results):
                if rew > s.best_reward:
                    s.best_reward = rew
                if is_solved and solved_hit is None:
                    solved_hit = (b_i, rew, vtype, obs, vobj, gen_texts[b_i])

            # Keep top-3 near-miss samples for Coach telemetry
            top_b = sorted(range(len(rewards)), key=lambda i: rewards[i], reverse=True)[:3]
            s.last_samples = [
                {
                    "reward": round(rewards[i], 4),
                    "dsl": gen_texts[i][:140],
                    "obs": ver_results[i][3][:100],
                }
                for i in top_b
            ]

            if solved_hit is not None:
                b_i, rew, vtype, obs, vobj, raw_dsl = solved_hit
                record = {
                    "timestamp": int(time.time()),
                    "cycle": cycle,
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
                solved_ids.add(prob.problem_id)
                in_flight.discard(prob.problem_id)
                print(
                    f"*** [SOLVED #{len(solved_ids)}] {prob.problem_id} ({vtype}) by {s.name} at cycle {cycle} | "
                    f"DSL={raw_dsl[:100]} ***"
                )
                # INSTANT ROLLING SWAP: drop solved problem, pull fresh unsolved problem, Weight Space Program it!
                nxt = pop_next_problem()
                if nxt is not None:
                    in_flight.add(nxt.problem_id)
                    wsp = s.assign_problem(nxt)
                    print(
                        f"  [SWAP] {s.name} -> {nxt.problem_id} | "
                        f"mpo_delta={wsp['mpo_delta_l2']} kur_delta={wsp['kuramoto_delta_l2']}"
                    )
                else:
                    s.active_problem = None
            else:
                # Run ALL V6 RL algorithms on real GPU rollouts ONLY for unsolved active problem (noise-guarded)
                if max(rewards, default=0.0) >= 0.20:
                    s.rl_update_from_rollouts(
                        p_ids,
                        gen_toks,
                        rewards,
                        run_multiverse=(cycle % 4 == 0),
                    )
                # Rotate stale problems back to end of queue if stuck too long
                if s.active_cycles >= args.rotate_after_stale and len(queue) > 0:
                    old_p = prob
                    in_flight.discard(old_p.problem_id)
                    queue.append(old_p)
                    nxt = pop_next_problem(avoid_id=old_p.problem_id)
                    if nxt is not None:
                        in_flight.add(nxt.problem_id)
                        s.assign_problem(nxt)
                        print(f"  [ROTATE] {s.name}: {old_p.problem_id} -> {nxt.problem_id}")

        # 4. Write atomic live telemetry for Gemini Coach & Translator subagents
        tele = {
            "timestamp": int(time.time()),
            "cycle": cycle,
            "elapsed_min": round((time.perf_counter() - t_start) / 60.0, 2),
            "solved_count": len(solved_ids),
            "solved_ids": sorted(solved_ids),
            "queue_remaining": [p.problem_id for p in queue],
            "total_candidates_decoded": total_candidates,
            "total_coach_lessons_applied": total_coach_lessons,
            "swarm_h1_gap": round(h1_gap, 4),
            "mean_decode_tps": round(sum(cycle_tps_list) / max(1, len(cycle_tps_list)), 1),
            "vram_allocated_mb": round(torch.cuda.memory_allocated() / 1024**2, 1) if device.type == "cuda" else 0.0,
            "pretrain_final_ce": {k: v[-1] for k, v in pretrain_losses.items()},
            "slots": [
                {
                    "model": s.name,
                    "tier": s.tier,
                    "active_problem": s.active_problem.problem_id if s.active_problem else None,
                    "expected_format": s.active_problem.expected_format if s.active_problem else None,
                    "active_cycles": s.active_cycles,
                    "best_reward": round(s.best_reward, 4),
                    "last_ttt_loss": s.last_ttt_loss,
                    "last_wsp": s.last_wsp,
                    "last_rl": s.last_rl_stats,
                    "top_samples": s.last_samples,
                }
                for s in slots
            ],
        }
        _atomic_write_json(telemetry_path, tele)
        print(
            f"[Cycle {cycle:03d}] solved={len(solved_ids)}/{args.target_solves} | "
            f"active={[s.active_problem.problem_id if s.active_problem else None for s in slots]} | "
            f"tps={tele['mean_decode_tps']} | h1_gap={h1_gap:.3f} | coach={total_coach_lessons}"
        )

    cpu_pool.shutdown(wait=False)
    print(f"[DONE] Final solved={len(solved_ids)}: {sorted(solved_ids)}")


if __name__ == "__main__":
    main()
