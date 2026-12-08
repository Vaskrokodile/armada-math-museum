"""Armada V6 Dual-Track Super Orchestrator (`E:\\armada_v6\\world_harness\\armada_super_orchestrator.py`).

Connects directly to the live `Armada-vLLM` HTTP server (`http://127.0.0.1:8000`):
  - `GET /v1/models`
  - `POST /v1/armada/fork_search`
  - `POST /v1/armada/ttt_update`

Dispatches concurrent worker batches (`70%` Full Math Problems + `30%` Physics Problems),
verifies every Armada-decoded DSL witness (`raw_decoded_dsl`) using:
  - `Math-World` (Zig `math_world_harness` binary when built, or deterministic Python fallback)
  - `Physics-World` (`physics_world.verify_physics_candidate`)
Computes structural + novelty + non-triviality rewards, triggers online `POST /v1/armada/ttt_update`,
and logs strict provenance to:
  - `discoveries_ledger.jsonl`
  - `ready_for_lean_translation.jsonl`
  - `ready_for_physics_evidence.jsonl`
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import threading
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple
import urllib.error
import urllib.request

_WH_DIR = Path(__file__).resolve().parent
if str(_WH_DIR) not in sys.path:
    sys.path.insert(0, str(_WH_DIR))

import physics_world  # noqa: E402


# =============================================================================
# 1. Armada-vLLM HTTP Client
# =============================================================================

class ArmadaVLLMClient:
    def __init__(self, base_url: str = "http://127.0.0.1:8000", timeout_sec: float = 240.0):
        self.base_url = base_url.rstrip("/")
        self.timeout_sec = timeout_sec

    def _req(self, method: str, path: str, payload: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        url = f"{self.base_url}{path}"
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        headers = {"Content-Type": "application/json", "Accept": "application/json"}
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        with urllib.request.urlopen(req, timeout=self.timeout_sec) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def list_models(self) -> Dict[str, Any]:
        return self._req("GET", "/v1/models")

    def fork_search(
        self,
        prompt: str,
        track: str,
        problem_id: str,
        n_candidates: int = 4,
        max_tokens: int = 192,
        temperature: float = 0.7,
        model: Optional[str] = None,
    ) -> Dict[str, Any]:
        payload: Dict[str, Any] = {
            "prompt": prompt,
            "track": track,
            "problem_id": problem_id,
            "n_candidates": n_candidates,
            "max_tokens": max_tokens,
            "temperature": temperature,
        }
        if model is not None:
            payload["model"] = model
        return self._req("POST", "/v1/armada/fork_search", payload)

    def ttt_update(
        self,
        problem_id: str,
        track: str,
        prompt: str,
        raw_decoded_dsl: str,
        reward: float,
        zone: int,
        model: Optional[str] = None,
    ) -> Dict[str, Any]:
        payload: Dict[str, Any] = {
            "problem_id": problem_id,
            "track": track,
            "prompt": prompt,
            "completion": raw_decoded_dsl,
            "reward": float(reward),
            "zone": int(zone),
        }
        if model is not None:
            payload["model"] = model
        return self._req("POST", "/v1/armada/ttt_update", payload)


# =============================================================================
# 2. Math-World Verifier Bridge (Zig binary + exact Python fallback)
# =============================================================================

_INT_RE = re.compile(r"-?\d+")


def _is_prime_u64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_math_candidate(
    problem_id: str,
    domain: str,
    dsl_payload: str,
    zig_bin: Optional[Path] = None,
) -> Dict[str, Any]:
    """Verify an Armada-decoded Math-World witness using Zig binary (if present) or Python exact checks."""
    if zig_bin is not None and zig_bin.exists():
        try:
            cp = subprocess.run(
                [str(zig_bin), "verify", "--dsl", dsl_payload[:1024]],
                capture_output=True,
                text=True,
                timeout=8,
                check=False,
            )
            if cp.returncode == 0 and cp.stdout.strip():
                res = json.loads(cp.stdout.strip().splitlines()[-1])
                return {
                    "problem_id": problem_id,
                    "domain": domain,
                    "reward": float(res.get("reward", 0.2)),
                    "verified": bool(res.get("verified", False)),
                    "diagnostics": {"engine": "zig_math_world", **res},
                }
        except Exception:
            pass

    # Python exact mathematical witness check
    low = dsl_payload.upper()
    nums = [int(x) for x in _INT_RE.findall(dsl_payload)[:32]]
    if ("PRIME=" in low or "CUNNINGHAM" in low) and nums:
        primes = [n for n in nums if _is_prime_u64(abs(n))]
        if len(primes) == len(nums) and len(nums) >= 2:
            return {
                "problem_id": problem_id,
                "domain": domain,
                "reward": 0.95,
                "verified": True,
                "diagnostics": {"engine": "py_exact", "kind": "PRIME_WITNESS", "count": len(primes)},
            }
        if primes:
            return {
                "problem_id": problem_id,
                "domain": domain,
                "reward": 0.50,
                "verified": False,
                "diagnostics": {"engine": "py_exact", "kind": "PRIME_PARTIAL", "count": len(primes)},
            }

    if "SIDON" in low and len(nums) >= 4:
        pos = [n for n in nums if n >= 0][:16]
        sums = {pos[i] + pos[j] for i in range(len(pos)) for j in range(i, len(pos))}
        expected = len(pos) * (len(pos) + 1) // 2
        if len(sums) == expected:
            return {
                "problem_id": problem_id,
                "domain": domain,
                "reward": 0.95,
                "verified": True,
                "diagnostics": {"engine": "py_exact", "kind": "SIDON_EXACT", "k": len(pos)},
            }

    has_lean_skeleton = any(k in dsl_payload for k in ("theorem", "lemma", "have ", "exact ", "apply ", "<ANS>", "<WITNESS>"))
    non_trivial = len(dsl_payload.strip()) >= 24 and ("sorry" not in dsl_payload.lower()) and ("native_decide" not in dsl_payload.lower())
    reward = 0.40 if (has_lean_skeleton and non_trivial) else (0.15 if non_trivial else 0.0)
    return {
        "problem_id": problem_id,
        "domain": domain,
        "reward": reward,
        "verified": False,
        "diagnostics": {"engine": "py_structural", "has_lean_skeleton": has_lean_skeleton, "non_trivial": non_trivial},
    }


# =============================================================================
# 3. Orchestrator Loop & Strict Provenance Ledgers
# =============================================================================

def _zone_from_domain(domain_or_track: str) -> int:
    s = domain_or_track.upper()
    if "NUMBER" in s or "PRIME" in s:
        return 0
    if "QUANTUM" in s or "ALGEBRA" in s:
        return 1
    if "INTERVAL" in s or "DYNAMICS" in s or "BSD" in s:
        return 2
    return 3


class SuperOrchestrator:
    def __init__(
        self,
        server_url: str = "http://127.0.0.1:8000",
        targets_dir: Path | str = Path(r"E:\armada_v6\world_harness\targets"),
        ledger_dir: Path | str = Path(r"E:\armada_v6\world_harness\ledgers"),
        zig_bin: Optional[Path | str] = None,
        reward_threshold: float = 0.75,
        workers: int = 8,
        math_ratio: float = 0.70,
        seed: int = 42,
    ):
        self.client = ArmadaVLLMClient(base_url=server_url)
        self.targets_dir = Path(targets_dir)
        self.ledger_dir = Path(ledger_dir)
        self.ledger_dir.mkdir(parents=True, exist_ok=True)
        self.reward_threshold = float(reward_threshold)
        self.workers = max(1, int(workers))
        self.math_ratio = float(math_ratio)
        self.rng = random.Random(seed)

        if zig_bin is not None:
            self.zig_bin: Optional[Path] = Path(zig_bin)
        else:
            cand_lin = _WH_DIR / "math_world_zig" / "zig-out" / "bin" / "math_world_harness"
            cand_win = _WH_DIR / "math_world_zig" / "zig-out" / "bin" / "math_world_harness.exe"
            self.zig_bin = cand_win if cand_win.exists() else (cand_lin if cand_lin.exists() else None)

        self.discoveries_path = self.ledger_dir / "discoveries_ledger.jsonl"
        self.lean_ready_path = self.ledger_dir / "ready_for_lean_translation.jsonl"
        self.physics_ready_path = self.ledger_dir / "ready_for_physics_evidence.jsonl"

        self._lock = threading.Lock()
        self._seen_hashes: Set[str] = set()
        self.math_targets: List[Dict[str, Any]] = []
        self.physics_targets: List[Dict[str, Any]] = []
        self._load_targets()

    def _load_targets(self) -> None:
        mp = self.targets_dir / "math_full_targets.json"
        pp = self.targets_dir / "physics_targets.json"
        if mp.exists():
            self.math_targets = json.loads(mp.read_text(encoding="utf-8")).get("targets", [])
        if pp.exists():
            self.physics_targets = json.loads(pp.read_text(encoding="utf-8")).get("targets", [])

    def _append_jsonl(self, path: Path, record: Dict[str, Any]) -> None:
        line = json.dumps(record, ensure_ascii=False) + "\n"
        with self._lock:
            with open(path, "a", encoding="utf-8") as f:
                f.write(line)

    def _novelty_bonus(self, raw_dsl: str) -> float:
        h = hashlib.sha256(raw_dsl.strip().encode("utf-8")).hexdigest()
        with self._lock:
            if h in self._seen_hashes:
                return 0.0
            self._seen_hashes.add(h)
            return 0.05

    def _build_prompt(self, track: str, target: Dict[str, Any]) -> str:
        if track == "math":
            lemmas_str = "; ".join(
                f"{lm['name']}:{lm['signature']}" for lm in target.get("top_lemmas", [])[:3]
            )
            return (
                f"{target.get('goal_dsl', '')}"
                f"<DOMAIN={target.get('domain', 'AlgebraAnalysis')}>"
                f"<LEMMAS>{lemmas_str[:400]}</LEMMAS>"
                f"<STMT>{target.get('statement_preview', '')[:500]}</STMT>"
            )
        return (
            f"{target.get('goal_dsl', '')}"
            f"<VERIFY={target.get('verify', 'lean')}>"
            f"<STMT>{target.get('statement_preview', '')[:500]}</STMT>"
        )

    def process_one_task(
        self,
        track: str,
        target: Dict[str, Any],
        dry_run_candidates: Optional[List[Dict[str, Any]]] = None,
    ) -> List[Dict[str, Any]]:
        pid = str(target["problem_id"])
        prompt = self._build_prompt(track, target)

        routed_model: Optional[str] = None
        if dry_run_candidates is not None:
            candidates = dry_run_candidates
        else:
            dom = str(target.get("domain", ""))
            if track == "physics":
                routed_model = "spec_phys_25m" if self.rng.random() < 0.7 else "flagship_150m"
            elif "Number" in dom:
                routed_model = "spec_nt_25m" if self.rng.random() < 0.7 else "flagship_150m"
            elif "Graph" in dom:
                routed_model = "spec_graph_25m" if self.rng.random() < 0.7 else "flagship_150m"
            elif "Combinatorics" in dom:
                routed_model = "spec_comb_25m" if self.rng.random() < 0.7 else "flagship_150m"
            else:
                routed_model = "flagship_150m"
            resp = self.client.fork_search(
                prompt=prompt, track=track, problem_id=pid, n_candidates=4, max_tokens=128, model=routed_model
            )
            candidates = resp.get("branches") or resp.get("candidates") or [resp]

        outcomes: List[Dict[str, Any]] = []
        best_ttt_candidate: Optional[Tuple[str, float, int]] = None
        for cand in candidates:
            raw_dsl = str(cand.get("raw_decoded_dsl") or cand.get("text") or "")
            model_name = str(cand.get("discovered_by_model") or cand.get("model") or "ArmadaV6-Unknown")
            h1_energy = float(cand.get("h1_energy", 0.0))
            if not raw_dsl.strip():
                continue

            if track == "math":
                ver = verify_math_candidate(pid, str(target.get("domain", "AlgebraAnalysis")), raw_dsl, self.zig_bin)
                zone = _zone_from_domain(str(target.get("domain", "")))
                verify_mode = "lean"
            else:
                ver = physics_world.verify_physics_candidate(pid, raw_dsl)
                fields_str = " ".join(str(x) for x in target.get("fields", []))
                zone = _zone_from_domain(fields_str + " " + str(target.get("verify", "")))
                verify_mode = str(target.get("verify", "lean"))

            novelty = self._novelty_bonus(raw_dsl)
            reward = min(1.0, float(ver["reward"]) + (novelty if ver["reward"] > 0.25 else 0.0))

            ledger_entry = {
                "timestamp": int(time.time()),
                "track": track,
                "problem_id": pid,
                "discovered_by_model": model_name,
                "raw_decoded_dsl": raw_dsl,
                "verified_math_object": ver["diagnostics"],
                "reward": round(reward, 4),
                "h1_energy": round(h1_energy, 6),
            }
            self._append_jsonl(self.discoveries_path, ledger_entry)

            if reward >= self.reward_threshold:
                if track == "math" or verify_mode == "lean":
                    self._append_jsonl(
                        self.lean_ready_path,
                        {
                            **ledger_entry,
                            "statement_path": target.get("statement_path", ""),
                            "top_lemmas": target.get("top_lemmas", []),
                        },
                    )
                else:
                    self._append_jsonl(
                        self.physics_ready_path,
                        {
                            **ledger_entry,
                            "verify": verify_mode,
                            "claim_scaffold": ver.get("claim_scaffold"),
                        },
                    )

            if best_ttt_candidate is None or reward > best_ttt_candidate[1]:
                best_ttt_candidate = (raw_dsl, reward, zone)

            if dry_run_candidates is None and reward >= self.reward_threshold:
                try:
                    self.client.ttt_update(
                        problem_id=pid,
                        track=track,
                        prompt=prompt,
                        raw_decoded_dsl=raw_dsl,
                        reward=reward,
                        zone=zone,
                        model=routed_model,
                    )
                except Exception:
                    pass

            outcomes.append(ledger_entry)

        if dry_run_candidates is None and best_ttt_candidate is not None and 0.25 <= best_ttt_candidate[1] < self.reward_threshold:
            try:
                self.client.ttt_update(
                    problem_id=pid,
                    track=track,
                    prompt=prompt,
                    raw_decoded_dsl=best_ttt_candidate[0],
                    reward=best_ttt_candidate[1],
                    zone=best_ttt_candidate[2],
                    model=routed_model,
                )
            except Exception:
                pass

        return outcomes

    def sample_batch(self, batch_size: int) -> List[Tuple[str, Dict[str, Any]]]:
        batch: List[Tuple[str, Dict[str, Any]]] = []
        for _ in range(batch_size):
            use_math = (self.rng.random() < self.math_ratio and len(self.math_targets) > 0) or len(self.physics_targets) == 0
            if use_math and self.math_targets:
                batch.append(("math", self.rng.choice(self.math_targets)))
            elif self.physics_targets:
                batch.append(("physics", self.rng.choice(self.physics_targets)))
        return batch

    def run_cycles(self, cycles: int = 1, batch_size: int = 10) -> Dict[str, Any]:
        if not self.math_targets and not self.physics_targets:
            raise RuntimeError("No targets loaded; run full_problem_selector.py first.")

        # Check server connectivity
        models_info = self.client.list_models()
        total_processed = 0
        total_promoted = 0

        for _ in range(cycles):
            batch = self.sample_batch(batch_size)
            with ThreadPoolExecutor(max_workers=self.workers) as ex:
                futs = [ex.submit(self.process_one_task, trk, tgt) for trk, tgt in batch]
                for fut in futs:
                    res_list = fut.result()
                    total_processed += len(res_list)
                    total_promoted += sum(1 for r in res_list if r["reward"] >= self.reward_threshold)

        return {
            "server_models": models_info,
            "cycles": cycles,
            "total_processed": total_processed,
            "total_promoted": total_promoted,
            "discoveries_ledger": str(self.discoveries_path),
            "ready_for_lean_translation": str(self.lean_ready_path),
            "ready_for_physics_evidence": str(self.physics_ready_path),
        }


def run_offline_smoke(targets_dir: Path, ledger_dir: Path) -> Dict[str, Any]:
    orch = SuperOrchestrator(targets_dir=targets_dir, ledger_dir=ledger_dir, workers=2)
    m_tgt = orch.math_targets[0] if orch.math_targets else {"problem_id": "smoke-math", "domain": "NumberTheory", "statement_preview": "demo"}
    p_tgt = next((t for t in orch.physics_targets if t.get("verify") == "certified"), None) or (
        orch.physics_targets[0] if orch.physics_targets else {"problem_id": "standard-map-no-invariant-circles-above-greene-threshold", "verify": "certified", "fields": ["Nonlinear Dynamics & Chaos"]}
    )

    m_out = orch.process_one_task(
        "math",
        m_tgt,
        dry_run_candidates=[{
            "discovered_by_model": "ArmadaV6-Model-0",
            "raw_decoded_dsl": "<ACT>CUNNINGHAM PRIME=2,5,11,23,47</ACT><ANS>2,5,11,23,47</ANS>",
            "h1_energy": 0.012,
        }],
    )
    p_out = orch.process_one_task(
        "physics",
        p_tgt,
        dry_run_candidates=[{
            "discovered_by_model": "ArmadaV6-Model-2",
            "raw_decoded_dsl": json.dumps({"interval": ["0.9716", "0.9717"]}),
            "h1_energy": 0.008,
        }],
    )
    return {
        "math_smoke": m_out,
        "physics_smoke": p_out,
        "ledgers_exist": {
            "discoveries": orch.discoveries_path.exists(),
            "lean_ready": orch.lean_ready_path.exists(),
            "physics_ready": orch.physics_ready_path.exists(),
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Armada V6 Dual-Track Super Orchestrator")
    ap.add_argument("--server_url", default="http://127.0.0.1:8000")
    ap.add_argument("--targets_dir", default=r"E:\armada_v6\world_harness\targets")
    ap.add_argument("--ledger_dir", default=r"E:\armada_v6\world_harness\ledgers")
    ap.add_argument("--zig_bin", default=None)
    ap.add_argument("--cycles", type=int, default=1)
    ap.add_argument("--batch_size", type=int, default=16)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--math_ratio", type=float, default=0.70)
    ap.add_argument("--reward_threshold", type=float, default=0.75)
    ap.add_argument("--offline_smoke", action="store_true")
    args = ap.parse_args()

    if args.offline_smoke:
        res = run_offline_smoke(Path(args.targets_dir), Path(args.ledger_dir))
    else:
        orch = SuperOrchestrator(
            server_url=args.server_url,
            targets_dir=args.targets_dir,
            ledger_dir=args.ledger_dir,
            zig_bin=args.zig_bin,
            reward_threshold=args.reward_threshold,
            workers=args.workers,
            math_ratio=args.math_ratio,
        )
        res = orch.run_cycles(cycles=args.cycles, batch_size=args.batch_size)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
