"""Decode Armada V6 (spec_comb_25m) pure-math guidance for W5-B:
1. kagome-heisenberg-ground-state-energy
2. square-lattice-heisenberg-ground-state-energy

Saves to /workspace/runs/wave5_supreme/physics_ready/w5b_armada_guidance.json
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path
import torch

_ARMADA_ROOT = Path("/workspace/armada_v6_super")
if str(_ARMADA_ROOT) not in sys.path:
    sys.path.insert(0, str(_ARMADA_ROOT))

from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model
from serving.armada_vllm import BucketedCUDAGraphRunner, PagedRecurrentStatePool
from pure_math_sprint.pure_math_dsl import PureMathDSLTokenizer
from pure_math_sprint.weight_space_programming import program_model_weight_space

CKPT_PATH = Path("/workspace/runs/pure_math_sprint/checkpoints/stage_a_fleet.pt")
OUT_PATH = Path("/workspace/runs/wave5_supreme/physics_ready/w5b_armada_guidance.json")


def get_gpu_vram_used_gb() -> float:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
            text=True,
        ).strip().splitlines()[0]
        return float(out) / 1024.0
    except Exception:
        return 999.0


def main():
    t0 = time.perf_counter()
    torch.set_num_threads(16)
    vram_gb = get_gpu_vram_used_gb()
    use_gpu = torch.cuda.is_available() and (vram_gb <= 36.0)
    device = torch.device("cuda" if use_gpu else "cpu")
    dtype = torch.bfloat16 if use_gpu else torch.float32
    print(f"GPU VRAM used: {vram_gb:.2f} GB -> using {device} ({dtype})", flush=True)

    tok = PureMathDSLTokenizer()
    cfg = ArmadaV6Config.specialist_25m(name="spec_comb_25m", vocab_size=tok.vocab_size)
    model = ArmadaV6Model(cfg).to(device=device, dtype=dtype)
    saved = torch.load(CKPT_PATH, map_location="cpu", weights_only=False)
    model.load_state_dict(saved["spec_comb_25m"], strict=False)
    model.eval()

    pool = PagedRecurrentStatePool(model, max_slots=16, k_loops=2, device=device, dtype=dtype)
    runner = BucketedCUDAGraphRunner(model, pool, buckets=(1, 4, 8), use_cuda_graph=use_gpu)

    targets = [
        {
            "problem_id": "kagome-heisenberg-ground-state-energy",
            "goal": "<GOAL> KAGOME_SPIN_HALF_DUAL_LOWER_BOUND target_a=-0.454976 david_star_12_D6_translation_SOS </GOAL>",
            "harmonics": (12, 6, 3, 2, 1),
        },
        {
            "problem_id": "square-lattice-heisenberg-ground-state-energy",
            "goal": "<GOAL> SQUARE_SPIN_HALF_DUAL_LOWER_BOUND target_a=-0.68 multicluster_D4_translation_SOS </GOAL>",
            "harmonics": (12, 10, 8, 4, 2, 1),
        },
    ]

    guidance = {
        "discovered_by_model": f"spec_comb_25m (Armada V6 {device.type.upper()} decode)",
        "checkpoint": str(CKPT_PATH),
        "vram_used_gb_at_start": round(vram_gb, 2),
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "targets": {},
    }

    for tgt in targets:
        pid = tgt["problem_id"]
        goal_str = tgt["goal"]
        goal_ids = tok.encode(goal_str, add_bos=True, add_eos=False)
        program_model_weight_space(
            model,
            problem_id=pid,
            domain_tag="COMB",
            harmonics=tgt["harmonics"],
            goal_token_ids=goal_ids,
            strength=0.015,
        )
        pt = torch.tensor([goal_ids], dtype=torch.long, device=device)
        src = pool.alloc_slot()
        decoded = []
        with torch.inference_mode():
            logits_src, _ = runner.prefill_slots(pt, [src])
            dst = pool.alloc_slots(2)
            try:
                pool.fork_slot(src, dst)
                gen_ids, _ = runner.decode_slots(
                    dst,
                    logits_src.expand(2, -1).clone(),
                    max_new_tokens=16,
                    temperature=0.8,
                    top_p=0.95,
                    eos_id=tok.eos_id,
                )
                for row in gen_ids.tolist():
                    decoded.append({"temp": 0.8, "raw_decoded_dsl": tok.decode(row)})
            finally:
                pool.free_slots(dst)
        pool.free_slots([src])
        guidance["targets"][pid] = {
            "goal": goal_str,
            "harmonics": list(tgt["harmonics"]),
            "decoded_proposals": decoded,
        }
        print(f"[{pid}] decoded {len(decoded)} proposals in {time.perf_counter()-t0:.1f}s: {decoded}", flush=True)

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(guidance, indent=2), encoding="utf-8")
    print(f"Saved {OUT_PATH} in {time.perf_counter()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
