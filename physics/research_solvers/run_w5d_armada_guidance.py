import json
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
OUT_PATH = Path("/workspace/runs/wave5_supreme/physics_ready/w5d_armada_guidance.json")

def main():
    t0 = time.time()
    torch.set_num_threads(16); device = torch.device("cpu")
    dtype = torch.float32
    tok = PureMathDSLTokenizer()
    cfg = ArmadaV6Config.specialist_25m(name="spec_comb_25m", vocab_size=tok.vocab_size)
    model = ArmadaV6Model(cfg).to(device=device, dtype=dtype)
    saved = torch.load(CKPT_PATH, map_location="cpu", weights_only=False)
    model.load_state_dict(saved["spec_comb_25m"], strict=False)
    model.eval()

    targets = [
        {
            "problem_id": "diamond-lattice-ice-residual-entropy",
            "goal": "<GOAL> DIAMOND_ICE_ENTROPY_UPPER_BOUND target_w=1.525 transfer_matrix_finner_collatz_wielandt </GOAL>",
            "harmonics": (4, 6, 8, 12, 16, 2),
        },
        {
            "problem_id": "polycube-growth-constant-cubic-lattice-animals",
            "goal": "<GOAL> POLYCUBE_LAMBDA3_UPPER_BOUND target_l3=9.25 dfs_sibling_blocking_oh_symmetry_supersolution </GOAL>",
            "harmonics": (6, 48, 2, 3, 9, 8),
        },
        {
            "problem_id": "cubic-lattice-dimer-constant",
            "goal": "<GOAL> CUBIC_DIMER_CONSTANT_BOUND target_l3_hi=0.4519 target_l3_lo=0.4415 diagonal_transfer_2lift </GOAL>",
            "harmonics": (6, 4, 8, 16, 2, 3),
        },
    ]

    pool = PagedRecurrentStatePool(model, max_slots=16, k_loops=2, device=device, dtype=dtype)
    runner = BucketedCUDAGraphRunner(model, pool, buckets=(1, 4, 8), use_cuda_graph=False)

    guidance = {
        "discovered_by_model": "spec_comb_25m (Armada V6 CPU decode)",
        "checkpoint": str(CKPT_PATH),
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
            for temp, cnt in [(0.7, 2)]:
                dst = pool.alloc_slots(cnt)
                try:
                    pool.fork_slot(src, dst)
                    gen_ids, _ = runner.decode_slots(
                        dst,
                        logits_src.expand(cnt, -1).clone(),
                        max_new_tokens=12,
                        temperature=temp,
                        top_p=0.95,
                        eos_id=tok.eos_id,
                    )
                    for row in gen_ids.tolist():
                        decoded.append({"temp": temp, "raw_decoded_dsl": tok.decode(row)})
                finally:
                    pool.free_slots(dst)
        pool.free_slots([src])
        guidance["targets"][pid] = {
            "goal": goal_str,
            "harmonics": list(tgt["harmonics"]),
            "decoded_proposals": decoded,
        }
        print(f"[{pid}] decoded {len(decoded)} proposals in {time.time()-t0:.1f}s", flush=True)

    OUT_PATH.write_text(json.dumps(guidance, indent=2), encoding="utf-8")
    print(f"Saved {OUT_PATH} ({OUT_PATH.stat().st_size} bytes) in {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
