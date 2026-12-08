"""Comprehensive Benchmark & Parity Verification Suite for Armada-vLLM Serving.

Tests and measures on GPU (RTX 3060 / 40-48GB class):
  1. PagedRecurrentStatePool.fork_slot parity (>=95% argmax agreement vs eager forward across chunk=16 boundary).
  2. BucketedCUDAGraphRunner + ArmadaVLLMEngine throughput (tok/s & VRAM MB) across B = 1, 8, 32, 64, 128.
  3. 5-Model co-resident fleet + ArmadaV6SwarmBus consensus_decode + ContinuousBatchScheduler.
  4. Live online_ttt_rl_step (BondCoreTTT + CISPO + 4-Zone Nullspace + MultiverseGrad) without restart.
  5. FastAPI TestClient roundtrip for OpenAI/vLLM + Armada endpoints.
  6. vllm_armada_plugin (ArmadaV6ForCausalLM + ArmadaV6StateCache) parity & weight loading.
"""

from __future__ import annotations

import gc
from pathlib import Path
import sys
import time
from typing import Dict, List

from fastapi.testclient import TestClient
import torch
import torch.nn.functional as F

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from core import ArmadaV6Config, ArmadaV6Model, RiemannianAdamW  # noqa: E402
from serving.armada_vllm import (  # noqa: E402
    ArmadaVLLMEngine,
    BucketedCUDAGraphRunner,
    PagedRecurrentStatePool,
    ScheduledRequest,
    create_app,
)
from serving.vllm_armada_plugin import (  # noqa: E402
    ArmadaV6ForCausalLM,
    ArmadaV6StateCache,
    VLLM_AVAILABLE,
)


def _train_briefly(model: ArmadaV6Model, steps: int = 8, k_loops: int = 6) -> None:
    opt = RiemannianAdamW(model.parameters(), lr=6e-4)
    model.train()
    for _ in range(steps):
        xt = torch.randint(4, 120, (8, 32), device="cuda")
        opt.zero_grad()
        lg = model(xt, k_loops=k_loops, return_aux=False)
        F.cross_entropy(lg[:, :-1].float().reshape(-1, lg.shape[-1]), xt[:, 1:].reshape(-1)).backward()
        opt.step()
    model.eval()


def test_1_fork_slot_and_bucketed_parity() -> None:
    torch.manual_seed(42)
    cfg = ArmadaV6Config(k_loops_train=6, k_loops_max=16)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    _train_briefly(model, steps=8, k_loops=6)

    pool = PagedRecurrentStatePool(model, max_slots=32, k_loops=6)
    runner = BucketedCUDAGraphRunner(model, pool, buckets=(1, 4, 8, 16, 32))
    captured = runner.warmup((1, 16))
    assert 16 in captured, f"Failed to capture bucket 16: {captured}"

    prompt = torch.randint(4, 120, (1, 24), device="cuda")
    src_slot = pool.alloc_slot()
    dst_slots = pool.alloc_slots(16)

    with torch.no_grad():
        lg_src, _ = runner.prefill_slots(prompt, [src_slot])
        pool.fork_slot(src_slot, dst_slots)
        pool.free_slot(src_slot)

        eager_0 = model(prompt, k_loops=6)[:, -1, :]
        assert bool((lg_src[0].argmax(-1) == eager_0[0].argmax(-1)).item()), "Prefill argmax mismatch vs eager!"

        cur = prompt.expand(16, -1)
        nxt = lg_src.expand(16, -1).argmax(dim=-1)
        agrees: List[float] = []
        max_diffs: List[float] = []
        min_cos = 1.0

        for step_i in range(12):
            g_step = runner.step_slots(dst_slots, nxt, keep_resident=True)
            cur = torch.cat([cur, nxt.unsqueeze(-1)], dim=1)
            eager_step = model(cur, k_loops=6)[:, -1, :]
            agree = float((g_step.argmax(-1) == eager_step.argmax(-1)).float().mean().item())
            diff = float((g_step.float() - eager_step.float()).abs().max().item())
            cos = float(F.cosine_similarity(g_step.float(), eager_step.float(), dim=-1).mean().item())
            agrees.append(agree)
            max_diffs.append(diff)
            min_cos = min(min_cos, cos)
            assert torch.isfinite(g_step).all().item() and diff < 0.08 and cos > 0.995, (
                f"fork_slot parity drift at step {step_i} (T={cur.shape[1]}): agree={agree}, diff={diff:.4f}, cos={cos:.5f}"
            )
            nxt = g_step.argmax(-1)
        runner.flush_all()

    mean_agree = sum(agrees) / len(agrees)
    assert mean_agree >= 0.95, f"fork_slot mean_agree {mean_agree*100:.1f}% < 95%"
    pool.free_slots(dst_slots)
    print(
        f"[PASS] fork_slot Parity (T=24..36 across chunk=16): mean_agree={mean_agree*100:.1f}% "
        f"| max_diff={max(max_diffs):.4f} | min_cos={min_cos:.5f} | slot={pool.memory_stats()['mb_per_slot']}MB",
        flush=True,
    )


def test_2_throughput_scaling_b1_to_b128() -> None:
    cfg = ArmadaV6Config(k_loops_train=6, k_loops_max=16)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    _train_briefly(model, steps=4, k_loops=6)

    buckets = (1, 4, 8, 16, 32, 64, 128)
    engine = ArmadaVLLMEngine(
        models={"flagship_150m": model},
        max_slots=132,
        k_loops=6,
        buckets=buckets,
        use_cuda_graph=True,
    )

    prompt = list(range(10, 34))
    stream_counts = (1, 8, 32, 64, 128)
    results: List[Dict[str, float]] = []

    print("[BENCH] Measuring ArmadaVLLMEngine fork_and_decode throughput across B = 1, 8, 32, 64, 128:", flush=True)
    for B in stream_counts:
        # Warmup bucket & CUDA graph capture
        _ = engine.fork_and_decode("flagship_150m", prompt, n_branches=B, max_new_tokens=6, temp=0.8)
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats()
        t0 = time.perf_counter()
        branches = engine.fork_and_decode("flagship_150m", prompt, n_branches=B, max_new_tokens=48, temp=0.8)
        torch.cuda.synchronize()
        dt = time.perf_counter() - t0
        total_toks = sum(len(b["token_ids"]) for b in branches)
        tps = total_toks / max(1e-6, dt)
        vram_mb = torch.cuda.max_memory_allocated() / 1e6
        results.append({"B": B, "toks": total_toks, "ms": dt * 1000.0, "tps": tps, "vram_mb": vram_mb})
        print(
            f"  B={B:3d} | tokens={total_toks:5d} | elapsed={dt*1000:6.1f} ms | "
            f"throughput={tps:8,.1f} tok/s | peak_VRAM={vram_mb:6.1f} MB | "
            f"captured={engine.runners['flagship_150m'].captured_buckets()}",
            flush=True,
        )

    assert results[-1]["tps"] > results[0]["tps"] * 5.0, "Expected strong batch throughput scaling!"


def test_3_five_model_fleet_consensus_scheduler_ttt_and_http() -> None:
    torch.cuda.reset_peak_memory_stats()
    cfg = ArmadaV6Config(k_loops_train=4, k_loops_max=16)
    engine = ArmadaVLLMEngine.create_five_model_fleet(
        cfg=cfg,
        max_slots=16,
        k_loops=4,
        buckets=(1, 4, 8, 16),
        use_cuda_graph=True,
    )
    assert len(engine.models) == 5

    # 1. 5-Model consensus_decode with ArmadaV6SwarmBus
    prompt = [12, 18, 25, 31, 44, 52, 60, 71]
    cons = engine.consensus_decode(prompt, max_new_tokens=16, n_branches_per_model=2, temp=0.5)
    assert cons["top_discovery"] is not None
    assert len(cons["models"]) == 5
    print(
        f"[PASS] 5-Model Consensus | agree={cons['inter_model_token_agreement']:.3f} "
        f"| H1_con={cons['swarm_h1_consensus']:.4f} | H1_adv={cons['swarm_h1_adversarial']:.4f} "
        f"| gap={cons['h1_sheaf_gap']:.4f} | top_dsl={cons['top_discovery']['raw_decoded_dsl']!r}",
        flush=True,
    )

    # 2. ContinuousBatchScheduler with mixed prompt lengths
    reqs = [
        engine.scheduler.enqueue(ScheduledRequest(request_id=f"r{i}", model_name="spec_nt_25m", prompt_ids=list(range(10, 18 + (i % 5))), max_new_tokens=8, temperature=0.0))
        for i in range(6)
    ]
    stepped = engine.scheduler.run_until_empty()
    assert stepped == 6 * 8 and all(r.done and len(r.generated_ids) == 8 for r in reqs)
    print(f"[PASS] ContinuousBatchScheduler stepped {stepped} tokens across mixed-length requests", flush=True)

    # 3. Live online_ttt_rl_step (two zones -> nullspace selectivity + CISPO + MultiverseGrad + BondCoreTTT)
    _ = engine.fork_and_decode("flagship_150m", prompt, n_branches=4, max_new_tokens=8, temp=0.0)
    z0_p = [15, 22, 35, 42, 55, 62]
    z0_t = [70, 75, 80, 85, 90, 95]
    z1_p = [515, 522, 535, 542, 555, 562]
    z1_t = [570, 575, 580, 585, 590, 595]
    _ = engine.online_ttt_rl_step("flagship_150m", z0_p, z0_t, reward=1.0, zone=0, ttt_steps=2, mv_steps=2)
    ttt_res = engine.online_ttt_rl_step(
        "flagship_150m",
        z1_p,
        z1_t,
        reward=1.2,
        zone=1,
        val_prompt_ids=z1_p,
        val_target_ids=z1_t,
        ttt_steps=3,
        mv_steps=2,
    )
    assert ttt_res["bond_cores_active"] is True
    # Confirm captured CUDA Graph still decodes smoothly post-TTT update without restart
    post_ttt = engine.fork_and_decode("flagship_150m", prompt, n_branches=4, max_new_tokens=12, temp=0.0)
    assert len(post_ttt) == 4 and len(post_ttt[0]["token_ids"]) == 12
    print(
        f"[PASS] Online TTT+RL+MV | ttt_loss={ttt_res['ttt_loss']} | pto_loss={ttt_res['pto_cispo_loss']} "
        f"| null_sel={ttt_res['nullspace_selectivity']} | mv_best={ttt_res['mv_best_loss']} "
        f"| active={ttt_res['bond_cores_active']}",
        flush=True,
    )

    # 4. FastAPI TestClient roundtrip across all HTTP endpoints
    app = create_app(engine)
    client = TestClient(app)

    r_health = client.get("/health")
    assert r_health.status_code == 200 and r_health.json()["status"] == "ok"

    r_models = client.get("/v1/models")
    assert r_models.status_code == 200 and len(r_models.json()["data"]) == 5

    r_metrics = client.get("/metrics")
    assert r_metrics.status_code == 200 and "models" in r_metrics.json()

    r_cmpl = client.post(
        "/v1/completions",
        json={"model": "spec_nt_25m", "prompt": "MOD 7 SOLVE:", "max_tokens": 12, "temperature": 0.7, "n": 4},
    )
    assert r_cmpl.status_code == 200 and len(r_cmpl.json()["choices"]) == 4

    r_chat = client.post(
        "/v1/chat/completions",
        json={
            "model": "flagship_150m",
            "messages": [{"role": "user", "content": "PROVE A220949"}],
            "max_tokens": 10,
            "temperature": 0.5,
        },
    )
    assert r_chat.status_code == 200 and len(r_chat.json()["choices"]) == 1

    r_batch = client.post(
        "/v1/armada/generate_batch",
        json={"model": "spec_comb_25m", "prompts": ["A", "BC", "DEFG", "HIJKL"], "max_new_tokens": 10, "temperature": 0.0},
    )
    assert r_batch.status_code == 200 and r_batch.json()["batch_size"] == 4

    r_fork = client.post(
        "/v1/armada/fork_search",
        json={"model": "spec_graph_25m", "prompt_ids": [10, 20, 30, 40], "n_branches": 8, "max_new_tokens": 12},
    )
    assert r_fork.status_code == 200 and len(r_fork.json()["branches"]) == 8

    r_ttt = client.post(
        "/v1/armada/ttt_update",
        json={
            "model": "spec_phys_25m",
            "prompt_ids": [10, 20, 30],
            "target_ids": [40, 50, 60],
            "reward": 1.0,
            "zone": 2,
            "ttt_steps": 2,
            "mv_steps": 2,
        },
    )
    assert r_ttt.status_code == 200 and r_ttt.json()["bond_cores_active"] is True

    r_cons = client.post(
        "/v1/armada/consensus_decode",
        json={"prompt_ids": [10, 20, 30, 40], "max_new_tokens": 8, "n_branches_per_model": 1},
    )
    assert r_cons.status_code == 200 and r_cons.json()["top_discovery"] is not None

    peak_gb = torch.cuda.max_memory_allocated() / 1e9
    print(f"[PASS] FastAPI HTTP Roundtrip (all 9 endpoints) | 5-Model Fleet Peak VRAM={peak_gb:.2f} GB", flush=True)


def test_4_vllm_plugin_wrapper() -> None:
    cfg = ArmadaV6Config(k_loops_train=4, k_loops_max=16)
    vllm_mod = ArmadaV6ForCausalLM(armada_config=cfg, max_slots=16, k_loops=4).cuda().to(torch.bfloat16).eval()
    # Test load_weights with model. prefix
    sd = {f"model.{k}": v.clone() for k, v in vllm_mod.model.state_dict().items()}
    loaded = vllm_mod.load_weights(sd.items())
    assert len(loaded) > 0

    cache: ArmadaV6StateCache = vllm_mod.get_or_create_state_cache(use_cuda_graph=True)
    slots = cache.allocate_slots(2)
    prompt = torch.randint(4, 120, (1, 16), device="cuda")

    with torch.no_grad():
        h_prefill = vllm_mod(prompt, state_slot_ids=[slots[0]])
        lg_prefill = vllm_mod.compute_logits(h_prefill[:, -1:, :]).squeeze(1)
        cache.fork_slot(slots[0], [slots[1]])
        nxt = lg_prefill.argmax(dim=-1, keepdim=True)
        h_step = vllm_mod(nxt, state_slot_ids=[slots[1]])
        lg_step = vllm_mod.compute_logits(h_step).squeeze(1)

        eager_step = vllm_mod.model(torch.cat([prompt, nxt], dim=1), k_loops=4)[:, -1, :]
        cos = float(F.cosine_similarity(lg_step.float(), eager_step.float(), dim=-1).item())
        assert cos > 0.995, f"vLLM plugin step parity drift: cos={cos}"

    cache.free_slot(slots[0])
    cache.free_slot(slots[1])
    print(f"[PASS] vllm_armada_plugin (VLLM_AVAILABLE={VLLM_AVAILABLE}) | loaded={len(loaded)} | step_cos={cos:.5f}", flush=True)


def test_5_heterogeneous_25m_150m_fleet() -> None:
    torch.cuda.reset_peak_memory_stats()
    engine = ArmadaVLLMEngine.create_five_model_fleet(
        heterogeneous=True,
        vocab_size=4096,
        max_slots=8,
        k_loops=2,
        buckets=(1, 4, 8),
        use_cuda_graph=True,
    )
    cons = engine.consensus_decode([1, 15, 22, 35, 42], max_new_tokens=6, n_branches_per_model=1, temp=0.5)
    assert len(cons["models"]) == 5 and cons["top_discovery"] is not None
    peak_gb = torch.cuda.max_memory_allocated() / 1e9
    print(
        f"[PASS] Heterogeneous 4x25M+1x150M SwarmBus | d_models={engine.swarm_bus.d_models} "
        f"| gap={cons['h1_sheaf_gap']:.4f} | Peak VRAM={peak_gb:.2f} GB",
        flush=True,
    )


if __name__ == "__main__":
    assert torch.cuda.is_available(), "CUDA GPU required to benchmark Armada-vLLM"
    print(f"Running Armada-vLLM Benchmark on {torch.cuda.get_device_name(0)}", flush=True)
    for fn in (
        test_1_fork_slot_and_bucketed_parity,
        test_2_throughput_scaling_b1_to_b128,
        test_3_five_model_fleet_consensus_scheduler_ttt_and_http,
        test_4_vllm_plugin_wrapper,
        test_5_heterogeneous_25m_150m_fleet,
    ):
        fn()
        gc.collect()
        torch.cuda.empty_cache()
    print("ALL_ARMADA_VLLM_BENCHMARKS_PASSED", flush=True)
