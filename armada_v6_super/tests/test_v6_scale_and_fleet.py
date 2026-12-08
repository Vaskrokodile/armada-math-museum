"""Verification suite for Armada V6 scaled configs (25M & 150M), Tokenizer V6, Heterogeneous SwarmBus & Fleet Trainer."""

from __future__ import annotations

import gc
import json
from pathlib import Path
import sys
import tempfile
import time

import torch
import torch.nn.functional as F

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from core import (  # noqa: E402
    SPECIAL_TOKENS,
    ArmadaV6CUDAGraphDecoder,
    ArmadaV6Config,
    ArmadaV6Model,
    ArmadaV6SwarmBus,
    ArmadaV6Tokenizer,
    RiemannianAdamW,
    factorize_4d,
)
from train.train_armada_v6_fleet import PackedBF16StreamLoader, main as fleet_main  # noqa: E402


def verify_packed_bf16_loader() -> None:
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        tr = {
            "input_ids": torch.randint(4, 4096, (16, 64), dtype=torch.int32),
            "zones": torch.arange(16, dtype=torch.long) % 4,
            "loss_mask": torch.ones((16, 64), dtype=torch.bfloat16),
        }
        va = torch.randint(4, 4096, (8 * 64,), dtype=torch.int32)
        torch.save(tr, td_p / "train_packed_bf16.pt")
        torch.save(va, td_p / "val_packed_bf16.pt")

        l_tr = PackedBF16StreamLoader(td_p / "train_packed_bf16.pt", seq_len=64, vocab_size=4096, pin_memory=False)
        l_va = PackedBF16StreamLoader(td_p / "val_packed_bf16.pt", seq_len=64, vocab_size=4096, pin_memory=False)
        xb, mb, zb = l_tr.sample_batch(4, device=torch.device("cpu"), zone_id=2)
        vx, vm, vz = l_va.sample_batch(4, device=torch.device("cpu"), zone_id=-1)
        assert xb.shape == (4, 64) and mb is not None and mb.shape == (4, 64) and zb.shape == (4,)
        assert vx.shape == (4, 64) and vm is None and vz.shape == (4,)
        print("[PASS] PackedBF16StreamLoader: verified dict + 1D flat .pt loading & zone sampling")


def verify_factorization_and_tokenizer() -> None:
    for d in (512, 4096, 768, 6144, 1536, 12288, 384, 1024):
        f = factorize_4d(d)
        assert len(f) == 4 and f[0] * f[1] * f[2] * f[3] == d, (d, f)
        print(f"  factorize_4d({d}) = {f}")

    tok = ArmadaV6Tokenizer(vocab_size=4096)
    assert tok.vocab_size <= 4096
    for i, st in enumerate(SPECIAL_TOKENS):
        assert tok.token_id(st) == i, (st, tok.token_id(st))

    sample = (
        "<BOS><PROB> Prove forall n : Nat, (n + 1)^2 >= 0 "
        "<LEAN> theorem t (n : ℕ) : ∀ k ∈ ℝ, ∃ x → x ≥ 0 := by omega "
        "<PHYSICS> H = p^2 / (2*m) + V(q) <WITNESS> k=1 <OBSTRUCTION> H1=0 <H1_CHECK><EOS>"
    )
    ids = tok.encode(sample)
    dec = tok.decode(ids)
    assert dec == sample, f"Roundtrip mismatch: {dec!r} != {sample!r}"

    with tempfile.TemporaryDirectory() as td:
        corpus_file = Path(td) / "corpus.txt"
        corpus_file.write_text(
            (sample + "\n<MATH_WORLD> sum_{i=1}^N cos(theta_i - theta_j)\n<WIKI> Sheaf cohomology\n<PROOF> QED\n") * 40,
            encoding="utf-8",
        )
        t0 = time.perf_counter()
        tok_bpe = ArmadaV6Tokenizer.from_corpus([corpus_file], vocab_size=4096, min_freq=2)
        dt_bpe = time.perf_counter() - t0
        jp = tok_bpe.save(Path(td) / "tok.json")
        tok_loaded = ArmadaV6Tokenizer.load(jp)
        assert tok_loaded.encode(sample) == tok_bpe.encode(sample)
        assert tok_loaded.decode(tok_loaded.encode(sample)) == sample
        print(
            f"[PASS] TokenizerV6: vocab={tok_bpe.vocab_size}, train_bpe={dt_bpe * 1000:.1f}ms, "
            f"tokens_for_sample={len(tok_bpe.encode(sample))}, roundtrip=EXACT"
        )


def verify_specialist_and_flagship() -> None:
    cfg_s = ArmadaV6Config.specialist_25m(vocab_size=4096)
    m_s = ArmadaV6Model(cfg_s).cuda().to(torch.bfloat16)
    pb_s = m_s.parameter_breakdown()
    assert 22_000_000 <= pb_s["total_params"] <= 32_000_000, pb_s
    assert pb_s["effective_param_count"] >= 250_000_000 and pb_s["static_compression_ratio"] >= 10.0, pb_s

    torch.cuda.reset_peak_memory_stats()
    m_s.train()
    opt_s = RiemannianAdamW(m_s.parameters(), lr=2e-4)
    x_s = torch.randint(0, 4096, (2, 64), device="cuda")
    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
        lg_s, ax_s = m_s(x_s, return_aux=True)
        loss_s = F.cross_entropy(lg_s[:, :-1].float().reshape(-1, 4096), x_s[:, 1:].reshape(-1)) + ax_s["aux_loss"].float()
    loss_s.backward()
    opt_s.step()
    vram_s = torch.cuda.max_memory_allocated() / 1e9
    print(
        f"[PASS] Specialist-25M: phys={pb_s['total_params']:,} ({pb_s['total_M']}M), "
        f"eff={pb_s['effective_param_count']:,} ({pb_s['effective_static_M']}M, {pb_s['static_compression_ratio']}x), "
        f"bwd_loss={loss_s.item():.4f}, vram={vram_s:.2f}GB"
    )

    m_s.eval()
    dec_s = ArmadaV6CUDAGraphDecoder(m_s, batch_size=2, k_loops=cfg_s.k_loops_train)
    dec_s.capture()
    with torch.no_grad():
        g0 = dec_s.prefill(x_s[:, :16])
        g1 = dec_s.step(g0.argmax(-1))
    assert torch.isfinite(g1).all()
    print("[PASS] Specialist-25M CUDAGraphDecoder captured & stepped cleanly")

    del m_s, opt_s, dec_s, lg_s, ax_s, loss_s, g0, g1
    gc.collect()
    torch.cuda.empty_cache()

    cfg_f = ArmadaV6Config.flagship_150m(vocab_size=4096)
    m_f = ArmadaV6Model(cfg_f).cuda().to(torch.bfloat16).eval()
    pb_f = m_f.parameter_breakdown()
    assert 135_000_000 <= pb_f["total_params"] <= 165_000_000, pb_f
    assert pb_f["effective_param_count"] >= 1_500_000_000 and pb_f["static_compression_ratio"] >= 10.0, pb_f
    torch.cuda.reset_peak_memory_stats()
    with torch.no_grad(), torch.amp.autocast("cuda", dtype=torch.bfloat16):
        x_f = torch.randint(0, 4096, (2, 64), device="cuda")
        lg_f, ax_f = m_f(x_f, return_aux=True)
    assert torch.isfinite(lg_f).all() and lg_f.shape == (2, 64, 4096)
    vram_f = torch.cuda.max_memory_allocated() / 1e9
    print(
        f"[PASS] Flagship-150M: phys={pb_f['total_params']:,} ({pb_f['total_M']}M), "
        f"eff={pb_f['effective_param_count']:,} ({pb_f['effective_static_B']}B, {pb_f['static_compression_ratio']}x), "
        f"fwd_shape={tuple(lg_f.shape)}, vram={vram_f:.2f}GB"
    )

    del m_f, lg_f, ax_f, x_f
    gc.collect()
    torch.cuda.empty_cache()


def verify_heterogeneous_swarm_bus() -> None:
    torch.cuda.reset_peak_memory_stats()
    fleet_models = [ArmadaV6Model(ArmadaV6Config.specialist_25m(vocab_size=4096)).cuda().to(torch.bfloat16) for _ in range(4)]
    fleet_models.append(ArmadaV6Model(ArmadaV6Config.flagship_150m(vocab_size=4096)).cuda().to(torch.bfloat16))
    bus = ArmadaV6SwarmBus.from_models(fleet_models, bus_dim=128).cuda().to(torch.bfloat16)
    x_b = torch.randint(0, 4096, (2, 32), device="cuda")
    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
        hiddens = [m(x_b, k_loops=2, return_aux=True)[1]["hidden_live"] for m in fleet_models]
        bout = bus(hiddens)
        lg_fb, _ = fleet_models[4](x_b, k_loops=2, return_aux=True, swarm_feedback=bout["feedbacks"][4])
        sw_loss = bout["swarm_h1_consensus"] - 0.05 * bout["swarm_h1_adversarial"] + lg_fb.float().mean() * 0.0
    sw_loss.backward()
    vram_sw = torch.cuda.max_memory_allocated() / 1e9
    print(
        f"[PASS] Heterogeneous 5-Model SwarmBus: dims={bus.d_models} -> bus={bus.bus_dim} -> d_sphs={bus.d_sphs} | "
        f"H1_con={bout['swarm_h1_consensus'].item():.4f}, H1_adv={bout['swarm_h1_adversarial'].item():.4f} | vram={vram_sw:.2f}GB"
    )
    del fleet_models, bus, hiddens, bout, lg_fb, sw_loss, x_b
    gc.collect()
    torch.cuda.empty_cache()


def verify_fleet_trainer_smoke() -> None:
    import shutil
    smoke_dir = Path(r"E:\armada_v6\runs\smoke_verify")
    if smoke_dir.exists():
        shutil.rmtree(smoke_dir)
    fleet_main([
        "--synthetic_smoke",
        "--out_dir", str(smoke_dir),
        "--seq_len", "32",
        "--batch_size", "2",
        "--grad_accum", "1",
        "--steps", "1",
        "--k_loops_train", "2",
        "--eval_interval", "1",
        "--eval_batches", "1",
        "--native_interval", "0",
        "--nullspace_interval", "1",
        "--pto_interval", "1",
        "--mv_interval", "0",
        "--swarm_interval", "1",
        "--swarm_batch_size", "2",
        "--swarm_seq_len", "32",
        "--save_interval", "1",
    ])
    manifest = json.loads((smoke_dir / "fleet_manifest.json").read_text(encoding="utf-8"))
    assert len(manifest["fleet"]) == 5
    telemetry_lines = (smoke_dir / "fleet_telemetry.jsonl").read_text(encoding="utf-8").strip().splitlines()
    assert len(telemetry_lines) >= 6
    print(
        f"[PASS] Fleet Trainer Smoke (5-Model Heterogeneous + SwarmBus + Nullspace + PTO): "
        f"models={list(manifest['fleet'].keys())}, "
        f"total_phys={manifest['total_physical_params'] / 1e6:.2f}M, "
        f"total_eff={manifest['total_effective_params'] / 1e9:.3f}B, "
        f"telemetry_rows={len(telemetry_lines)}"
    )

    # Free 5-model VRAM before running 6-format + Multiverse verification on spec_nt_25m
    gc.collect()
    torch.cuda.empty_cache()

    smoke_6fmt_dir = Path(r"E:\armada_v6\runs\smoke_6fmt")
    if smoke_6fmt_dir.exists():
        shutil.rmtree(smoke_6fmt_dir)
    fleet_main([
        "--synthetic_smoke",
        "--models", "spec_nt_25m",
        "--out_dir", str(smoke_6fmt_dir),
        "--seq_len", "32",
        "--batch_size", "2",
        "--grad_accum", "1",
        "--steps", "1",
        "--k_loops_train", "2",
        "--eval_interval", "1",
        "--eval_batches", "1",
        "--native_interval", "1",
        "--nullspace_interval", "1",
        "--pto_interval", "1",
        "--mv_interval", "1",
        "--swarm_interval", "0",
        "--save_interval", "1",
    ])
    rows = [json.loads(l) for l in (smoke_6fmt_dir / "fleet_telemetry.jsonl").read_text(encoding="utf-8").strip().splitlines()]
    assert rows[-1]["6fmt"] is not None and rows[-1]["null_sel"] > 1.2, rows[-1]
    print(f"[PASS] Fleet Trainer 6-Format + Multiverse + Nullspace(sel={rows[-1]['null_sel']}): 6fmt={rows[-1]['6fmt']}")


if __name__ == "__main__":
    verify_packed_bf16_loader()
    verify_factorization_and_tokenizer()
    verify_specialist_and_flagship()
    verify_heterogeneous_swarm_bus()
    verify_fleet_trainer_smoke()
    print("ALL_V6_SCALE_AND_FLEET_CHECKS_PASSED", flush=True)
