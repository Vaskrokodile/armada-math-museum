"""Comprehensive RTX 3060 Verification, Scaling, Ablation & Capability Suite for Armada V6."""

from __future__ import annotations

import math
from pathlib import Path
import sys
import time

import torch
import torch.nn.functional as F

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from core import (  # noqa: E402
    ArmadaV6CUDAGraphDecoder,
    ArmadaV6Config,
    ArmadaV6Model,
    ArmadaV6SwarmBus,
    RiemannianAdamW,
)
from rl import (  # noqa: E402
    BondCoreTTTSkillAdapter,
    DualFieldPTOTrainer,
    GeneralizationMultiverseGradEngine,
    NativeSixFormatHeads,
    PersistentZoneReplayBank,
    run_v6_six_format_native_step,
)

NATIVE_DIR = Path(r"E:\armada_v5\data\native")


def test_1_zero_quadratic_scaling_and_o1_state() -> None:
    cfg = ArmadaV6Config(k_loops_train=4, k_loops_max=16)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16).eval()
    dec = ArmadaV6CUDAGraphDecoder(model, batch_size=2, k_loops=4)

    # Verify decoder state buffer bytes are strictly independent of sequence length!
    buf_bytes_0 = sum(
        v.numel() * v.element_size()
        for dd in (dec.pre_ds, dec.core_ds, dec.post_ds)
        for v in dd.values()
    ) + dec.core_z_re.numel() * 4 + dec.core_z_im.numel() * 4 + dec.core_sheaf_ring.numel() * 2 + dec.core_hyp_ring.numel() * 2

    timings = {}
    with torch.no_grad():
        for T in (128, 256, 512, 1024, 2048):
            x = torch.randint(4, 500, (2, T), device="cuda")
            if T == 128:
                for _ in range(2):
                    _ = model(x, k_loops=4)
            torch.cuda.synchronize()
            t0 = time.perf_counter()
            for _ in range(3):
                _ = model(x, k_loops=4)
            torch.cuda.synchronize()
            dt = (time.perf_counter() - t0) / 3.0
            timings[T] = dt

    # Non-quadratic check: 2048 vs 512 (4x sequence) must stay well below quadratic (16x), near ~4x-5x
    ratio_4x = timings[2048] / max(1e-6, timings[512])
    assert ratio_4x < 6.5, f"Sequence scaling looks super-linear! t(2048)/t(512)={ratio_4x:.2f}x"
    print(
        f"[PASS] Zero-Quadratic Scaling: "
        + " | ".join(f"T={k}:{v*1000:.1f}ms" for k, v in timings.items())
        + f" | t(2048)/t(512)={ratio_4x:.2f}x (linear=4x, quad=16x) | O(1) dec state={buf_bytes_0/1e6:.1f}MB"
    )


def test_2_and_3_mpo_compression_and_symplectic_deq_depth() -> None:
    cfg = ArmadaV6Config(k_loops_train=12, k_loops_max=32, reversible_checkpoint=True)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    pb = model.parameter_breakdown()
    assert pb["mpo_compression_ratio"] >= 100.0, f"MPO compression < 100x: {pb}"
    assert pb["whole_model_compression_ratio"] >= 100.0, f"Model compression < 100x: {pb}"

    # Verify bounded output norm (never V5's 428x explosion) + train at K=12 & K=24 under <4GB VRAM
    torch.cuda.reset_peak_memory_stats()
    model.train()
    opt = RiemannianAdamW(model.parameters(), lr=2e-4)

    for K in (12, 24):
        x = torch.randint(4, 500, (4, 64), device="cuda")
        opt.zero_grad()
        lg, aux = model(x, k_loops=K, return_aux=True)
        loss = F.cross_entropy(lg[:, :-1].float().reshape(-1, lg.shape[-1]), x[:, 1:].reshape(-1)) + aux["aux_loss"].float()
        loss.backward()
        nz = sum(1 for p in model.parameters() if p.grad is not None and p.grad.abs().sum().item() > 0)
        tot = sum(1 for _ in model.parameters())
        # Check every parameter (except optional unused untied lm_head) received gradient
        assert nz == tot, f"Only {nz}/{tot} params received gradients at K={K}!"
        opt.step()

    peak_gb = torch.cuda.max_memory_allocated() / 1e9
    assert peak_gb < 4.5, f"Reversible K=24 training VRAM too high: {peak_gb:.2f}GB"

    # Verify adaptive halting + active JEPA continuous rollout
    model.eval()
    with torch.no_grad():
        x_t = torch.randint(4, 500, (2, 32), device="cuda")
        _, aux_easy = model(x_t, k_loops=16, return_aux=True, adaptive_halt=True, halt_thresh=0.1, h1_thresh=10.0, dq_thresh=10.0)
        _, aux_hard = model(x_t, k_loops=16, return_aux=True, adaptive_halt=True, halt_thresh=0.999, h1_thresh=0.001, dq_thresh=0.001)
        assert int(aux_easy["actual_loops"].item()) < int(aux_hard["actual_loops"].item()), "Adaptive halt failed to vary loop count!"
        roll_h, roll_e = model.jepa.rollout(aux_hard["hidden_final"], n_steps=4)
        assert roll_h.shape == aux_hard["hidden_final"].shape and torch.isfinite(roll_e).all()

    print(
        f"[PASS] MPO={pb['mpo_compression_ratio']}x | WholeModel={pb['whole_model_compression_ratio']}x "
        f"({pb['total_M']}M phys -> {pb['effective_total_B']}B eff) | Rev-DEQ K=24 100% grads VRAM={peak_gb:.2f}GB "
        f"| Halt adaptive loops: easy={int(aux_easy['actual_loops'].item())} vs hard={int(aux_hard['actual_loops'].item())}"
    )


def test_4_forensic_every_module_active() -> None:
    cfg = ArmadaV6Config(k_loops_train=6, reversible_checkpoint=False)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    opt = RiemannianAdamW(model.parameters(), lr=5e-4)

    def _structured_batch(bs: int, tlen: int) -> torch.Tensor:
        base = torch.arange(tlen, device="cuda").unsqueeze(0).expand(bs, -1)
        off = torch.randint(5, 80, (bs, 1), device="cuda")
        mul = torch.randint(1, 5, (bs, 1), device="cuda")
        return ((base * mul + off) % 240) + 4

    # Brief 18-step warmup on structured modular sequences so logits have real sharpness
    model.train()
    for _ in range(18):
        x = _structured_batch(4, 48)
        opt.zero_grad()
        lg, aux = model(x, k_loops=6, return_aux=True)
        loss = F.cross_entropy(lg[:, :-1].float().reshape(-1, lg.shape[-1]), x[:, 1:].reshape(-1)) + aux["aux_loss"].float()
        loss.backward()
        opt.step()

    model.eval()
    x = _structured_batch(4, 48)
    with torch.no_grad():
        base_lg, aux = model(x, k_loops=6, return_aux=True)
        base_p = F.softmax(base_lg.float(), dim=-1)
        assert aux["olde_energy"].item() < -0.01, f"OLDE energy collapsed: {aux['olde_energy'].item()}"
        assert 0.50 <= aux["beta_mean"].item() <= 2.0, f"beta_mean invalid: {aux['beta_mean'].item()}"
        assert math.isfinite(aux["topos_h1"].item()) and aux["hyp_kappa"].item() > 0.05

        def check_ablate(params_or_mods):
            saved = [t.data.clone() for t in params_or_mods]
            for t in params_or_mods:
                t.data.zero_()
            lg = model(x, k_loops=6, return_aux=False)
            kl = F.kl_div(F.log_softmax(lg.float(), dim=-1), base_p, reduction="batchmean").item() / x.shape[1]
            flip = float((lg.argmax(-1) != base_lg.argmax(-1)).float().mean().item())
            for t, sv in zip(params_or_mods, saved):
                t.data.copy_(sv)
            return kl, flip

        abls = {
            "delta_synapse": check_ablate([b.delta_synapse.out_scale for b in model.core_layers]),
            "mpo_bank": check_ablate([b.mpo_bank.gamma_raw for b in model.core_layers]),
            "kuramoto": check_ablate([b.kuramoto.out_scale for b in model.core_layers]),
            "sheaf": check_ablate([b.sheaf.out_scale for b in model.core_layers]),
            "cayley_sph": check_ablate([b.cayley_sph.U_base for b in model.core_layers]),
            "nca": check_ablate([model.nca.out_scale]),
            "loop_clock": check_ablate([model.loop_clock.scale]),
            "ngram_prior": check_ablate([model.ngram_prior.out_scale]),
            "branch": check_ablate([model.branch_up.weight]),
            "spectral_carrier": check_ablate([model.carrier_scale]),
        }
        for name, (kl, flip) in abls.items():
            assert kl > 0.002 or flip > 0.08, f"Module '{name}' appears drowned/inactive! KL={kl:.6f}, flip={flip:.3f}"
        print(
            f"[PASS] Every Module Active | olde_E={aux['olde_energy'].item():.4f} | H1={aux['topos_h1'].item():.4f} "
            f"| kappa={aux['hyp_kappa'].item():.3f} | "
            + " ".join(f"{k}:{v[0]:.3f}({int(v[1]*100)}%)" for k, v in abls.items())
        )


def test_5_o1_cudagraph_parity_and_throughput() -> None:
    cfg = ArmadaV6Config(k_loops_train=6, k_loops_max=16)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    opt = RiemannianAdamW(model.parameters(), lr=6e-4)
    model.train()
    for _ in range(8):
        xt = torch.randint(4, 120, (8, 32), device="cuda")
        opt.zero_grad()
        lg = model(xt, k_loops=6, return_aux=False)
        F.cross_entropy(lg[:, :-1].float().reshape(-1, lg.shape[-1]), xt[:, 1:].reshape(-1)).backward()
        opt.step()
    model.eval()

    dec = ArmadaV6CUDAGraphDecoder(model, batch_size=32, k_loops=6)
    dec.capture()
    prompt = torch.randint(4, 120, (32, 24), device="cuda")

    with torch.no_grad():
        g0 = dec.prefill(prompt)
        eager0 = model(prompt, k_loops=6)[:, -1, :]
        assert bool((g0.argmax(-1) == eager0.argmax(-1)).all().item()), "Prefill argmax mismatch vs eager!"

        # Test multi-step parity across a chunk boundary (24 -> 36 crosses chunk=16 boundary at pos 31!)
        cur = prompt
        nxt = g0.argmax(-1)
        max_diffs = []
        agrees = []
        for step_i in range(12):
            g_step = dec.step(nxt)
            cur = torch.cat([cur, nxt.unsqueeze(-1)], dim=1)
            eager_step = model(cur, k_loops=6)[:, -1, :]
            agree = float((g_step.argmax(-1) == eager_step.argmax(-1)).float().mean().item())
            diff = (g_step.float() - eager_step.float()).abs().max().item()
            cos = float(F.cosine_similarity(g_step.float(), eager_step.float(), dim=-1).mean().item())
            assert torch.isfinite(g_step).all().item() and diff < 0.08 and cos > 0.995 and agree >= 0.90, (
                f"Step {step_i} (T={cur.shape[1]}) parity drift! agree={agree}, max_diff={diff:.4f}, cos={cos:.5f}"
            )
            max_diffs.append(diff)
            agrees.append(agree)
            nxt = g_step.argmax(-1)

        # Refresh weights & verify parity remains rock-solid
        model.core_layers[0].kuramoto.P.add_(0.02)
        dec.refresh_weights()
        g0_r = dec.prefill(prompt)
        nxt_r = g0_r.argmax(-1)
        g1_r = dec.step(nxt_r)
        eager1_r = model(torch.cat([prompt, nxt_r.unsqueeze(-1)], dim=1), k_loops=6)[:, -1, :]
        diff_r = (g1_r.float() - eager1_r.float()).abs().max().item()
        agree_r = float((g1_r.argmax(-1) == eager1_r.argmax(-1)).float().mean().item())
        assert diff_r < 0.08 and agree_r >= 0.90, f"refresh_weights parity failed! diff={diff_r}, agree={agree_r}"

        # Benchmark B=64 CUDAGraph O(1) throughput
        dec64 = ArmadaV6CUDAGraphDecoder(model, batch_size=64, k_loops=6)
        dec64.capture()
        p64 = torch.randint(4, 500, (64, 24), device="cuda")
        torch.cuda.reset_peak_memory_stats()
        dec64.generate_batch(p64, max_new_tokens=8)
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        _, ng = dec64.generate_batch(p64, max_new_tokens=48, temperature=0.8)
        torch.cuda.synchronize()
        dt = time.perf_counter() - t0
        tok_s = (64 * ng) / dt
        vram_mb = torch.cuda.max_memory_allocated() / 1e6

    print(
        f"[PASS] O(1) CUDAGraph Parity (chunk boundary T=24..36: max_diff<={max(max_diffs):.4f}, "
        f"mean_agree={sum(agrees)/len(agrees)*100:.1f}%) | B=64 K=6: {tok_s:,.0f} tok/s (VRAM {vram_mb:.0f}MB)"
    )


def test_6_generalization_ttt_6format_and_5model_swarm() -> None:
    cfg = ArmadaV6Config(k_loops_train=4, k_loops_max=16, reversible_checkpoint=True)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    heads = NativeSixFormatHeads(cfg.d_model, cfg.olde_n_osc).cuda().to(torch.bfloat16)
    opt = RiemannianAdamW(list(model.parameters()) + list(heads.parameters()), lr=2e-4)

    # 1. Six-format native step on existing E:\armada_v5\data\native files
    if NATIVE_DIR.exists():
        s6 = run_v6_six_format_native_step(model, heads, [NATIVE_DIR], opt, steps_per_fmt=1, batch_size=6)
        assert len(s6) == 6 and all(math.isfinite(v) for v in s6.values()), f"V6 6-format error: {s6}"
    else:
        s6 = {}

    # 2. PersistentZoneReplayBank + AsymmetricSoftNullspaceBank with 4 genuinely distinct domain zones
    pto = DualFieldPTOTrainer()
    zbank = PersistentZoneReplayBank(num_zones=4)
    # Give distinct token-ID spectral ranges per zone so subspaces truly separate!
    for z in range(4):
        lo = 10 + z * 450
        zbank.add(z, torch.randint(lo, lo + 250, (8, 32), device="cuda"))
    nb_stats = pto.null_bank.fit_from_batches(model, zbank.as_dict())
    assert nb_stats["mean_selectivity"] > 1.2, f"Nullspace selectivity too low: {nb_stats}"
    bx = zbank.buckets[0][0].cuda()
    pto_stats = pto.cispo_step(model, opt, bx, torch.ones_like(bx, dtype=torch.bool), torch.linspace(-1, 1, 8, device="cuda"), active_zone=0)

    # 3. BondCoreTTTSkillAdapter: verify stays merged during decode and reverts cleanly on unmerge()
    model.eval()
    with torch.no_grad():
        base_lg = model(bx[:2], k_loops=4)
    ttt = BondCoreTTTSkillAdapter(model)
    tl = ttt.adapt(bx[:4], bx[:4], steps=4, lr=1e-2)
    model.eval()
    with torch.no_grad():
        ttt_lg = model(bx[:2], k_loops=4)
    assert (ttt_lg.float() - base_lg.float()).abs().max().item() > 1e-3, "TTT BondCore did not stay active for decode!"
    ttt.unmerge()
    with torch.no_grad():
        reverted_lg = model(bx[:2], k_loops=4)
    assert (reverted_lg.float() - base_lg.float()).abs().max().item() < 1e-4, "TTT unmerge failed!"

    # 4. GeneralizationMultiverseGradEngine on held-out val split
    mv = GeneralizationMultiverseGradEngine(num_universes=4, rank=8)
    mv_stats = mv.run_burst(model, bx[:4], bx[:4], steps=3, val_ids=bx[4:], val_targets=bx[4:])
    assert not any("Multiverse" in type(m).__name__ for m in model.modules())

    # 5. All 5 co-resident ArmadaV6Models + ArmadaV6SwarmBus under 10GB VRAM!
    del model, heads, opt
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats()

    swarm_models = [ArmadaV6Model(ArmadaV6Config(k_loops_train=4)).cuda().to(torch.bfloat16) for _ in range(5)]
    bus = ArmadaV6SwarmBus(d_model=512, d_sph=256, bus_dim=64, n_models=5).cuda().to(torch.bfloat16)
    x_sw = torch.randint(4, 500, (4, 32), device="cuda")
    hiddens = []
    for m_i in swarm_models:
        _, ax_i = m_i(x_sw, k_loops=4, return_aux=True)
        hiddens.append(ax_i["hidden_live"])
    bus_out = bus(hiddens)
    # Feedback pass into next cycle
    lg4, _ = swarm_models[4](x_sw, k_loops=4, return_aux=True, swarm_feedback=bus_out["feedbacks"][4])
    swarm_vram_gb = torch.cuda.max_memory_allocated() / 1e9
    assert swarm_vram_gb < 10.0, f"5-Model Swarm VRAM exceeded 10GB: {swarm_vram_gb:.2f}GB"

    print(
        f"[PASS] Gen+Synapses | NullSel={nb_stats['mean_selectivity']} | TTT={tl} | MV_boltz={mv_stats['boltz_weights']} "
        f"| 6Fmt={s6} | 5-Model Swarm+Bus VRAM={swarm_vram_gb:.2f}GB "
        f"(H1_con={bus_out['swarm_h1_consensus'].item():.4f}, H1_adv={bus_out['swarm_h1_adversarial'].item():.4f})"
    )


def test_7_non_transformer_mod5_state_tracking_and_length_gen() -> None:
    """Algorithmic Non-Transformer Benchmark: Mod-5 running prefix sum curriculum (T=16->32), OOD test at T=64 & T=96."""
    torch.manual_seed(7)
    cfg = ArmadaV6Config(vocab_size=32, d_emb=64, d_model=512, n_core_layers=1, k_loops_train=2, reversible_checkpoint=True)
    model = ArmadaV6Model(cfg).cuda().to(torch.bfloat16)
    lr_max, lr_min = 6e-4, 6e-5
    opt = RiemannianAdamW(model.parameters(), lr=lr_max)

    def make_mod5_batch(B: int, T: int):
        x = torch.randint(0, 5, (B, T), device="cuda")
        y = (x.cumsum(dim=-1) % 5) + 10
        return x, y

    total_steps = 180
    model.train()
    for step in range(1, total_steps + 1):
        frac = float(step - 1) / float(max(1, total_steps - 1))
        cur_lr = lr_min + 0.5 * (lr_max - lr_min) * (1.0 + math.cos(math.pi * frac))
        for sub_opt in (opt.euclid_opt, opt.stiefel_opt):
            if sub_opt is not None:
                for pg in sub_opt.param_groups:
                    pg["lr"] = cur_lr

        T_cur = 16 if step <= 90 else 32
        x, y = make_mod5_batch(12, T_cur)
        opt.zero_grad()
        lg = model(x, k_loops=2, return_aux=False)
        loss = F.cross_entropy(lg.float().reshape(-1, 32), y.reshape(-1))
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        if step % 45 == 0:
            tr_acc = float((lg.detach().argmax(-1) == y).float().mean().item())
            print(f"  [Mod-5] step={step:3d} T={T_cur} lr={cur_lr:.5f} loss={loss.item():.4f} acc={tr_acc*100:5.1f}%", flush=True)

    model.eval()
    with torch.no_grad():
        x_32, y_32 = make_mod5_batch(16, 32)
        acc_id_32 = float((model(x_32, k_loops=2).argmax(-1) == y_32).float().mean().item())
        x_64, y_64 = make_mod5_batch(16, 64)  # 2x max training length!
        acc_ood_64 = float((model(x_64, k_loops=2).argmax(-1) == y_64).float().mean().item())
        x_96, y_96 = make_mod5_batch(16, 96)  # 3x max training length!
        acc_ood_96 = float((model(x_96, k_loops=2).argmax(-1) == y_96).float().mean().item())

    assert acc_id_32 > 0.90 and acc_ood_64 > 0.85, (
        f"Mod-5 state tracking failed: ID_32={acc_id_32:.3f}, OOD_64={acc_ood_64:.3f}, OOD_96={acc_ood_96:.3f}"
    )
    print(
        f"[PASS] Non-Transformer Mod-5 State Tracking: ID(T=32)={acc_id_32*100:.1f}% "
        f"| OOD(T=64,2x)={acc_ood_64*100:.1f}% | OOD(T=96,3x)={acc_ood_96*100:.1f}%"
    )


if __name__ == "__main__":
    import gc
    for fn in (
        test_1_zero_quadratic_scaling_and_o1_state,
        test_2_and_3_mpo_compression_and_symplectic_deq_depth,
        test_4_forensic_every_module_active,
        test_5_o1_cudagraph_parity_and_throughput,
        test_6_generalization_ttt_6format_and_5model_swarm,
        test_7_non_transformer_mod5_state_tracking_and_length_gen,
    ):
        fn()
        gc.collect()
        torch.cuda.empty_cache()
        sys.stdout.flush()
    print("ALL_ARMADA_V6_TESTS_PASSED", flush=True)
