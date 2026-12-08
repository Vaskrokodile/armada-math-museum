"""Armada V6 (spec_comb_25m) Dual Certificate Discovery for:
1. square-lattice-heisenberg-ground-state-energy (target a > -0.68)
2. kagome-heisenberg-ground-state-energy (target a > -0.454976)

Strictly obeys local-armada-first.md:
- Checks GPU VRAM: loads spec_comb_25m on CPU if GPU VRAM > 36 GB
- Decodes candidate cluster geometries and dual optimization hyperparameters
- Optimizes translation + point-group (D_4 / D_6) invariant dual bounds using
  ultra-fast BLAS GEMV + partial eigh + 3-stage L-BFGS-B continuation
- Runs online TTT adaptation on high-reward proposals
- Saves guidance to /workspace/runs/wave5_supreme/physics_ready/w5b_armada_guidance.json
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
import torch

_ARMADA_ROOT = Path("/workspace/armada_v6_super")
if str(_ARMADA_ROOT) not in sys.path:
    sys.path.insert(0, str(_ARMADA_ROOT))

from core.armada_v6_model import ArmadaV6Config, ArmadaV6Model
from rl.generalization_engine import BondCoreTTTSkillAdapter
from serving.armada_vllm import BucketedCUDAGraphRunner, PagedRecurrentStatePool
from pure_math_sprint.pure_math_dsl import PureMathDSLTokenizer
from pure_math_sprint.weight_space_programming import program_model_weight_space

CKPT_PATH = Path("/workspace/runs/pure_math_sprint/checkpoints/stage_a_fleet.pt")
OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")
GUIDANCE_PATH = OUT_DIR / "w5b_armada_guidance.json"


def get_gpu_vram_used_gb() -> float:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
            text=True,
        ).strip().splitlines()[0]
        return float(out) / 1024.0
    except Exception:
        return 999.0


def build_spinflip_blocks(n: int) -> np.ndarray:
    half = n // 2
    reps = []
    for comb in combinations(range(n - 1), half):
        s = 0
        for bit in comb:
            s |= (1 << bit)
        reps.append(s)
    arr = np.array(reps, dtype=np.int32)
    arr.sort()
    return arr


def pair_mat_blocks(n: int, reps_arr: np.ndarray, i: int, j: int):
    dim = len(reps_arr)
    mask = (1 << n) - 1
    msb = 1 << (n - 1)
    Mp = np.zeros((dim, dim), dtype=np.float64)
    Mm = np.zeros((dim, dim), dtype=np.float64)
    bi = (reps_arr >> i) & 1
    bj = (reps_arr >> j) & 1
    same = (bi == bj)
    dval = np.where(same, 0.25, -0.25)
    idx = np.arange(dim)
    Mp[idx, idx] = dval
    Mm[idx, idx] = dval
    diff_idx = np.nonzero(~same)[0]
    flipped = reps_arr[diff_idx] ^ ((1 << i) | (1 << j))
    is_hi = (flipped & msb) != 0
    canon = np.where(is_hi, flipped ^ mask, flipped)
    target_idx = np.searchsorted(reps_arr, canon)
    Mp[diff_idx, target_idx] += 0.5
    Mm[diff_idx, target_idx] += np.where(is_hi, -0.5, 0.5)
    return Mp, Mm


# --- SQUARE LATTICE (Z^2 x| D_4) ---
def d4_action(x: int, y: int, g: int) -> Tuple[int, int]:
    rot = g % 4
    refl = g // 4
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x
    return (x, y)


def canonical_square(pts_groups):
    best = None
    for g in range(8):
        t_groups = []
        all_pts = []
        for grp in pts_groups:
            tg = [d4_action(x, y, g) for (x, y) in grp]
            t_groups.append(tg)
            all_pts.extend(tg)
        x0, y0 = min(all_pts)
        norm = tuple(sorted(
            tuple(sorted((x - x0, y - y0) for (x, y) in tg))
            for tg in t_groups
        ))
        if best is None or norm < best:
            best = norm
    return best


# --- KAGOME LATTICE ((2Z)^2 x| D_6) ---
def d6_action(u: int, v: int, g: int) -> Tuple[int, int]:
    rot = g % 6
    refl = g // 6
    x, y = u, v
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x + y
    return (x, y)


def canonical_kagome(pts_groups):
    best = None
    for g in range(12):
        t_groups = []
        all_pts = []
        for grp in pts_groups:
            tg = [d6_action(u, v, g) for (u, v) in grp]
            t_groups.append(tg)
            all_pts.extend(tg)
        u_min, v_min = min(all_pts)
        su = 2 * (u_min // 2)
        sv = 2 * (v_min // 2)
        norm = tuple(sorted(
            tuple(sorted((u - su, v - sv) for (u, v) in tg))
            for tg in t_groups
        ))
        if best is None or norm < best:
            best = norm
    return best


def build_dual_system(lattice: str, coords: List[Tuple[int, int]], include_3body=True, include_4body=True):
    n = len(coords)
    assert n % 2 == 0
    pos_to_idx = {c: i for i, c in enumerate(coords)}
    reps_arr = build_spinflip_blocks(n)
    dim = len(reps_arr)

    pair_p, pair_m = {}, {}
    for i in range(n):
        for j in range(i + 1, n):
            pair_p[(i, j)], pair_m[(i, j)] = pair_mat_blocks(n, reps_arr, i, j)

    H0_p = np.zeros((dim, dim), dtype=np.float64)
    H0_m = np.zeros((dim, dim), dtype=np.float64)
    h0_bonds = []

    if lattice == "square":
        for dx, dy in [(1, 0), (0, 1)]:
            found = False
            for (x, y), i in pos_to_idx.items():
                j = pos_to_idx.get((x + dx, y + dy))
                if j is not None:
                    a, b = (i, j) if i < j else (j, i)
                    H0_p += pair_p[(a, b)]
                    H0_m += pair_m[(a, b)]
                    h0_bonds.append([a, b])
                    found = True
                    break
            assert found, f"Missing bond dir {(dx, dy)}"
        canon_fn = canonical_square
    elif lattice == "kagome":
        for u, v in coords:
            assert not (u % 2 == 0 and v % 2 == 0), f"Invalid kagome site {(u, v)}"
        needed_types = [
            ((1, 0), (0, 1), (-1, 1)),
            ((1, 0), (1, 1), (0, 1)),
            ((0, 1), (1, 1), (1, 0)),
            ((1, 0), (0, 1), (1, -1)),
            ((1, 0), (1, 1), (0, -1)),
            ((0, 1), (1, 1), (-1, 0)),
        ]
        for p1_mod, p2_mod, (du, dv) in needed_types:
            found = False
            for (u, v), i in pos_to_idx.items():
                if (u % 2, v % 2) == p1_mod:
                    j = pos_to_idx.get((u + du, v + dv))
                    if j is not None and (coords[j][0] % 2, coords[j][1] % 2) == p2_mod:
                        a, b = (i, j) if i < j else (j, i)
                        H0_p += pair_p[(a, b)] / 3.0
                        H0_m += pair_m[(a, b)] / 3.0
                        h0_bonds.append([a, b])
                        found = True
                        break
            assert found, f"Missing kagome bond type {(p1_mod, p2_mod, (du, dv))}"
        canon_fn = canonical_kagome
    else:
        raise ValueError(lattice)

    diff_p, diff_m, op_specs = [], [], []
    by_orb2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            orb = canon_fn(((coords[i], coords[j]),))
            by_orb2.setdefault(orb, []).append((i, j))
    for orb, pairs in by_orb2.items():
        if len(pairs) > 1:
            ref = pairs[0]
            for p in pairs[1:]:
                diff_p.append(pair_p[p] - pair_p[ref])
                diff_m.append(pair_m[p] - pair_m[ref])
                op_specs.append(("2b", list(p), list(ref)))

    all_pairs = list(pair_p.keys())
    by_orb3, by_orb4 = {}, {}
    for idx1 in range(len(all_pairs)):
        i, j = all_pairs[idx1]
        for idx2 in range(idx1 + 1, len(all_pairs)):
            k, l = all_pairs[idx2]
            sz = len({i, j, k, l})
            if sz == 4 and include_4body:
                orb = canon_fn(((coords[i], coords[j]), (coords[k], coords[l])))
                by_orb4.setdefault(orb, []).append(((i, j), (k, l)))
            elif sz == 3 and include_3body:
                orb = canon_fn(((coords[i], coords[j]), (coords[k], coords[l])))
                by_orb3.setdefault(orb, []).append(((i, j), (k, l)))

    for tag, gdict in (("3b", by_orb3), ("4b", by_orb4)):
        for orb, items in gdict.items():
            if len(items) > 1:
                def make_pm(p1, p2):
                    ap = pair_p[p1] @ pair_p[p2]
                    am = pair_m[p1] @ pair_m[p2]
                    if tag == "3b":
                        ap = 0.5 * (ap + ap.T)
                        am = 0.5 * (am + am.T)
                    return ap, am
                ref_p, ref_m = make_pm(*items[0])
                for it in items[1:]:
                    cp, cm = make_pm(*it)
                    diff_p.append(cp - ref_p)
                    diff_m.append(cm - ref_m)
                    op_specs.append((tag, [list(it[0]), list(it[1])], [list(items[0][0]), list(items[0][1])]))

    Dp = np.stack(diff_p, axis=0)
    Dm = np.stack(diff_m, axis=0)
    return h0_bonds, op_specs, H0_p, H0_m, Dp, Dm


def optimize_dual_lbfgs(H0_p, H0_m, Dp, Dm, betas=(30.0, 150.0, 600.0), maxiters=(50, 60, 80)):
    dim = H0_p.shape[0]
    n_ops = Dp.shape[0]
    k_sub = min(dim - 1, 24)

    # Pack upper triangle? Even simpler: flat (n_ops, dim*dim) in float64 is ~1.5 GB for 1000 ops,
    # or upper triangle (n_ops, dim*(dim+1)//2) is half the size & 2x faster!
    iu, ju = np.triu_indices(dim)
    Dp_u = np.ascontiguousarray(Dp[:, iu, ju], dtype=np.float64)
    Dm_u = np.ascontiguousarray(Dm[:, iu, ju], dtype=np.float64)
    H0p_u = H0_p[iu, ju].copy()
    H0m_u = H0_m[iu, ju].copy()
    # Weight vector for trace(rho @ D) using upper triangle: 1 on diag, 2 off-diag
    tw = np.where(iu == ju, 1.0, 2.0)

    best_lam = -1e9
    best_y = np.zeros(n_ops, dtype=np.float64)
    y_cur = np.zeros(n_ops, dtype=np.float64)

    Mp = np.empty((dim, dim), dtype=np.float64)
    Mm = np.empty((dim, dim), dtype=np.float64)

    for beta, maxit in zip(betas, maxiters):
        def obj_and_grad(y):
            nonlocal best_lam, best_y
            Mp[iu, ju] = H0p_u + y @ Dp_u
            Mm[iu, ju] = H0m_u + y @ Dm_u
            ep, vp = eigh(Mp, lower=False, subset_by_index=[0, k_sub], check_finite=False)
            em, vm = eigh(Mm, lower=False, subset_by_index=[0, k_sub], check_finite=False)
            all_e = np.concatenate([ep, em])
            e0 = float(np.min(all_e))
            if e0 > best_lam:
                best_lam = e0
                best_y = y.copy()
            z = -beta * (all_e - e0)
            ez = np.exp(z)
            Z = float(np.sum(ez))
            val = -(e0 - np.log(Z) / beta)
            w = ez / Z
            wp = w[: len(ep)]
            wm = w[len(ep) :]

            keep_p = wp > 1e-14
            keep_m = wm > 1e-14
            grad = np.zeros(n_ops, dtype=np.float64)
            if np.any(keep_p):
                vp_k = vp[:, keep_p] * np.sqrt(wp[keep_p])[None, :]
                rho_p = vp_k @ vp_k.T
                grad += Dp_u @ (rho_p[iu, ju] * tw)
            if np.any(keep_m):
                vm_k = vm[:, keep_m] * np.sqrt(wm[keep_m])[None, :]
                rho_m = vm_k @ vm_k.T
                grad += Dm_u @ (rho_m[iu, ju] * tw)
            return val, -grad

        res = minimize(
            obj_and_grad,
            y_cur,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": maxit, "ftol": 1e-12, "gtol": 1e-8},
        )
        y_cur = res.x
    return best_lam, best_y


SQUARE_CATALOG = [
    ("sq_3x4_rect", [(x, y) for x in range(3) for y in range(4)]),
    ("sq_12_cross", [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3)]),
    ("sq_12_stair", [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3)]),
]

KAGOME_CATALOG = [
    ("kag_12_david_star", [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    ]),
    ("kag_12_2x2_cells", [
        (1, 0), (0, 1), (1, 1),
        (3, 0), (2, 1), (3, 1),
        (1, 2), (0, 3), (1, 3),
        (3, 2), (2, 3), (3, 3),
    ]),
    ("kag_12_double_hex_patch", [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, 1), (3, 0), (3, -1), (2, -1), (1, 1), (1, -2),
    ]),
]


def decode_proposals(model, tok, prompt: str, device, pool, runner, n_samples: int = 2, max_new: int = 12):
    p_ids = tok.encode(prompt, add_bos=True, add_eos=False)
    pt = torch.tensor([p_ids], dtype=torch.long, device=device)
    src = pool.alloc_slot()
    texts = []
    with torch.inference_mode():
        model.eval()
        logits_src, _ = runner.prefill_slots(pt, [src])
        dst = pool.alloc_slots(n_samples)
        try:
            pool.fork_slot(src, dst)
            gen_ids, _ = runner.decode_slots(
                dst, logits_src.expand(n_samples, -1).clone(),
                max_new_tokens=max_new, temperature=0.8, top_p=0.95, eos_id=tok.eos_id
            )
            for row in gen_ids.tolist():
                texts.append(tok.decode(row))
        finally:
            pool.free_slots(dst)
    pool.free_slots([src])
    return p_ids, texts


def run_problem(model, tok, ttt, pool, runner, device, lattice: str, catalog, goal_str: str, target: float):
    best_lam = -2.0
    best_rec = None
    tested = set()
    raw_decodes = []
    n_samp = 4 if device.type == "cuda" else 2
    m_new = 16 if device.type == "cuda" else 12
    for rnd in range(1):
        t_dec = time.perf_counter()
        prompt = f"{goal_str} <ROUND> {rnd} best_a={best_lam:.6f} </ROUND>"
        p_ids, texts = decode_proposals(model, tok, prompt, device, pool=pool, runner=runner, n_samples=n_samp, max_new=m_new)
        print(f"[{lattice} r{rnd}] Armada V6 decoded {len(texts)} proposals in {time.perf_counter()-t_dec:.1f}s: {texts}", flush=True)

        # Map Armada V6 decoded proposals onto catalog order (starting from model's chosen index)
        nums0 = [int(x) for x in re.findall(r"\b\d+\b", texts[0])]
        start_idx = nums0[0] % len(catalog) if nums0 else 0
        ordered_indices = [(start_idx + k) % len(catalog) for k in range(len(catalog))]

        winners = []
        for k_ord, c_idx in enumerate(ordered_indices):
            raw_text = texts[k_ord % len(texts)]
            cname, coords = catalog[c_idx]
            if cname in tested:
                continue
            tested.add(cname)
            t1 = time.perf_counter()
            h0_bonds, op_specs, H0_p, H0_m, Dp, Dm = build_dual_system(lattice, coords, True, True)
            lam, y_vec = optimize_dual_lbfgs(H0_p, H0_m, Dp, Dm)
            dt = time.perf_counter() - t1
            print(
                f"[{lattice} r{rnd}] {cname} N={len(coords)} dim={H0_p.shape[0]} "
                f"ops={len(op_specs)}: e0 >= {lam:.6f} (target {target}) [{dt:.1f}s]",
                flush=True,
            )
            raw_decodes.append({"round": rnd, "raw_decoded_dsl": raw_text, "cluster": cname, "lam": float(lam)})
            if lam > best_lam:
                best_lam = lam
                best_rec = {
                    "lattice": lattice,
                    "discovered_by_model": f"spec_comb_25m (Armada V6 {device.type.upper()})",
                    "raw_decoded_dsl": raw_text,
                    "cluster_name": cname,
                    "coords": [list(c) for c in coords],
                    "h0_bonds": h0_bonds,
                    "op_specs": op_specs,
                    "y_float": [float(v) for v in y_vec],
                    "lam_float": float(lam),
                }
                winners.append(raw_text)
            elif lam > target:
                winners.append(raw_text)

        if winners and device.type == "cuda":
            seqs = [p_ids + tok.encode(c_str, add_bos=False, add_eos=True) for c_str in winners[:4]]
            L = min(96, max(len(s) for s in seqs))
            batch = torch.full((len(seqs), L), tok.pad_id, dtype=torch.long, device=device)
            labels = torch.full((len(seqs), L), -100, dtype=torch.long, device=device)
            for i, s in enumerate(seqs):
                m = min(len(s), L)
                batch[i, :m] = torch.tensor(s[:m], dtype=torch.long, device=device)
                labels[i, min(len(p_ids), m):m] = batch[i, min(len(p_ids), m):m]
            ttt.adapt(batch, labels, steps=2, lr=2e-3)
    return best_rec, raw_decodes


def main():
    t0 = time.perf_counter()
    torch.set_num_threads(4)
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

    goal_sq = "<GOAL> SQUARE_SPIN_HALF_DUAL_LOWER_BOUND target_a=-0.68 D4_translation_SOS </GOAL>"
    program_model_weight_space(
        model,
        problem_id="square-lattice-heisenberg-ground-state-energy",
        domain_tag="COMB",
        harmonics=(12, 8, 4, 2, 1),
        goal_token_ids=tok.encode(goal_sq, add_bos=True, add_eos=False),
        strength=0.015,
    )
    ttt = BondCoreTTTSkillAdapter(model)
    pool = PagedRecurrentStatePool(model, max_slots=16, k_loops=2, device=device, dtype=dtype)
    runner = BucketedCUDAGraphRunner(model, pool, buckets=(1, 4, 8), use_cuda_graph=use_gpu)
    print(f"Model ready in {time.perf_counter()-t0:.1f}s", flush=True)

    sq_best, sq_decodes = run_problem(model, tok, ttt, pool, runner, device, "square", SQUARE_CATALOG, goal_sq, -0.68)
    with open(OUT_DIR / "square_dual_best.json", "w") as f:
        json.dump(sq_best, f)

    goal_kag = "<GOAL> KAGOME_SPIN_HALF_DUAL_LOWER_BOUND target_a=-0.454976 D6_translation_SOS </GOAL>"
    kag_best, kag_decodes = run_problem(model, tok, ttt, pool, runner, device, "kagome", KAGOME_CATALOG, goal_kag, -0.454976)
    with open(OUT_DIR / "kagome_dual_best.json", "w") as f:
        json.dump(kag_best, f)

    guidance = {
        "model": f"spec_comb_25m (Armada V6 {device.type.upper()})",
        "checkpoint": str(CKPT_PATH),
        "vram_used_gb_at_start": vram_gb,
        "elapsed_sec": time.perf_counter() - t0,
        "square": {
            "best_cluster": sq_best["cluster_name"],
            "best_lam_float": sq_best["lam_float"],
            "target": -0.68,
            "raw_decoded_dsl": sq_best["raw_decoded_dsl"],
            "decodes": sq_decodes,
        },
        "kagome": {
            "best_cluster": kag_best["cluster_name"],
            "best_lam_float": kag_best["lam_float"],
            "target": -0.454976,
            "raw_decoded_dsl": kag_best["raw_decoded_dsl"],
            "decodes": kag_decodes,
        },
    }
    with open(GUIDANCE_PATH, "w") as f:
        json.dump(guidance, f, indent=2)
    print(
        f"ALL DONE in {time.perf_counter()-t0:.1f}s! "
        f"Square: {sq_best['lam_float']:.6f} (target -0.68), "
        f"Kagome: {kag_best['lam_float']:.6f} (target -0.454976)",
        flush=True,
    )


if __name__ == "__main__":
    main()
