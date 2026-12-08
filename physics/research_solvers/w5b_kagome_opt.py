"""Ultra-fast D_6-symmetrized 12-site David Star dual optimizer for
kagome-heisenberg-ground-state-energy (target a > -0.454976).
"""
from __future__ import annotations

import json
import time
from itertools import combinations
from pathlib import Path
from typing import List, Tuple

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")

DAVID_STAR = [
    (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
    (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
]


def d6_action(u: int, v: int, g: int) -> Tuple[int, int]:
    rot = g % 6
    refl = g // 6
    x, y = u, v
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x + y
    return (x, y)


def canonical_kagome_global(pts_groups):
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


def canonical_local_d6(pts_groups):
    """Canonicalize modulo LOCAL D_6 around (0, 0) only (no translation)."""
    best = None
    for g in range(12):
        norm = tuple(sorted(
            tuple(sorted(d6_action(u, v, g) for (u, v) in grp))
            for grp in pts_groups
        ))
        if best is None or norm < best:
            best = norm
    return best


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


def main():
    t0 = time.perf_counter()
    coords = DAVID_STAR
    n = len(coords)
    reps_arr = build_spinflip_blocks(n)
    dim = len(reps_arr)

    pair_p, pair_m = {}, {}
    for i in range(n):
        for j in range(i + 1, n):
            pair_p[(i, j)], pair_m[(i, j)] = pair_mat_blocks(n, reps_arr, i, j)

    # Identify the 18 nearest-neighbor bonds of the David Star
    nn_diffs = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
    nn_bonds = []
    H0_p = np.zeros((dim, dim), dtype=np.float64)
    H0_m = np.zeros((dim, dim), dtype=np.float64)
    for i in range(n):
        for j in range(i + 1, n):
            du = coords[j][0] - coords[i][0]
            dv = coords[j][1] - coords[i][1]
            if (du, dv) in nn_diffs:
                nn_bonds.append([i, j])
                H0_p += pair_p[(i, j)] / 9.0
                H0_m += pair_m[(i, j)] / 9.0
    assert len(nn_bonds) == 18, f"Expected 18 NN bonds, got {len(nn_bonds)}"

    # Check bare David Star ground state energy / 9
    e_bare = min(float(eigh(H0_p, eigvals_only=True)[0]), float(eigh(H0_m, eigvals_only=True)[0]))
    print(f"Bare 12-site David Star bound: e0 >= {e_bare:.6f}", flush=True)

    # Group all 2-body, 3-body, 4-body operators first by LOCAL D_6 orbit, then by GLOBAL ((2Z)^2 x| D_6) orbit!
    # For each global orbit that splits into >= 2 local D_6 orbits, taking the average over each local D_6 orbit
    # minus the average over the reference local D_6 orbit gives a D_6-invariant zero-expectation operator!
    diff_p, diff_m, op_groups = [], [], []

    # 2-body
    local_2b = {}
    for i in range(n):
        for j in range(i + 1, n):
            loc = canonical_local_d6(((coords[i], coords[j]),))
            glob = canonical_kagome_global(((coords[i], coords[j]),))
            local_2b.setdefault((glob, loc), []).append((i, j))

    by_glob2 = {}
    for (glob, loc), items in local_2b.items():
        by_glob2.setdefault(glob, []).append(items)

    for glob, loc_lists in by_glob2.items():
        if len(loc_lists) > 1:
            ref_items = loc_lists[0]
            ref_p = sum(pair_p[p] for p in ref_items) / len(ref_items)
            ref_m = sum(pair_m[p] for p in ref_items) / len(ref_items)
            for items in loc_lists[1:]:
                cp = sum(pair_p[p] for p in items) / len(items)
                cm = sum(pair_m[p] for p in items) / len(items)
                diff_p.append(cp - ref_p)
                diff_m.append(cm - ref_m)
                op_groups.append(("2b", [list(p) for p in items], [list(p) for p in ref_items]))

    # 3-body and 4-body
    all_pairs = list(pair_p.keys())
    local_3b, local_4b = {}, {}
    for idx1 in range(len(all_pairs)):
        i, j = all_pairs[idx1]
        for idx2 in range(idx1 + 1, len(all_pairs)):
            k, l = all_pairs[idx2]
            sz = len({i, j, k, l})
            if sz in (3, 4):
                pts = ((coords[i], coords[j]), (coords[k], coords[l]))
                loc = canonical_local_d6(pts)
                glob = canonical_kagome_global(pts)
                if sz == 3:
                    local_3b.setdefault((glob, loc), []).append(((i, j), (k, l)))
                else:
                    local_4b.setdefault((glob, loc), []).append(((i, j), (k, l)))

    for tag, ldict in (("3b", local_3b), ("4b", local_4b)):
        by_glob = {}
        for (glob, loc), items in ldict.items():
            by_glob.setdefault(glob, []).append(items)
        for glob, loc_lists in by_glob.items():
            if len(loc_lists) > 1:
                def avg_pm(its):
                    ap = np.zeros((dim, dim), dtype=np.float64)
                    am = np.zeros((dim, dim), dtype=np.float64)
                    for p1, p2 in its:
                        ap += pair_p[p1] @ pair_p[p2]
                        am += pair_m[p1] @ pair_m[p2]
                    if tag == "3b":
                        ap = 0.5 * (ap + ap.T)
                        am = 0.5 * (am + am.T)
                    return ap / len(its), am / len(its)

                ref_items = loc_lists[0]
                ref_p, ref_m = avg_pm(ref_items)
                for items in loc_lists[1:]:
                    cp, cm = avg_pm(items)
                    diff_p.append(cp - ref_p)
                    diff_m.append(cm - ref_m)
                    op_groups.append((
                        tag,
                        [[list(a), list(b)] for a, b in items],
                        [[list(a), list(b)] for a, b in ref_items],
                    ))

    Dp = np.stack(diff_p, axis=0)
    Dm = np.stack(diff_m, axis=0)
    n_ops = Dp.shape[0]
    print(f"Built D_6-symmetrized David Star system: dim={dim}, n_ops={n_ops} in {time.perf_counter()-t0:.1f}s", flush=True)

    # Optimize via 3-stage L-BFGS-B continuation
    iu, ju = np.triu_indices(dim)
    Dp_u = np.ascontiguousarray(Dp[:, iu, ju], dtype=np.float64)
    Dm_u = np.ascontiguousarray(Dm[:, iu, ju], dtype=np.float64)
    H0p_u = H0_p[iu, ju].copy()
    H0m_u = H0_m[iu, ju].copy()
    tw = np.where(iu == ju, 1.0, 2.0)

    k_sub = min(dim - 1, 24)
    Mp = np.empty((dim, dim), dtype=np.float64)
    Mm = np.empty((dim, dim), dtype=np.float64)
    best_lam = -1e9
    best_y = np.zeros(n_ops, dtype=np.float64)
    y_cur = np.zeros(n_ops, dtype=np.float64)

    for beta, maxit in [(30.0, 60), (150.0, 80), (600.0, 120), (2000.0, 120)]:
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
            wp, wm = w[: len(ep)], w[len(ep) :]
            grad = np.zeros(n_ops, dtype=np.float64)
            kp = wp > 1e-14
            km = wm > 1e-14
            if np.any(kp):
                vpk = vp[:, kp] * np.sqrt(wp[kp])[None, :]
                grad += Dp_u @ ((vpk @ vpk.T)[iu, ju] * tw)
            if np.any(km):
                vmk = vm[:, km] * np.sqrt(wm[km])[None, :]
                grad += Dm_u @ ((vmk @ vmk.T)[iu, ju] * tw)
            return val, -grad

        res = minimize(obj_and_grad, y_cur, method="L-BFGS-B", jac=True, options={"maxiter": maxit, "ftol": 1e-13, "gtol": 1e-8})
        y_cur = res.x
        print(f"  beta={beta:6.1f} nit={res.nit:3d}: best e0 >= {best_lam:.6f} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Full eigvalsh verification
    Mp_full = H0_p + np.tensordot(best_y, Dp, axes=([0], [0]))
    Mm_full = H0_m + np.tensordot(best_y, Dm, axes=([0], [0]))
    lam_exact = min(float(eigh(Mp_full, eigvals_only=True)[0]), float(eigh(Mm_full, eigvals_only=True)[0]))
    print(f"FINAL KAGOME DAVID-STAR LOWER BOUND: e0 >= {lam_exact:.6f} (threshold -0.454976) in {time.perf_counter()-t0:.1f}s", flush=True)

    out = {
        "lattice": "kagome",
        "cluster_name": "kag_12_david_star_d6sym",
        "coords": [list(c) for c in coords],
        "nn_bonds": nn_bonds,
        "op_groups": op_groups,
        "y_float": [float(v) for v in best_y],
        "lam_float": float(lam_exact),
    }
    (OUT_DIR / "kagome_david_star_best.json").write_text(json.dumps(out))


if __name__ == "__main__":
    main()
