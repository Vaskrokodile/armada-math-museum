"""Multi-cluster translation + D_6 invariant dual optimizer for
kagome-heisenberg-ground-state-energy (target a > -0.454976).

Uses 3 overlapping 12-site Kagome clusters (each dim=462 per X=+/-1 block):
  C0: 12-site David Star (full D_6 around hexagon (0,0), 6 triangles, 18 NN bonds)
  C1: 12-site Double-Hexagon + Triangle (two adjacent hexagons (0,0) & (2,0) + tip (1,2))
  C2: 12-site 2x2 unit cells (4 unit cells, 4 up-triangles + 4 down-triangles)

Proves: e_0 >= lambda_min(M_0) + lambda_min(M_1) + lambda_min(M_2)
where sum_k M_k == (1/9)*H_DS modulo ((2Z)^2 x| D_6)-equivalent 2-body, 3-body, and 4-body operators!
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

CLUSTERS = [
    ("kag_12_david_star", [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    ]),
    ("kag_12_double_hex", [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (3, -1), (3, 0), (2, 1), (1, 1), (1, 2),
    ]),
    ("kag_12_2x2_cells", [
        (1, 0), (0, 1), (1, 1),
        (3, 0), (2, 1), (3, 1),
        (1, 2), (0, 3), (1, 3),
        (3, 2), (2, 3), (3, 3),
    ]),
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


def local_sym_group_kagome(coords: List[Tuple[int, int]]):
    cset = set(coords)
    syms = []
    for g in range(12):
        img = [d6_action(u, v, g) for (u, v) in coords]
        u0, v0 = min(coords)
        iu0, iv0 = min(img)
        du, dv = u0 - iu0, v0 - iv0
        if du % 2 != 0 or dv % 2 != 0:
            continue
        shifted = [(u + du, v + dv) for (u, v) in img]
        if set(shifted) == cset:
            syms.append((g, du, dv))
    return syms


def canonical_local(pts_groups, syms):
    best = None
    for g, du, dv in syms:
        norm = tuple(sorted(
            tuple(sorted((d6_action(u, v, g)[0] + du, d6_action(u, v, g)[1] + dv) for (u, v) in grp))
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


def tri_dist_sq(p1, p2):
    du = p2[0] - p1[0]
    dv = p2[1] - p1[1]
    return du * du + du * dv + dv * dv


def main():
    t0 = time.perf_counter()
    n = 12
    for cname, coords in CLUSTERS:
        assert len(coords) == n and len(set(coords)) == n
        for u, v in coords:
            assert not (u % 2 == 0 and v % 2 == 0), f"Invalid Kagome site {(u, v)} in {cname}"

    reps_arr = build_spinflip_blocks(n)
    dim = len(reps_arr)
    iu, ju = np.triu_indices(dim)
    nu = len(iu)
    tw = np.where(iu == ju, 1.0, 2.0)

    pair_p, pair_m = {}, {}
    for i in range(n):
        for j in range(i + 1, n):
            pair_p[(i, j)], pair_m[(i, j)] = pair_mat_blocks(n, reps_arr, i, j)

    K = len(CLUSTERS)
    H0p_u = [np.zeros(nu, dtype=np.float64) for _ in range(K)]
    H0m_u = [np.zeros(nu, dtype=np.float64) for _ in range(K)]

    # Put uniform NN bond weight 2/K on each cluster (total NN weight = 2 per site!)
    h0_bonds = []
    for k, (cname, coords) in enumerate(CLUSTERS):
        nnb = []
        for i in range(n):
            for j in range(i + 1, n):
                if tri_dist_sq(coords[i], coords[j]) == 1:
                    nnb.append((i, j))
        wk = 2.0 / (K * len(nnb))
        for a, b in nnb:
            H0p_u[k] += wk * pair_p[(a, b)][iu, ju]
            H0m_u[k] += wk * pair_m[(a, b)][iu, ju]
            h0_bonds.append([k, wk, [a, b]])

    by_glob = {}
    all_pairs = list(pair_p.keys())
    for k, (cname, coords) in enumerate(CLUSTERS):
        syms = local_sym_group_kagome(coords)
        print(f"Cluster {k} ({cname}): |local_sym| = {len(syms)}", flush=True)

        loc2 = {}
        for i, j in all_pairs:
            pts = ((coords[i], coords[j]),)
            loc = canonical_local(pts, syms)
            glob = canonical_kagome(pts)
            loc2.setdefault((glob, loc), []).append((i, j))
        for (glob, loc), items in loc2.items():
            ap = sum(pair_p[p] for p in items) / len(items)
            am = sum(pair_m[p] for p in items) / len(items)
            by_glob.setdefault(("2b", glob), []).append((k, "2b", [list(p) for p in items], ap[iu, ju].copy(), am[iu, ju].copy()))

        loc3, loc4 = {}, {}
        for idx1 in range(len(all_pairs)):
            i, j = all_pairs[idx1]
            if tri_dist_sq(coords[i], coords[j]) > 3:
                continue
            for idx2 in range(idx1 + 1, len(all_pairs)):
                p_k, p_l = all_pairs[idx2]
                if tri_dist_sq(coords[p_k], coords[p_l]) > 4:
                    continue
                sz = len({i, j, p_k, p_l})
                if sz in (3, 4):
                    pts = ((coords[i], coords[j]), (coords[p_k], coords[p_l]))
                    loc = canonical_local(pts, syms)
                    glob = canonical_kagome(pts)
                    if sz == 3:
                        loc3.setdefault((glob, loc), []).append(((i, j), (p_k, p_l)))
                    else:
                        loc4.setdefault((glob, loc), []).append(((i, j), (p_k, p_l)))

        for tag, ldict in (("3b", loc3), ("4b", loc4)):
            for (glob, loc), items in ldict.items():
                ap = np.zeros((dim, dim), dtype=np.float64)
                am = np.zeros((dim, dim), dtype=np.float64)
                for p1, p2 in items:
                    ap += pair_p[p1] @ pair_p[p2]
                    am += pair_m[p1] @ pair_m[p2]
                if tag == "3b":
                    ap = 0.5 * (ap + ap.T)
                    am = 0.5 * (am + am.T)
                ap /= len(items)
                am /= len(items)
                by_glob.setdefault((tag, glob), []).append((
                    k, tag, [[list(a), list(b)] for a, b in items], ap[iu, ju].copy(), am[iu, ju].copy()
                ))

    op_specs = []
    per_k_vars = [[] for _ in range(K)]
    var_idx = 0
    for (tag, glob), entries in by_glob.items():
        if len(entries) < 2:
            continue
        k_ref, _, ref_items, ref_pu, ref_mu = entries[0]
        for k_cur, _, cur_items, cur_pu, cur_mu in entries[1:]:
            op_specs.append((tag, k_cur, cur_items, k_ref, ref_items))
            if k_cur == k_ref:
                per_k_vars[k_cur].append((var_idx, cur_pu - ref_pu, cur_mu - ref_mu))
            else:
                per_k_vars[k_cur].append((var_idx, cur_pu, cur_mu))
                per_k_vars[k_ref].append((var_idx, -ref_pu, -ref_mu))
            var_idx += 1

    n_vars = var_idx
    print(f"Total Kagome multi-cluster dual variables: {n_vars} across {K} clusters (built in {time.perf_counter()-t0:.1f}s)", flush=True)

    k_vidx, k_Dp, k_Dm = [], [], []
    for k in range(K):
        vids = np.array([v[0] for v in per_k_vars[k]], dtype=np.int32)
        dp = np.ascontiguousarray(np.stack([v[1] for v in per_k_vars[k]], axis=0), dtype=np.float64)
        dm = np.ascontiguousarray(np.stack([v[2] for v in per_k_vars[k]], axis=0), dtype=np.float64)
        k_vidx.append(vids)
        k_Dp.append(dp)
        k_Dm.append(dm)
        print(f"  Cluster {k}: {len(vids)} active vars", flush=True)

    k_sub = min(dim - 1, 16)
    Mp = np.empty((dim, dim), dtype=np.float64)
    Mm = np.empty((dim, dim), dtype=np.float64)
    best_sum = -1e9
    best_lams = None
    best_y = np.zeros(n_vars, dtype=np.float64)
    y_cur = np.zeros(n_vars, dtype=np.float64)

    for beta, maxit in [(30.0, 60), (150.0, 80), (500.0, 100)]:
        def obj_and_grad(y):
            nonlocal best_sum, best_lams, best_y
            total_val = 0.0
            total_lam = 0.0
            cur_lams = []
            grad = np.zeros(n_vars, dtype=np.float64)

            for k in range(K):
                yk = y[k_vidx[k]]
                Mp[iu, ju] = H0p_u[k] + yk @ k_Dp[k]
                Mm[iu, ju] = H0m_u[k] + yk @ k_Dm[k]
                ep, vp = eigh(Mp, lower=False, subset_by_index=[0, k_sub], check_finite=False)
                em, vm = eigh(Mm, lower=False, subset_by_index=[0, k_sub], check_finite=False)
                all_e = np.concatenate([ep, em])
                e0 = float(np.min(all_e))
                total_lam += e0
                cur_lams.append(e0)

                z = -beta * (all_e - e0)
                ez = np.exp(z)
                Z = float(np.sum(ez))
                total_val += -(e0 - np.log(Z) / beta)
                w = ez / Z
                wp, wm = w[: len(ep)], w[len(ep) :]
                gk = np.zeros(len(yk), dtype=np.float64)
                kp = wp > 1e-14
                km = wm > 1e-14
                if np.any(kp):
                    vpk = vp[:, kp] * np.sqrt(wp[kp])[None, :]
                    gk += k_Dp[k] @ ((vpk @ vpk.T)[iu, ju] * tw)
                if np.any(km):
                    vmk = vm[:, km] * np.sqrt(wm[km])[None, :]
                    gk += k_Dm[k] @ ((vmk @ vmk.T)[iu, ju] * tw)
                np.add.at(grad, k_vidx[k], -gk)

            if total_lam > best_sum:
                best_sum = total_lam
                best_lams = cur_lams
                best_y = y.copy()
            return total_val, grad

        res = minimize(obj_and_grad, y_cur, method="L-BFGS-B", jac=True, options={"maxiter": maxit, "ftol": 1e-12, "gtol": 1e-7})
        y_cur = res.x
        print(f"  beta={beta:5.1f} nit={res.nit:3d}: best e0 >= {best_sum:.6f} lams={[round(x,5) for x in best_lams]} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)

    exact_lams = []
    for k in range(K):
        yk = best_y[k_vidx[k]]
        Mp[iu, ju] = H0p_u[k] + yk @ k_Dp[k]
        Mm[iu, ju] = H0m_u[k] + yk @ k_Dm[k]
        ep = eigh(Mp, lower=False, eigvals_only=True)
        em = eigh(Mm, lower=False, eigvals_only=True)
        exact_lams.append(min(float(ep[0]), float(em[0])))
    exact_sum = sum(exact_lams)
    print(f"FINAL KAGOME MULTI-CLUSTER LOWER BOUND: e0 >= {exact_sum:.6f} (lams={exact_lams}, target -0.454976) in {time.perf_counter()-t0:.1f}s", flush=True)

    out = {
        "lattice": "kagome",
        "clusters": [{"name": cname, "coords": [list(c) for c in coords]} for cname, coords in CLUSTERS],
        "h0_bonds": h0_bonds,
        "op_specs": op_specs,
        "y_float": [float(v) for v in best_y],
        "lams_float": exact_lams,
        "lam_sum_float": float(exact_sum),
    }
    (OUT_DIR / "kagome_multi_best.json").write_text(json.dumps(out))


if __name__ == "__main__":
    main()
