"""GPU dual optimization on 14-site Kagome cluster (David Star + 1 triangle = 7 complete triangles,
21 NN bonds, reflection-symmetric (u,v)<->(v,u))!

Uses reflection symmetry R: (u,v)<->(v,u) AND spin-flip X = +/-1 to split S_z = 0 (dim=3432)
into FOUR blocks of dim ~860 each!
"""
from __future__ import annotations

import json
import time
from itertools import combinations
from pathlib import Path
from typing import List, Tuple

import numpy as np
import torch

OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")

KAG14 = sorted([
    (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
    (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    (1, 2), (2, 1),
])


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


def tri_dist_sq(p1, p2):
    du = p2[0] - p1[0]
    dv = p2[1] - p1[1]
    return du * du + du * dv + dv * dv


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


def build_refl_basis(n: int, reps_arr: np.ndarray, perm: List[int]):
    """Build exact orthogonal basis matrices U_plus, U_minus for reflection R on S_z=0, X=+/-1."""
    dim = len(reps_arr)
    mask = (1 << n) - 1
    msb = 1 << (n - 1)

    def apply_perm(s: int) -> int:
        out = 0
        for i in range(n):
            if (s >> i) & 1:
                out |= (1 << perm[i])
        return out

    # For each rep s in reps_arr, R|s> = |s'>.
    # In X=+1: |s,+> = (|s> + |~s>)/sqrt(2), so R|s,+> = |canon(s'), +>.
    # In X=-1: |s,-> = (|s> - |~s>)/sqrt(2), so R|s,-> = (+/-) |canon(s'), -> where - if s' has msb set!
    r_idx = np.empty(dim, dtype=np.int32)
    r_sgn_m = np.empty(dim, dtype=np.float64)
    for idx, s in enumerate(reps_arr):
        sp = apply_perm(int(s))
        if sp & msb:
            canon = sp ^ mask
            r_sgn_m[idx] = -1.0
        else:
            canon = sp
            r_sgn_m[idx] = 1.0
        r_idx[idx] = int(np.searchsorted(reps_arr, canon))

    # Build orthonormal columns for (X=+1, R=+1), (X=+1, R=-1), (X=-1, R=+1), (X=-1, R=-1)
    def make_U(sgn_arr):
        cols_p, cols_m = [], []
        seen = np.zeros(dim, dtype=bool)
        inv_s2 = 1.0 / np.sqrt(2.0)
        for i in range(dim):
            if seen[i]:
                continue
            j = r_idx[i]
            seen[i] = True
            seen[j] = True
            if i == j:
                if sgn_arr[i] > 0:
                    cols_p.append((i, -1, 1.0))
                else:
                    cols_m.append((i, -1, 1.0))
            else:
                cols_p.append((i, j, sgn_arr[i] * inv_s2))
                cols_m.append((i, j, -sgn_arr[i] * inv_s2))
        Up = np.zeros((dim, len(cols_p)), dtype=np.float64)
        for c, (i, j, val) in enumerate(cols_p):
            if j == -1:
                Up[i, c] = 1.0
            else:
                Up[i, c] = inv_s2
                Up[j, c] = val
        Um = np.zeros((dim, len(cols_m)), dtype=np.float64)
        for c, (i, j, val) in enumerate(cols_m):
            if j == -1:
                Um[i, c] = 1.0
            else:
                Um[i, c] = inv_s2
                Um[j, c] = val
        return Up, Um

    U_pp, U_pm = make_U(np.ones(dim, dtype=np.float64))
    U_mp, U_mm = make_U(r_sgn_m)
    return U_pp, U_pm, U_mp, U_mm


def pair_sparse_apply(n: int, reps_arr: np.ndarray, i: int, j: int, U_p, U_m):
    """Apply S_i . S_j to dense basis columns U_p (X=+1) and U_m (X=-1) without forming dim x dim matrix!"""
    mask = (1 << n) - 1
    msb = 1 << (n - 1)
    bi = (reps_arr >> i) & 1
    bj = (reps_arr >> j) & 1
    same = (bi == bj)
    dval = np.where(same, 0.25, -0.25)[:, None]
    diff_idx = np.nonzero(~same)[0]
    flipped = reps_arr[diff_idx] ^ ((1 << i) | (1 << j))
    is_hi = (flipped & msb) != 0
    canon = np.where(is_hi, flipped ^ mask, flipped)
    target_idx = np.searchsorted(reps_arr, canon)
    sgn_m = np.where(is_hi, -0.5, 0.5)[:, None]

    out_p = dval * U_p
    out_p[diff_idx] += 0.5 * U_p[target_idx]
    out_m = dval * U_m
    out_m[diff_idx] += sgn_m * U_m[target_idx]
    return out_p, out_m


def main():
    t0 = time.perf_counter()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    coords = KAG14
    n = len(coords)
    pos_to_idx = {c: i for i, c in enumerate(coords)}
    perm = [pos_to_idx[(v, u)] for (u, v) in coords]

    reps_arr = build_spinflip_blocks(n)
    U_pp, U_pm, U_mp, U_mm = build_refl_basis(n, reps_arr, perm)
    print(f"KAG14 block dims: pp={U_pp.shape[1]}, pm={U_pm.shape[1]}, mp={U_mp.shape[1]}, mm={U_mm.shape[1]} (device={device})", flush=True)

    # Precompute pair matrices in the 4 tiny blocks (each ~860x860!)
    # Wait: only need symmetric local pairs: if R maps (i,j) -> (i',j'), we average (i,j) + (i',j')!
    pair_blks = {}
    U_all_p = np.hstack([U_pp, U_pm])
    U_all_m = np.hstack([U_mp, U_mm])
    d_pp = U_pp.shape[1]
    d_mp = U_mp.shape[1]

    # Group pairs by local reflection orbit
    loc2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            pi, pj = perm[i], perm[j]
            p2 = (pi, pj) if pi < pj else (pj, pi)
            loc = min((i, j), p2)
            glob = canonical_kagome(((coords[i], coords[j]),))
            loc2.setdefault((glob, loc), []).append((i, j))

    # Build reflection-invariant pair matrices in the 4 blocks!
    loc_pair_blks = {}
    for (glob, loc), items in loc2.items():
        # Average over items in local reflection orbit -> guaranteed block-diagonal in (pp, pm, mp, mm)!
        Mp_pp = np.zeros((d_pp, d_pp), dtype=np.float64)
        Mp_pm = np.zeros((U_pm.shape[1], U_pm.shape[1]), dtype=np.float64)
        Mm_mp = np.zeros((d_mp, d_mp), dtype=np.float64)
        Mm_mm = np.zeros((U_mm.shape[1], U_mm.shape[1]), dtype=np.float64)
        for i, j in items:
            op, om = pair_sparse_apply(n, reps_arr, i, j, U_all_p, U_all_m)
            Mp_pp += U_pp.T @ op[:, :d_pp]
            Mp_pm += U_pm.T @ op[:, d_pp:]
            Mm_mp += U_mp.T @ om[:, :d_mp]
            Mm_mm += U_mm.T @ om[:, d_mp:]
        inv_l = 1.0 / len(items)
        loc_pair_blks[(glob, loc)] = (Mp_pp * inv_l, Mp_pm * inv_l, Mm_mp * inv_l, Mm_mm * inv_l)

    # Also store individual pairs (needed for 3-body/4-body products of NN bonds!)
    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if tri_dist_sq(coords[i], coords[j]) == 1]
    print(f"KAG14 NN bonds = {len(nn_bonds)} (7 complete triangles), loc2 orbits = {len(loc2)} [{time.perf_counter()-t0:.1f}s]", flush=True)

    # H_0 = (2 / len(nn_bonds)) * sum_{nn_bonds} S_i . S_j
    H0 = [np.zeros_like(x) for x in next(iter(loc_pair_blks.values()))]
    for (glob, loc), items in loc2.items():
        if tri_dist_sq(coords[items[0][0]], coords[items[0][1]]) == 1:
            w = 2.0 * len(items) / len(nn_bonds)
            for b_i in range(4):
                H0[b_i] += w * loc_pair_blks[(glob, loc)][b_i]

    # 2-body dual diffs
    by_glob2 = {}
    for (glob, loc) in loc2:
        by_glob2.setdefault(glob, []).append((glob, loc))

    diffs = [[] for _ in range(4)]
    for glob, keys in by_glob2.items():
        if len(keys) > 1:
            ref = loc_pair_blks[keys[0]]
            for k in keys[1:]:
                cur = loc_pair_blks[k]
                for b_i in range(4):
                    diffs[b_i].append(cur[b_i] - ref[b_i])

    # Add 3-body and 4-body products of NN bonds (only 21 NN bonds -> 210 pairs of NN bonds, super fast!)
    nn_full_p, nn_full_m = {}, {}
    for i, j in nn_bonds:
        op, om = pair_sparse_apply(n, reps_arr, i, j, U_all_p, U_all_m)
        nn_full_p[(i, j)] = U_all_p.T @ op
        nn_full_m[(i, j)] = U_all_m.T @ om

    loc34 = {}
    for idx1 in range(len(nn_bonds)):
        p1 = nn_bonds[idx1]
        for idx2 in range(idx1 + 1, len(nn_bonds)):
            p2 = nn_bonds[idx2]
            sz = len({p1[0], p1[1], p2[0], p2[1]})
            if sz in (3, 4):
                pts = ((coords[p1[0]], coords[p1[1]]), (coords[p2[0]], coords[p2[1]]))
                glob = canonical_kagome(pts)
                rp1 = tuple(sorted((perm[p1[0]], perm[p1[1]])))
                rp2 = tuple(sorted((perm[p2[0]], perm[p2[1]])))
                loc = min(tuple(sorted((p1, p2))), tuple(sorted((rp1, rp2))))
                loc34.setdefault((sz, glob, loc), []).append((p1, p2))

    by_glob34 = {}
    for (sz, glob, loc), items in loc34.items():
        ap = np.zeros_like(nn_full_p[nn_bonds[0]])
        am = np.zeros_like(nn_full_m[nn_bonds[0]])
        for p1, p2 in items:
            ap += nn_full_p[p1] @ nn_full_p[p2]
            am += nn_full_m[p1] @ nn_full_m[p2]
        if sz == 3:
            ap = 0.5 * (ap + ap.T)
            am = 0.5 * (am + am.T)
        inv_l = 1.0 / len(items)
        ap *= inv_l
        am *= inv_l
        blks = (ap[:d_pp, :d_pp], ap[d_pp:, d_pp:], am[:d_mp, :d_mp], am[d_mp:, d_mp:])
        by_glob34.setdefault((sz, glob), []).append(blks)

    for (sz, glob), blk_list in by_glob34.items():
        if len(blk_list) > 1:
            ref = blk_list[0]
            for cur in blk_list[1:]:
                for b_i in range(4):
                    diffs[b_i].append(cur[b_i] - ref[b_i])

    n_ops = len(diffs[0])
    print(f"Total KAG14 dual ops (2b + NN-3b/4b): {n_ops} [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Optimize on GPU with Adam + cosine annealing!
    H0_t = [torch.tensor(h, dtype=torch.float64, device=device) for h in H0]
    D_t = [torch.tensor(np.stack(diffs[b_i], axis=0), dtype=torch.float64, device=device) for b_i in range(4)]
    y = torch.zeros(n_ops, dtype=torch.float64, device=device, requires_grad=True)
    opt = torch.optim.Adam([y], lr=0.04)
    steps = 400
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-4)

    best_lam = -1e9
    for step in range(steps):
        opt.zero_grad()
        evs = []
        for b_i in range(4):
            M = H0_t[b_i] + torch.tensordot(y, D_t[b_i], dims=([0], [0]))
            evs.append(torch.linalg.eigvalsh(M))
        all_e = torch.cat(evs, dim=0)
        lam_min = float(torch.min(all_e).item())
        if lam_min > best_lam:
            best_lam = lam_min
        beta = 30.0 + 300.0 * (step / steps)
        e0 = torch.min(all_e).detach()
        loss = -(e0 - torch.logsumexp(-beta * (all_e - e0), dim=0) / beta)
        loss.backward()
        opt.step()
        sched.step()
        if (step + 1) % 100 == 0:
            print(f"  step={step+1:3d}: best e0 >= {best_lam:.6f} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)

    print(f"FINAL KAG14 DUAL LOWER BOUND: e0 >= {best_lam:.6f} (target -0.454976) in {time.perf_counter()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
