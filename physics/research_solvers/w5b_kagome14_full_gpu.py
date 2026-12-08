"""FP32-accelerated + FP64-polished GPU dual optimizer on 14-site Kagome cluster
(David Star + 1 triangle = 7 complete triangles, reflection-symmetric).
Includes ALL 2-body + ALL (d^2 <= 3) 3-body and 4-body SU(2)-invariant dual operators!
Target: e_0 > -0.454976!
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
    dim = len(reps_arr)
    mask = (1 << n) - 1
    msb = 1 << (n - 1)

    def apply_perm(s: int) -> int:
        out = 0
        for i in range(n):
            if (s >> i) & 1:
                out |= (1 << perm[i])
        return out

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


def pair_sparse_apply_gpu(n: int, reps_arr: np.ndarray, i: int, j: int, U_p_t, U_m_t, device):
    mask = (1 << n) - 1
    msb = 1 << (n - 1)
    bi = (reps_arr >> i) & 1
    bj = (reps_arr >> j) & 1
    same = (bi == bj)
    dval = torch.tensor(np.where(same, 0.25, -0.25), dtype=torch.float32, device=device)[:, None]
    diff_idx = np.nonzero(~same)[0]
    flipped = reps_arr[diff_idx] ^ ((1 << i) | (1 << j))
    is_hi = (flipped & msb) != 0
    canon = np.where(is_hi, flipped ^ mask, flipped)
    target_idx = torch.tensor(np.searchsorted(reps_arr, canon), dtype=torch.long, device=device)
    diff_t = torch.tensor(diff_idx, dtype=torch.long, device=device)
    sgn_m = torch.tensor(np.where(is_hi, -0.5, 0.5), dtype=torch.float32, device=device)[:, None]

    out_p = dval * U_p_t
    out_p.index_add_(0, diff_t, 0.5 * U_p_t[target_idx])
    out_m = dval * U_m_t
    out_m.index_add_(0, diff_t, sgn_m * U_m_t[target_idx])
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
    d_pp, d_pm = U_pp.shape[1], U_pm.shape[1]
    d_mp, d_mm = U_mp.shape[1], U_mm.shape[1]
    print(f"KAG14 block dims: [{d_pp}, {d_pm}, {d_mp}, {d_mm}] (device={device})", flush=True)

    U_all_p = torch.tensor(np.hstack([U_pp, U_pm]), dtype=torch.float32, device=device)
    U_all_m = torch.tensor(np.hstack([U_mp, U_mm]), dtype=torch.float32, device=device)

    # Precompute ALL pair matrices on GPU in float32 (takes < 0.5s on GPU!!)
    pair_p, pair_m = {}, {}
    for i in range(n):
        for j in range(i + 1, n):
            op, om = pair_sparse_apply_gpu(n, reps_arr, i, j, U_all_p, U_all_m, device)
            pair_p[(i, j)] = (U_all_p.T @ op)
            pair_m[(i, j)] = (U_all_m.T @ om)
    print(f"Precomputed all {len(pair_p)} pair matrices on GPU in {time.perf_counter()-t0:.1f}s", flush=True)

    # H_0 = (2/21) * sum_{21 NN bonds} S_i . S_j
    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if tri_dist_sq(coords[i], coords[j]) == 1]
    assert len(nn_bonds) == 21
    H0_p = sum(pair_p[p] for p in nn_bonds) * (2.0 / 21.0)
    H0_m = sum(pair_m[p] for p in nn_bonds) * (2.0 / 21.0)
    H0 = [
        H0_p[:d_pp, :d_pp].clone(),
        H0_p[d_pp:, d_pp:].clone(),
        H0_m[:d_mp, :d_mp].clone(),
        H0_m[d_mp:, d_mp:].clone(),
    ]

    # Build reflection-symmetrized 2-body, 3-body (d1<=3, d2<=3), and 4-body (d1<=3, d2<=3) dual operators!
    diffs = [[] for _ in range(4)]
    op_specs = []

    # 1) 2-body
    loc2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            rp = tuple(sorted((perm[i], perm[j])))
            loc = min((i, j), rp)
            glob = canonical_kagome(((coords[i], coords[j]),))
            loc2.setdefault((glob, loc), []).append((i, j))
    by_glob2 = {}
    for (glob, loc), items in loc2.items():
        ap = sum(pair_p[p] for p in items) / len(items)
        am = sum(pair_m[p] for p in items) / len(items)
        blks = (ap[:d_pp, :d_pp], ap[d_pp:, d_pp:], am[:d_mp, :d_mp], am[d_mp:, d_mp:])
        by_glob2.setdefault(glob, []).append((items, blks))
    for glob, lst in by_glob2.items():
        if len(lst) > 1:
            ref_it, ref_b = lst[0]
            for cur_it, cur_b in lst[1:]:
                for bi in range(4):
                    diffs[bi].append((cur_b[bi] - ref_b[bi]).cpu())
                op_specs.append(("2b", [list(p) for p in cur_it], [list(p) for p in ref_it]))

    # 2) 3-body and 4-body where both pairs have dist^2 <= 3 (NN + NNN!)
    short_pairs = [(i, j) for (i, j) in pair_p if tri_dist_sq(coords[i], coords[j]) <= 3]
    print(f"Short pairs (d^2<=3): {len(short_pairs)}", flush=True)
    loc34 = {}
    for idx1 in range(len(short_pairs)):
        p1 = short_pairs[idx1]
        for idx2 in range(idx1 + 1, len(short_pairs)):
            p2 = short_pairs[idx2]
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
        ap = torch.zeros_like(H0_p)
        am = torch.zeros_like(H0_m)
        for p1, p2 in items:
            ap += pair_p[p1] @ pair_p[p2]
            am += pair_m[p1] @ pair_m[p2]
        if sz == 3:
            ap = 0.5 * (ap + ap.T)
            am = 0.5 * (am + am.T)
        inv_l = 1.0 / len(items)
        ap *= inv_l
        am *= inv_l
        blks = (ap[:d_pp, :d_pp].cpu(), ap[d_pp:, d_pp:].cpu(), am[:d_mp, :d_mp].cpu(), am[d_mp:, d_mp:].cpu())
        by_glob34.setdefault((sz, glob), []).append((items, blks))

    for (sz, glob), lst in by_glob34.items():
        if len(lst) > 1:
            ref_it, ref_b = lst[0]
            tag = "3b" if sz == 3 else "4b"
            for cur_it, cur_b in lst[1:]:
                for bi in range(4):
                    diffs[bi].append(cur_b[bi] - ref_b[bi])
                op_specs.append((tag, [[list(a), list(b)] for a, b in cur_it], [[list(a), list(b)] for a, b in ref_it]))

    # Free pair_p, pair_m from GPU
    del pair_p, pair_m, H0_p, H0_m, U_all_p, U_all_m
    torch.cuda.empty_cache()

    n_ops = len(diffs[0])
    print(f"Total KAG14 dual ops (2b + d^2<=3 3b/4b): {n_ops} [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Move stacked float32 tensors to GPU (~4 * n_ops * 860^2 * 4 bytes; if > 6GB, keep on GPU as float16 or chunk!)
    mem_gb = 4 * n_ops * (868 * 868) * 4 / 1e9
    print(f"Stacked float32 tensor size: {mem_gb:.2f} GB", flush=True)
    D_t = [torch.stack(diffs[bi], dim=0).to(device) for bi in range(4)]
    H0_t = [h.to(device) for h in H0]

    y = torch.zeros(n_ops, dtype=torch.float32, device=device, requires_grad=True)
    opt = torch.optim.Adam([y], lr=0.03)
    steps = 1200
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-4)

    best_lam = -1e9
    best_y = None
    for step in range(steps):
        opt.zero_grad()
        evs = []
        for bi in range(4):
            M = H0_t[bi] + torch.tensordot(y, D_t[bi], dims=([0], [0]))
            M = 0.5 * (M + M.T)
            evs.append(torch.linalg.eigvalsh(M))
        all_e = torch.cat(evs, dim=0)
        lam_min = float(torch.min(all_e).item())
        if lam_min > best_lam:
            best_lam = lam_min
            best_y = y.detach().cpu().numpy().copy()
        beta = 30.0 + 500.0 * (step / steps)
        e0 = torch.min(all_e).detach()
        loss = -(e0 - torch.logsumexp(-beta * (all_e - e0), dim=0) / beta)
        loss.backward()
        opt.step()
        sched.step()
        if (step + 1) % 200 == 0:
            print(f"  step={step+1:4d}: best e0 >= {best_lam:.6f} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Verify in float64!
    y_f64 = torch.tensor(best_y, dtype=torch.float64, device=device)
    lam_f64 = 1e9
    for bi in range(4):
        M = H0_t[bi].double() + torch.tensordot(y_f64, D_t[bi].double(), dims=([0], [0]))
        M = 0.5 * (M + M.T)
        ev = float(torch.linalg.eigvalsh(M)[0].item())
        lam_f64 = min(lam_f64, ev)
    print(f"FINAL KAG14 FULL DUAL LOWER BOUND (fp64): e0 >= {lam_f64:.6f} (target -0.454976) in {time.perf_counter()-t0:.1f}s", flush=True)

    out = {
        "lattice": "kagome",
        "cluster_name": "kag_14_david_star_plus_tri",
        "coords": [list(c) for c in coords],
        "nn_bonds": [list(p) for p in nn_bonds],
        "op_specs": op_specs,
        "y_float": [float(v) for v in best_y],
        "lam_float": float(lam_f64),
    }
    (OUT_DIR / "kagome14_best.json").write_text(json.dumps(out))


if __name__ == "__main__":
    main()
