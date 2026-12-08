"""Fast probe of the 15-site D_3-symmetric 3-hexagon Kagome cluster with
translation + D_6 invariant 2-body dual operators!

15 sites: 3 hexagons around the central up-triangle (1,0), (0,1), (1,1):
  Hex(0,0): (1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)
  Hex(2,0): (1,0),(1,1),(2,1),(3,0),(3,-1),(2,-1)
  Hex(0,2): (0,1),(1,1),(1,2),(0,3),(-1,3),(-1,2)
Union has 15 sites, exact D_3 symmetry (order 6), 21 NN bonds (or 3 full hexagons + central tri)!
Wait: let's check how many NN bonds and what the bare + 2-body dual bound is!
"""
from __future__ import annotations

import time
from itertools import combinations
from typing import Dict, List, Tuple

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize

# 15-site 3-hexagon cluster (D_3 symmetry around center of up-triangle (1,0)-(0,1)-(1,1))
KAG15 = sorted(set([
    (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
    (1, 0), (1, 1), (2, 1), (3, 0), (3, -1), (2, -1),
    (0, 1), (1, 1), (1, 2), (0, 3), (-1, 3), (-1, 2),
]))
assert len(KAG15) == 15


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


def local_sym_kagome(coords):
    cset = set(coords)
    syms = []
    for g in range(12):
        img = [d6_action(u, v, g) for (u, v) in coords]
        u0, v0 = min(coords)
        iu0, iv0 = min(img)
        du, dv = u0 - iu0, v0 - iv0
        if du % 2 != 0 or dv % 2 != 0:
            continue
        if set((u + du, v + dv) for (u, v) in img) == cset:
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


def tri_dist_sq(p1, p2):
    du = p2[0] - p1[0]
    dv = p2[1] - p1[1]
    return du * du + du * dv + dv * dv


def build_sparse_pair_sz_half(n: int, states: np.ndarray, i: int, j: int) -> csr_matrix:
    dim = len(states)
    bi = (states >> i) & 1
    bj = (states >> j) & 1
    same = (bi == bj)
    dval = np.where(same, 0.25, -0.25)
    diff_idx = np.nonzero(~same)[0]
    flipped = states[diff_idx] ^ ((1 << i) | (1 << j))
    target_idx = np.searchsorted(states, flipped)
    rows = np.concatenate([np.arange(dim, dtype=np.int32), diff_idx.astype(np.int32)])
    cols = np.concatenate([np.arange(dim, dtype=np.int32), target_idx.astype(np.int32)])
    vals = np.concatenate([dval, np.full(len(diff_idx), 0.5, dtype=np.float64)])
    return csr_matrix((vals, (rows, cols)), shape=(dim, dim))


def main():
    t0 = time.perf_counter()
    coords = KAG15
    n = len(coords)
    syms = local_sym_kagome(coords)
    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if tri_dist_sq(coords[i], coords[j]) == 1]
    print(f"KAG15: n={n}, |local_sym|={len(syms)}, nn_bonds={len(nn_bonds)}", flush=True)

    # S_z = +1/2 sector (7 ones out of 15): dim = C(15, 7) = 6435
    states = []
    for comb in combinations(range(n), 7):
        s = 0
        for b in comb:
            s |= (1 << b)
        states.append(s)
    states = np.array(sorted(states), dtype=np.int32)
    dim = len(states)
    print(f"S_z=+1/2 dim={dim}", flush=True)

    # Build sparse pair matrices for all pairs
    pairs = {}
    for i in range(n):
        for j in range(i + 1, n):
            pairs[(i, j)] = build_sparse_pair_sz_half(n, states, i, j)

    # H_0 = (2 / len(nn_bonds)) * sum_{nn_bonds} S_i . S_j
    H0 = sum(pairs[p] for p in nn_bonds) * (2.0 / len(nn_bonds))
    e_bare = float(eigsh(H0, k=1, which="SA", return_eigenvectors=False)[0])
    print(f"Bare KAG15 (uniform NN): e0 >= {e_bare:.6f} [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Group 2-body operators by local D_3 orbit and global Kagome orbit
    loc2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            pts = ((coords[i], coords[j]),)
            loc = canonical_local(pts, syms)
            glob = canonical_kagome(pts)
            loc2.setdefault((glob, loc), []).append((i, j))

    by_glob2 = {}
    for (glob, loc), items in loc2.items():
        by_glob2.setdefault(glob, []).append(items)

    diffs = []
    for glob, loc_lists in by_glob2.items():
        if len(loc_lists) > 1:
            ref = sum(pairs[p] for p in loc_lists[0]) / len(loc_lists[0])
            for items in loc_lists[1:]:
                cur = sum(pairs[p] for p in items) / len(items)
                diffs.append(cur - ref)

    n_ops = len(diffs)
    print(f"KAG15 2-body D_3-symmetrized dual ops: {n_ops}", flush=True)

    # Optimize via smooth logsumexp + sparse eigsh(k=12) + L-BFGS-B!
    best_lam = -1e9
    best_y = np.zeros(n_ops)
    y_cur = np.zeros(n_ops)

    for beta, maxit in [(40.0, 25), (200.0, 35), (800.0, 40)]:
        def obj_and_grad(y):
            nonlocal best_lam, best_y
            M = H0.copy()
            for m_i, ym in enumerate(y):
                if ym != 0.0:
                    M = M + ym * diffs[m_i]
            ev, vec = eigsh(M, k=10, which="SA", tol=1e-7)
            e0 = float(np.min(ev))
            if e0 > best_lam:
                best_lam = e0
                best_y = y.copy()
            z = -beta * (ev - e0)
            ez = np.exp(z)
            Z = float(np.sum(ez))
            val = -(e0 - np.log(Z) / beta)
            w = ez / Z
            grad = np.zeros(n_ops)
            for m_i in range(n_ops):
                Dm = diffs[m_i]
                g_val = 0.0
                for r in range(len(ev)):
                    if w[r] > 1e-12:
                        vr = vec[:, r]
                        g_val += w[r] * float(vr @ (Dm @ vr))
                grad[m_i] = -g_val
            return val, grad

        res = minimize(obj_and_grad, y_cur, method="L-BFGS-B", jac=True, options={"maxiter": maxit, "ftol": 1e-11})
        y_cur = res.x
        print(f"  beta={beta:5.1f} nit={res.nit:2d}: best e0 >= {best_lam:.6f} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
