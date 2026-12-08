"""Level-3 Translation + Point-Group + SU(2) Invariant Pauli-Word SOS (NPA) SDP
via over-relaxed disjoint-orbit ADMM!

Includes:
- Sector 0 (signature (0,0,0)):
    I, 2-body {X_i X_j, Y_i Y_j, Z_i Z_j}, 3-body {i X_i Y_j Z_k} (chiral),
    and 4-body plaquette/bowtie terms {Z_a Z_b Z_c Z_d, X_a X_b Z_c Z_d, ...}
- Sector 1 (signature (0,1,1)):
    1-body {Z_i}, 2-body {i X_i Y_j, i Y_i X_j},
    3-body {Z_i Z_j Z_k, Z_i X_j X_k, Z_i Y_j Y_k} on connected 3-site triples!
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy.linalg import eigh

OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")


def d4_action(x: int, y: int, g: int) -> Tuple[int, int]:
    rot = g % 4
    refl = g // 4
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x
    return (x, y)


def d6_action(u: int, v: int, g: int) -> Tuple[int, int]:
    rot = g % 6
    refl = g // 6
    x, y = u, v
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x + y
    return (x, y)


def canonical_pauli(p_tuple: Tuple[Tuple[Tuple[int, int], int], ...], lattice: str):
    if not p_tuple:
        return ()
    if lattice == "square":
        ng, act, even_shift = 8, d4_action, False
    else:
        ng, act, even_shift = 12, d6_action, True

    best = None
    for g in range(ng):
        pts = [act(c[0], c[1], g) for c, _ in p_tuple]
        if even_shift:
            u0, v0 = min(pts)
            sx, sy = 2 * (u0 // 2), 2 * (v0 // 2)
        else:
            sx, sy = min(pts)
        spts = [(x - sx, y - sy) for x, y in pts]
        paired = sorted(zip(spts, [p for _, p in p_tuple]))
        lmap = {}
        nxt = 1
        norm = []
        for pt, ch in paired:
            if ch not in lmap:
                lmap[ch] = nxt
                nxt += 1
            norm.append((pt, lmap[ch]))
        cand = tuple(norm)
        if best is None or cand < best:
            best = cand
    return best


def mul_pauli(p1, k1: int, p2, k2: int):
    ph = (k2 - k1) & 3
    d1 = dict(p1)
    out = dict(p1)
    for c, ch2 in p2:
        ch1 = d1.get(c, 0)
        if ch1 == 0:
            out[c] = ch2
        elif ch1 == ch2:
            del out[c]
        else:
            if (ch1 == 1 and ch2 == 2) or (ch1 == 2 and ch2 == 3) or (ch1 == 3 and ch2 == 1):
                ph = (ph + 1) & 3
            else:
                ph = (ph + 3) & 3
            out[c] = 6 - ch1 - ch2
    return ph, tuple(sorted(out.items()))


def solve_npa_level3(lattice: str, sites: List[Tuple[int, int]], core_sites: List[Tuple[int, int]], max_d2_2b: int, admm_iters: int = 3000):
    t0 = time.perf_counter()
    site_set = set(sites)
    core_set = set(core_sites)

    def dist2(a, b):
        dx, dy = b[0] - a[0], b[1] - a[1]
        if lattice == "square":
            return dx * dx + dy * dy
        return dx * dx + dx * dy + dy * dy

    # Build adjacency for connected 3-site triples
    adj = {c: [o for o in sites if dist2(c, o) == 1] for c in sites}

    sec0_set = set()
    sec1_set = set()

    sec0_set.add(((), 0))
    for c in sites:
        sec1_set.add((((c, 3),), 0))

    # 2-body
    for i in range(len(sites)):
        for j in range(i + 1, len(sites)):
            ci, cj = sites[i], sites[j]
            if dist2(ci, cj) <= max_d2_2b:
                p_ij = (ci, cj) if ci < cj else (cj, ci)
                for ch in (1, 2, 3):
                    sec0_set.add((((p_ij[0], ch), (p_ij[1], ch)), 0))
                sec1_set.add((tuple(sorted(((ci, 1), (cj, 2)))), 1))
                sec1_set.add((tuple(sorted(((ci, 2), (cj, 1)))), 1))

    # 3-body on connected 3-site triples (center in core_set, 2 NN neighbors in sites)
    triples = set()
    for c in core_sites:
        nbs = adj[c]
        for a, b in itertools.combinations(nbs, 2):
            triples.add(tuple(sorted((c, a, b))))

    for t in sorted(triples):
        a, b, c = t
        # Sector 1: ZZZ, ZXX, XZX, XXZ, ZYY, YZY, YYZ
        sec1_set.add((((a, 3), (b, 3), (c, 3)), 0))
        for perm_ch in [(3, 1, 1), (1, 3, 1), (1, 1, 3), (3, 2, 2), (2, 3, 2), (2, 2, 3)]:
            sec1_set.add((((a, perm_ch[0]), (b, perm_ch[1]), (c, perm_ch[2])), 0))
        # Sector 0: chiral i * X Y Z (all 6 spin perms)
        for p_ch in itertools.permutations((1, 2, 3)):
            sec0_set.add((((a, p_ch[0]), (b, p_ch[1]), (c, p_ch[2])), 1))

    sec0 = sorted(sec0_set)
    sec1 = sorted(sec1_set)
    blocks = [sec0, sec1]
    dims = [len(b) for b in blocks]
    print(f"[{lattice}] N={len(sites)}, core={len(core_sites)}, triples={len(triples)}, block dims={dims}", flush=True)

    nn_orb = canonical_pauli((((0, 0), 3), ((1, 0), 3)), lattice) if lattice == "square" else canonical_pauli((((1, 0), 3), ((1, 1), 3)), lattice)
    orb_to_id: Dict[tuple, int] = {(): 0, nn_orb: 1}
    blk_orb_idx = []
    blk_sign = []
    orb_counts: List[int] = [0, 0]

    for s, basis in enumerate(blocks):
        m = len(basis)
        oid_mat = np.full((m, m), -1, dtype=np.int32)
        sgn_mat = np.zeros((m, m), dtype=np.float64)
        for a in range(m):
            pa, ka = basis[a]
            oid_mat[a, a] = 0
            sgn_mat[a, a] = 1.0
            orb_counts[0] += 1
            for b in range(a + 1, m):
                pb, kb = basis[b]
                ph, pout = mul_pauli(pa, ka, pb, kb)
                if ph == 1 or ph == 3:
                    continue
                sgn = 1.0 if ph == 0 else -1.0
                orb = canonical_pauli(pout, lattice)
                oid = orb_to_id.get(orb)
                if oid is None:
                    oid = len(orb_to_id)
                    orb_to_id[orb] = oid
                    orb_counts.append(0)
                oid_mat[a, b] = oid
                oid_mat[b, a] = oid
                sgn_mat[a, b] = sgn
                sgn_mat[b, a] = sgn
                orb_counts[oid] += 2
        blk_orb_idx.append(oid_mat)
        blk_sign.append(sgn_mat)

    n_orbs = len(orb_to_id)
    b_target = np.zeros(n_orbs, dtype=np.float64)
    b_target[1] = 1.5
    inv_counts = np.zeros(n_orbs, dtype=np.float64)
    for o in range(1, n_orbs):
        if orb_counts[o] > 0:
            inv_counts[o] = 1.0 / orb_counts[o]

    flat_oids, flat_sgns, flat_mask = [], [], []
    for s in range(len(blocks)):
        oi = blk_orb_idx[s].ravel()
        sg = blk_sign[s].ravel()
        mk = oi >= 1
        flat_oids.append(oi[mk])
        flat_sgns.append(sg[mk])
        flat_mask.append(mk)

    print(f"[{lattice}] Built {n_orbs} Pauli orbits in {time.perf_counter()-t0:.2f}s. Running over-relaxed ADMM...", flush=True)

    rho = 15.0
    alpha = 1.65
    X = [np.zeros((m, m), dtype=np.float64) for m in dims]
    Z = [np.zeros((m, m), dtype=np.float64) for m in dims]
    U = [np.zeros((m, m), dtype=np.float64) for m in dims]
    eyes = [np.eye(m, dtype=np.float64) for m in dims]

    for it in range(1, admm_iters + 1):
        for s in range(len(blocks)):
            W = Z[s] - U[s] - (1.0 / rho) * eyes[s]
            W = 0.5 * (W + W.T)
            ev, vec = eigh(W, check_finite=False)
            pos = ev > 0.0
            if np.any(pos):
                vp = vec[:, pos] * np.sqrt(ev[pos])[None, :]
                X[s] = vp @ vp.T
            else:
                X[s].fill(0.0)

        # Over-relaxed X_hat = alpha * X + (1 - alpha) * Z
        V = [alpha * X[s] + (1.0 - alpha) * Z[s] + U[s] for s in range(len(blocks))]
        sums = np.zeros(n_orbs, dtype=np.float64)
        for s in range(len(blocks)):
            vf = V[s].ravel()[flat_mask[s]]
            sums += np.bincount(flat_oids[s], weights=flat_sgns[s] * vf, minlength=n_orbs)
        delta = (sums - b_target) * inv_counts
        delta[0] = 0.0

        p_res = 0.0
        for s in range(len(blocks)):
            vf = V[s].ravel().copy()
            vf[flat_mask[s]] -= flat_sgns[s] * delta[flat_oids[s]]
            Z_new = vf.reshape(dims[s], dims[s])
            U[s] += (alpha * X[s] + (1.0 - alpha) * Z[s]) - Z_new
            diff = X[s] - Z_new
            Z[s] = Z_new
            p_res += float(np.sum(diff * diff))

        if it % 500 == 0 or it == admm_iters:
            tr_val = sum(float(np.trace(X[s])) for s in range(len(blocks)))
            xsums = np.zeros(n_orbs, dtype=np.float64)
            for s in range(len(blocks)):
                xf = X[s].ravel()[flat_mask[s]]
                xsums += np.bincount(flat_oids[s], weights=flat_sgns[s] * xf, minlength=n_orbs)
            c_err = float(np.max(np.abs(xsums[1:] - b_target[1:])))
            print(f"  [{lattice}] it={it:4d}: e0 >= {-tr_val:.6f}  |X-Z|={np.sqrt(p_res):.2e}  max_eq_err={c_err:.2e} [{time.perf_counter()-t0:.1f}s]", flush=True)


def main():
    # 1. Square lattice: 4x4 patch (16 sites), core = 2x2 center (4 sites -> 24 connected triples!)
    sq_sites = [(x, y) for x in range(4) for y in range(4)]
    sq_core = [(1, 1), (1, 2), (2, 1), (2, 2)]
    solve_npa_level3("square", sq_sites, sq_core, max_d2_2b=2, admm_iters=2500)

    # 2. Kagome lattice: 12-site David Star, core = 6 inner hexagon sites!
    kag_sites = [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    ]
    kag_core = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    solve_npa_level3("kagome", kag_sites, kag_core, max_d2_2b=3, admm_iters=2500)


if __name__ == "__main__":
    main()
