"""Fast Translation + Point-Group + SU(2) Invariant Pauli-Word SOS (NPA) SDP
via exact disjoint-orbit ADMM!

Tests BOTH:
1. Square lattice (target a > -0.68)
2. Kagome lattice (target a > -0.454976)
"""
from __future__ import annotations

import itertools
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.linalg import eigh

S3_PERMS = list(itertools.permutations([1, 2, 3]))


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
    """Canonicalize a Pauli string modulo Space Group x S_3(spin axes)."""
    if not p_tuple:
        return ()
    if lattice == "square":
        ng = 8
        act = d4_action
        even_shift = False
    else:
        ng = 12
        act = d6_action
        even_shift = True

    # First canonicalize spatial geometry + spin-axis assignment
    best = None
    for g in range(ng):
        pts = [act(c[0], c[1], g) for c, _ in p_tuple]
        if even_shift:
            u0, v0 = min(pts)
            sx, sy = 2 * (u0 // 2), 2 * (v0 // 2)
        else:
            sx, sy = min(pts)
        spts = [(x - sx, y - sy) for x, y in pts]
        # Canonicalize spin labels by first appearance order (equivalent to S_3 quotient!)
        # Wait: sort by spatial coord first, then relabel first distinct spin -> 1, second -> 2, third -> 3!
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


def mul_pauli(
    p1: Tuple[Tuple[Tuple[int, int], int], ...],
    k1: int,
    p2: Tuple[Tuple[Tuple[int, int], int], ...],
    k2: int,
) -> Tuple[int, Tuple[Tuple[Tuple[int, int], int], ...]]:
    """Compute B1^dag B2 = (i^ph) * P_out where B1 = i^k1 P1, B2 = i^k2 P2."""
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
            # 1*2=i*3, 2*3=i*1, 3*1=i*2; reverse = -i
            if (ch1 == 1 and ch2 == 2) or (ch1 == 2 and ch2 == 3) or (ch1 == 3 and ch2 == 1):
                ph = (ph + 1) & 3
            else:
                ph = (ph + 3) & 3
            out[c] = 6 - ch1 - ch2
    return ph, tuple(sorted(out.items()))


def build_blocks_and_solve(lattice: str, sites: List[Tuple[int, int]], max_d2_2b: int, admm_iters: int = 2500):
    t0 = time.perf_counter()
    n = len(sites)

    def dist2(a, b):
        dx, dy = b[0] - a[0], b[1] - a[1]
        if lattice == "square":
            return dx * dx + dy * dy
        return dx * dx + dx * dy + dy * dy

    # Sector 0 (Scalar, signature (0,0,0)): I + {sigma_i^z sigma_j^z, sigma_i^x sigma_j^x, sigma_i^y sigma_j^y}
    # Wait: even cleaner, by S_3 symmetry include (I) + {X_i X_j, Y_i Y_j, Z_i Z_j} for nearby pairs!
    # Sector 1 (Vector-z, signature (0,1,1)): {Z_i} + {i X_i Y_j, i Y_i X_j} for nearby pairs!
    sec0 = [((), 0)]
    sec1 = [(((c, 3),), 0) for c in sites]

    for i in range(n):
        for j in range(i + 1, n):
            if dist2(sites[i], sites[j]) <= max_d2_2b:
                ci, cj = sites[i], sites[j]
                p_ij = (ci, cj) if ci < cj else (cj, ci)
                for ch in (1, 2, 3):
                    sec0.append((((p_ij[0], ch), (p_ij[1], ch)), 0))
                sec1.append((((ci, 1), (cj, 2)), 1))
                sec1.append((((ci, 2), (cj, 1)), 1))

    blocks = [sec0, sec1]
    dims = [len(b) for b in blocks]
    print(f"[{lattice}] N={n}, max_d2={max_d2_2b}, block dims={dims}", flush=True)

    # Identify canonical NN orbit
    if lattice == "square":
        nn_orb = canonical_pauli((((0, 0), 3), ((1, 0), 3)), lattice)
    else:
        nn_orb = canonical_pauli((((1, 0), 3), ((1, 1), 3)), lattice)
    id_orb = ()

    # Map every commuting entry (s, a, b) to (orbit_id, sign)
    orb_to_id: Dict[tuple, int] = {id_orb: 0, nn_orb: 1}
    # Store flat arrays per block for ultra-fast vectorized projection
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
    # Target b for non-identity orbits (oid >= 1): b[1] = 1.5 (NN bond), b[oid > 1] = 0.0
    b_target = np.zeros(n_orbs, dtype=np.float64)
    b_target[1] = 1.5
    inv_counts = np.zeros(n_orbs, dtype=np.float64)
    for o in range(1, n_orbs):
        if orb_counts[o] > 0:
            inv_counts[o] = 1.0 / orb_counts[o]

    # Precompute flat index arrays for fast bincount projection!
    flat_oids = []
    flat_sgns = []
    flat_mask = []
    for s in range(len(blocks)):
        oi = blk_orb_idx[s].ravel()
        sg = blk_sign[s].ravel()
        mk = oi >= 1  # non-identity commuting entries
        flat_oids.append(oi[mk])
        flat_sgns.append(sg[mk])
        flat_mask.append(mk)

    print(f"[{lattice}] Built {n_orbs} Pauli orbits in {time.perf_counter()-t0:.2f}s. Running ADMM...", flush=True)

    # ADMM to minimize sum_s Tr(X_s) subject to A(X) = b_target (oid >= 1), X_s >= 0!
    # Standard ADMM splitting: min f(X) + I_{aff}(Z) s.t. X = Z
    # where f(X) = sum_s Tr(X_s) + I_{PSD}(X_s).
    # X-update: prox_{f / rho}(Z - U) = proj_PSD(Z - U - (1/rho) I)
    # Z-update: proj_{aff}(X + U)
    # U-update: U <- U + X - Z
    rho = 10.0
    X = [np.zeros((m, m), dtype=np.float64) for m in dims]
    Z = [np.zeros((m, m), dtype=np.float64) for m in dims]
    U = [np.zeros((m, m), dtype=np.float64) for m in dims]
    eyes = [np.eye(m, dtype=np.float64) for m in dims]

    for it in range(1, admm_iters + 1):
        # X-update (PSD projection with trace cost 1/rho)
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

        # Z-update (exact O(m^2) disjoint-orbit affine projection of X + U)
        V = [X[s] + U[s] for s in range(len(blocks))]
        sums = np.zeros(n_orbs, dtype=np.float64)
        for s in range(len(blocks)):
            vf = V[s].ravel()[flat_mask[s]]
            sums += np.bincount(flat_oids[s], weights=flat_sgns[s] * vf, minlength=n_orbs)
        delta = (sums - b_target) * inv_counts
        delta[0] = 0.0  # identity orbit is unconstrained (it's the objective!)

        p_res = 0.0
        for s in range(len(blocks)):
            vf = V[s].ravel().copy()
            vf[flat_mask[s]] -= flat_sgns[s] * delta[flat_oids[s]]
            Z[s] = vf.reshape(dims[s], dims[s])
            diff = X[s] - Z[s]
            U[s] += diff
            p_res += float(np.sum(diff * diff))

        if it % 500 == 0 or it == admm_iters:
            tr_val = sum(float(np.trace(X[s])) for s in range(len(blocks)))
            # Check exact constraint residual on X
            xsums = np.zeros(n_orbs, dtype=np.float64)
            for s in range(len(blocks)):
                xf = X[s].ravel()[flat_mask[s]]
                xsums += np.bincount(flat_oids[s], weights=flat_sgns[s] * xf, minlength=n_orbs)
            c_err = float(np.max(np.abs(xsums[1:] - b_target[1:])))
            print(f"  [{lattice}] it={it:4d}: e0 >= {-tr_val:.6f}  |X-Z|={np.sqrt(p_res):.2e}  max_eq_err={c_err:.2e} [{time.perf_counter()-t0:.1f}s]", flush=True)


def main():
    # 1. Square lattice: 4x4 patch (16 sites) with pairs up to d^2 <= 2
    sq_sites = [(x, y) for x in range(4) for y in range(4)]
    build_blocks_and_solve("square", sq_sites, max_d2_2b=2, admm_iters=2000)

    # 2. Kagome lattice: 18-site patch (David star + 6 more sites, or 2x3 unit cells = 18 sites)
    kag_sites = [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
        (3, -1), (3, 0), (2, 1), (1, 2), (0, 3), (-1, 3),
    ]
    build_blocks_and_solve("kagome", kag_sites, max_d2_2b=3, admm_iters=2000)


if __name__ == "__main__":
    main()
