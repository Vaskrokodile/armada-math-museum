#!/usr/bin/env python3
"""Certified rigorous enclosure for the ground-state energy per site e_0 of the
spin-1/2 Heisenberg antiferromagnet on the triangular lattice.

Method:
  - Lower bound: translation- and D_6-invariant dual SOS/RDM certificate on the
    12-site (3x4) triangular cluster (discovered via Armada V6 spec_comb_25m).
    We construct the exact integer operator
      A_int = 32 * D_Y * (H_0 + sum_m (k_m / D_Y) D_m - a * I)
    in both spin-flip parity blocks (X = +1 and X = -1) of the S_z = 0 sector
    (each 462 x 462). By SU(2) invariance of H_0 and every D_m, positivity of
    both S_z = 0 blocks implies A_int > 0 on the entire 2^12-dimensional Hilbert
    space. Positivity is certified in 100% exact arbitrary-precision integer
    arithmetic (zero floats trusted): numpy.linalg.cholesky is used only as an
    untrusted hint to produce an integer matrix L_int (scaled by Q = 2^28),
    L_int @ L_int.T is computed exactly via 2-limb int64 decomposition with
    explicit overflow assertions, and
      E_int = Q^2 * A_int - S * (L_int @ L_int.T)
    is verified in exact Python arbitrary-precision int arithmetic to be strictly
    diagonally dominant (E_ii > sum_{j != i} |E_ij|). By Gershgorin's Circle
    Theorem, E_int > 0, hence A_int > 0 rigorously.
  - Upper bound: elementary nearest-neighbour singlet dimer covering e_0 <= -3/8.
"""
import base64
import json
import zlib
from fractions import Fraction
from itertools import combinations
import numpy as np

COORDS = [[0,0],[0,1],[0,2],[0,3],[1,0],[1,1],[1,2],[1,3],[2,0],[2,1],[2,2],[2,3]]
H0_BONDS = [[0,4],[0,1],[1,4]]
D_Y = 10000
P_A = -5955
OPS_ZLIB_B64 = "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"


def d6_action(u, v, g):
    rot = g % 6
    refl = g // 6
    x, y = u, v
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x + y
    return (x, y)


def canonical_orbit_rep(pts_groups):
    best = None
    for g in range(12):
        t_groups = []
        all_pts = []
        for grp in pts_groups:
            tg = [d6_action(u, v, g) for (u, v) in grp]
            t_groups.append(tg)
            all_pts.extend(tg)
        u0, v0 = min(all_pts)
        norm_groups = tuple(sorted(
            tuple(sorted((u - u0, v - v0) for (u, v) in tg))
            for tg in t_groups
        ))
        if best is None or norm_groups < best:
            best = norm_groups
    return best


def add_pair(M, idx, d, t, v, coeff):
    M[idx, idx] += coeff * d
    M[idx, t] += coeff * v


def add_prod(M, idx, dA, tA, vA, dB, tB, vB, coeff, sym=False):
    val1 = coeff * (dA * dB)
    val2 = coeff * (dA * vB)
    val3 = coeff * (vA * dB[tA])
    c4 = tB[tA]
    val4 = coeff * (vA * vB[tA])
    M[idx, idx] += val1
    M[idx, tB] += val2
    M[idx, tA] += val3
    M[idx, c4] += val4
    if sym:
        M[idx, idx] += val1
        M[tB, idx] += val2
        M[tA, idx] += val3
        M[c4, idx] += val4


def certify_psd_exact(A_int, S):
    dim = A_int.shape[0]
    assert np.array_equal(A_int, A_int.T)
    B = 1 << 14
    Q = B * B
    Q2 = Q * Q
    B2 = B * B

    A_f = A_int.astype(np.float64) / float(S)
    min_ev = float(np.linalg.eigvalsh(A_f)[0])
    assert min_ev > 0.0
    L_f = np.linalg.cholesky(A_f - (0.5 * min_ev) * np.eye(dim))
    L_int = np.round(L_f * float(Q)).astype(np.int64)

    L_hi = L_int // B
    L_lo = L_int - L_hi * B
    max_limb = max(int(np.max(np.abs(L_hi))), int(np.max(np.abs(L_lo))))
    assert dim * max_limb * max_limb < (1 << 60)

    P_hh = L_hi @ L_hi.T
    P_hl = L_hi @ L_lo.T
    P_mid = P_hl + P_hl.T
    P_ll = L_lo @ L_lo.T

    for i in range(dim):
        a_row = A_int[i].tolist()
        hh_row = P_hh[i].tolist()
        mid_row = P_mid[i].tolist()
        ll_row = P_ll[i].tolist()
        off_sum = 0
        e_ii = 0
        for j in range(dim):
            gram_ij = hh_row[j] * B2 + mid_row[j] * B + ll_row[j]
            e_ij = Q2 * a_row[j] - S * gram_ij
            if i == j:
                e_ii = e_ij
            else:
                off_sum += abs(e_ij)
        assert e_ii > off_sum


def verify_and_certify():
    n = len(COORDS)
    assert n == 12
    nn_dirs = set()
    for (i, j) in H0_BONDS:
        du = COORDS[j][0] - COORDS[i][0]
        dv = COORDS[j][1] - COORDS[i][1]
        if (du, dv) < (0, 0):
            du, dv = -du, -dv
        nn_dirs.add((du, dv))
    assert nn_dirs == {(1, 0), (0, 1), (1, -1)}

    ops = json.loads(zlib.decompress(base64.b64decode(OPS_ZLIB_B64)).decode("ascii"))
    for row in ops:
        tag = row[0]
        if tag == 0:
            _, i, j, ri, rj, _ = row
            assert i < j and ri < rj
            assert canonical_orbit_rep(((COORDS[i], COORDS[j]),)) == canonical_orbit_rep(((COORDS[ri], COORDS[rj]),))
        else:
            _, i, j, k, l, ri, rj, rk, rl, _ = row
            assert i < j and k < l and ri < rj and rk < rl
            expected_sz = 3 if tag == 1 else 4
            assert len({i, j, k, l}) == expected_sz and len({ri, rj, rk, rl}) == expected_sz
            o1 = canonical_orbit_rep(((COORDS[i], COORDS[j]), (COORDS[k], COORDS[l])))
            o2 = canonical_orbit_rep(((COORDS[ri], COORDS[rj]), (COORDS[rk], COORDS[rl])))
            assert o1 == o2

    half = n // 2
    mask = (1 << n) - 1
    msb = 1 << (n - 1)
    reps = []
    for comb in combinations(range(n - 1), half):
        s = 0
        for bit in comb:
            s |= (1 << bit)
        reps.append(s)
    reps_arr = np.array(reps, dtype=np.int32)
    reps_arr.sort()
    dim = len(reps_arr)
    assert dim == 462
    idx = np.arange(dim, dtype=np.int32)

    sp_ops = {}
    for i in range(n):
        bi = (reps_arr >> i) & 1
        for j in range(i + 1, n):
            bj = (reps_arr >> j) & 1
            same = (bi == bj)
            d = np.where(same, 1, -1).astype(np.int64)
            t = np.arange(dim, dtype=np.int32)
            vp = np.zeros(dim, dtype=np.int64)
            vm = np.zeros(dim, dtype=np.int64)
            diff_idx = np.nonzero(~same)[0]
            flipped = reps_arr[diff_idx] ^ ((1 << i) | (1 << j))
            is_hi = (flipped & msb) != 0
            canon = np.where(is_hi, flipped ^ mask, flipped)
            target_idx = np.searchsorted(reps_arr, canon).astype(np.int32)
            t[diff_idx] = target_idx
            vp[diff_idx] = 2
            vm[diff_idx] = np.where(is_hi, -2, 2).astype(np.int64)
            sp_ops[(i, j)] = (d, t, vp, vm)

    S = 32 * D_Y
    Mp_int = np.zeros((dim, dim), dtype=np.int64)
    Mm_int = np.zeros((dim, dim), dtype=np.int64)
    for (i, j) in H0_BONDS:
        d, t, vp, vm = sp_ops[(i, j)]
        add_pair(Mp_int, idx, d, t, vp, 8 * D_Y)
        add_pair(Mm_int, idx, d, t, vm, 8 * D_Y)

    for row in ops:
        tag = row[0]
        if tag == 0:
            _, i, j, ri, rj, kv = row
            dp, tp, vpp, vmp = sp_ops[(i, j)]
            dr, tr, vpr, vmr = sp_ops[(ri, rj)]
            add_pair(Mp_int, idx, dp, tp, vpp, 8 * kv)
            add_pair(Mp_int, idx, dr, tr, vpr, -8 * kv)
            add_pair(Mm_int, idx, dp, tp, vmp, 8 * kv)
            add_pair(Mm_int, idx, dr, tr, vmr, -8 * kv)
        elif tag == 2:
            _, i, j, k, l, ri, rj, rk, rl, kv = row
            d1, t1, vp1, vm1 = sp_ops[(i, j)]
            d2, t2, vp2, vm2 = sp_ops[(k, l)]
            dr1, tr1, vpr1, vmr1 = sp_ops[(ri, rj)]
            dr2, tr2, vpr2, vmr2 = sp_ops[(rk, rl)]
            add_prod(Mp_int, idx, d1, t1, vp1, d2, t2, vp2, 2 * kv, sym=False)
            add_prod(Mp_int, idx, dr1, tr1, vpr1, dr2, tr2, vpr2, -2 * kv, sym=False)
            add_prod(Mm_int, idx, d1, t1, vm1, d2, t2, vm2, 2 * kv, sym=False)
            add_prod(Mm_int, idx, dr1, tr1, vmr1, dr2, tr2, vmr2, -2 * kv, sym=False)
        else:
            _, i, j, k, l, ri, rj, rk, rl, kv = row
            d1, t1, vp1, vm1 = sp_ops[(i, j)]
            d2, t2, vp2, vm2 = sp_ops[(k, l)]
            dr1, tr1, vpr1, vmr1 = sp_ops[(ri, rj)]
            dr2, tr2, vpr2, vmr2 = sp_ops[(rk, rl)]
            add_prod(Mp_int, idx, d1, t1, vp1, d2, t2, vp2, kv, sym=True)
            add_prod(Mp_int, idx, dr1, tr1, vpr1, dr2, tr2, vpr2, -kv, sym=True)
            add_prod(Mm_int, idx, d1, t1, vm1, d2, t2, vm2, kv, sym=True)
            add_prod(Mm_int, idx, dr1, tr1, vmr1, dr2, tr2, vmr2, -kv, sym=True)

    eye_i = np.eye(dim, dtype=np.int64)
    certify_psd_exact(Mp_int - (32 * P_A) * eye_i, S)
    certify_psd_exact(Mm_int - (32 * P_A) * eye_i, S)

    lo = Fraction(P_A, D_Y)
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", "-3/8"]}))


if __name__ == "__main__":
    verify_and_certify()
