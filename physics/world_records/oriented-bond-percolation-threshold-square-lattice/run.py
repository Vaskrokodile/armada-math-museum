#!/usr/bin/env python3
"""
Certified lower bound p_c >= 6389/10000 = 0.6389 for 2D oriented bond percolation
on the square lattice (diagonal (1+1)-d representation).

Method:
  1. Belitsky-Ritchie (2006) / Durrett (1984) right-edge dominating Markov chain
     with memory window L = 22 (N = 2^(L-1) = 2,097,152 states).
  2. Factorized O(L * 2^L) operator evaluation of (d + P h).
  3. Value iteration computes a candidate potential h (treated as an exact dyadic
     rational vector).
  4. Rigorous IEEE-754 outward-rounded interval arithmetic (using fractions.Fraction
     enclosures of all rational parameters and np.nextafter(..., +/-inf) on every
     operation) certifies that
         max_{s in 0..N-1} (d(s) + (P h)(s) - h(s)) < 0,
     which rigorously proves alpha(p) <= alpha_L(p) < 0, hence theta(p) = 0 and p_c >= p.
"""
import json
import math
import time
from fractions import Fraction
import numpy as np


L_WINDOW = 22
P_TARGET = Fraction(6389, 10000)


def frac_to_iv(fr: Fraction):
    """Return exact IEEE-754 float64 interval [lo, hi] enclosing Fraction fr."""
    f = float(fr)
    lo = f
    while Fraction(lo) > fr:
        lo = math.nextafter(lo, -math.inf)
    hi = f
    while Fraction(hi) < fr:
        hi = math.nextafter(hi, math.inf)
    assert Fraction(lo) <= fr <= Fraction(hi)
    return lo, hi


def apply_P_plus_d_float(L: int, p: float, h: np.ndarray) -> np.ndarray:
    """Matrix-free O(L * 2^L) evaluation of d + P h in float64."""
    N = 1 << (L - 1)
    q = 2.0 * p - p * p

    bern = [np.array([1.0], dtype=np.float64)]
    for _ in range(1, L):
        prev = bern[-1]
        bern.append(np.concatenate([prev * (1.0 - q), prev * q]))

    V = np.empty(1 << L, dtype=np.float64)
    tmp = p * (1.0 + h)
    V[:N] = tmp
    V[N:] = tmp

    one_m_p = 1.0 - p
    for jstar in range(1, L + 1):
        n_high = 1 << (L - jstar)
        step = 1 << jstar
        offset = 1 << (jstar - 1)
        h_mat = h.reshape(1 << (jstar - 1), n_high)
        eh = bern[jstar - 1] @ h_mat
        V[offset::step] += one_m_p * ((1 - 2 * jstar) + eh)

    eh0 = float(bern[L - 1] @ h)
    V[0] += one_m_p * ((1.0 - 2.0 * (L + 1.0 / q)) + eh0)

    W = V.reshape(1 << (L - 1), 2)
    W_b0 = (1.0 - p) * W[:, 0] + p * W[:, 1]
    W_b1 = (1.0 - q) * W[:, 0] + q * W[:, 1]
    W = np.stack([W_b0, W_b1], axis=1)

    p_b0 = np.array([0.0, p])[None, :, None]
    p_b1 = np.array([p, q])[None, :, None]
    for j in range(2, L):
        n_left = 1 << (L - j)
        n_right = 1 << (j - 2)
        W = W.reshape(n_left, 2, 2, n_right)
        w0 = W[:, 0, :, :]
        w1 = W[:, 1, :, :]
        wb0 = (1.0 - p_b0) * w0 + p_b0 * w1
        wb1 = (1.0 - p_b1) * w0 + p_b1 * w1
        W = np.stack([wb0, wb1], axis=1)

    W = W.reshape(2, 2, 1 << (L - 2))
    res0 = (1.0 - p) * W[0, 0] + p * W[1, 0]
    res1 = (1.0 - q) * W[0, 1] + q * W[1, 1]
    return np.concatenate([res0, res1])


def iv_add(a_lo, a_hi, b_lo, b_hi):
    return np.nextafter(a_lo + b_lo, -np.inf), np.nextafter(a_hi + b_hi, np.inf)


def iv_mul_nonneg(c_lo, c_hi, x_lo, x_hi):
    """Outward-rounded product of non-negative interval [c_lo, c_hi] with [x_lo, x_hi]."""
    lo = np.nextafter(np.minimum(c_lo * x_lo, c_hi * x_lo), -np.inf)
    hi = np.nextafter(np.maximum(c_lo * x_hi, c_hi * x_hi), np.inf)
    return lo, hi


def iv_dot_nonneg(w_lo, w_hi, x_lo, x_hi):
    """Outward-rounded pairwise-summed dot product sum_i w_i * x_i with w_lo >= 0."""
    p_lo, p_hi = iv_mul_nonneg(w_lo[:, None], w_hi[:, None], x_lo, x_hi)
    while p_lo.shape[0] > 1:
        m = p_lo.shape[0]
        half = m // 2
        s_lo, s_hi = iv_add(p_lo[:half], p_hi[:half], p_lo[half:2 * half], p_hi[half:2 * half])
        if m % 2 == 1:
            p_lo = np.concatenate([s_lo, p_lo[-1:]], axis=0)
            p_hi = np.concatenate([s_hi, p_hi[-1:]], axis=0)
        else:
            p_lo, p_hi = s_lo, s_hi
    return p_lo[0], p_hi[0]


def verify_lyapunov_interval(L: int, p_frac: Fraction, h: np.ndarray) -> float:
    """
    Rigorous IEEE-754 outward-rounded interval upper bound on:
        max_{s in 0..(2^(L-1)-1)} (d(s) + (P h)(s) - h(s)).
    Every finite float64 entry of h is treated as an exact dyadic rational.
    """
    assert np.all(np.isfinite(h)), "Non-finite potential vector h"
    q_frac = 2 * p_frac - p_frac * p_frac
    p_lo, p_hi = frac_to_iv(p_frac)
    omp_lo, omp_hi = frac_to_iv(1 - p_frac)
    q_lo, q_hi = frac_to_iv(q_frac)
    omq_lo, omq_hi = frac_to_iv(1 - q_frac)
    d0_frac = Fraction(1) - 2 * (Fraction(L) + Fraction(1) / q_frac)
    d0_lo, d0_hi = frac_to_iv(d0_frac)

    bern_lo = [np.array([1.0], dtype=np.float64)]
    bern_hi = [np.array([1.0], dtype=np.float64)]
    for _ in range(1, L):
        pl, ph = bern_lo[-1], bern_hi[-1]
        a_lo, a_hi = iv_mul_nonneg(omq_lo, omq_hi, pl, ph)
        b_lo, b_hi = iv_mul_nonneg(q_lo, q_hi, pl, ph)
        bern_lo.append(np.concatenate([a_lo, b_lo]))
        bern_hi.append(np.concatenate([a_hi, b_hi]))

    h_p1_lo, h_p1_hi = iv_add(h, h, 1.0, 1.0)
    t_lo, t_hi = iv_mul_nonneg(p_lo, p_hi, h_p1_lo, h_p1_hi)
    V_lo = np.concatenate([t_lo, t_lo])
    V_hi = np.concatenate([t_hi, t_hi])

    for jstar in range(1, L + 1):
        n_high = 1 << (L - jstar)
        step = 1 << jstar
        offset = 1 << (jstar - 1)
        h_mat = h.reshape(1 << (jstar - 1), n_high)
        eh_lo, eh_hi = iv_dot_nonneg(bern_lo[jstar - 1], bern_hi[jstar - 1], h_mat, h_mat)
        shift = float(1 - 2 * jstar)
        sh_lo, sh_hi = iv_add(eh_lo, eh_hi, shift, shift)
        tr_lo, tr_hi = iv_mul_nonneg(omp_lo, omp_hi, sh_lo, sh_hi)
        V_lo[offset::step], V_hi[offset::step] = iv_add(
            V_lo[offset::step], V_hi[offset::step], tr_lo, tr_hi
        )

    eh0_lo, eh0_hi = iv_dot_nonneg(bern_lo[L - 1], bern_hi[L - 1], h[:, None], h[:, None])
    s0_lo, s0_hi = iv_add(eh0_lo[0], eh0_hi[0], d0_lo, d0_hi)
    t0_lo, t0_hi = iv_mul_nonneg(omp_lo, omp_hi, s0_lo, s0_hi)
    V_lo[0], V_hi[0] = iv_add(V_lo[0], V_hi[0], t0_lo, t0_hi)

    W_lo = V_lo.reshape(1 << (L - 1), 2)
    W_hi = V_hi.reshape(1 << (L - 1), 2)

    a_lo, a_hi = iv_mul_nonneg(omp_lo, omp_hi, W_lo[:, 0], W_hi[:, 0])
    b_lo, b_hi = iv_mul_nonneg(p_lo, p_hi, W_lo[:, 1], W_hi[:, 1])
    wb0_lo, wb0_hi = iv_add(a_lo, a_hi, b_lo, b_hi)

    c_lo, c_hi = iv_mul_nonneg(omq_lo, omq_hi, W_lo[:, 0], W_hi[:, 0])
    d_lo, d_hi = iv_mul_nonneg(q_lo, q_hi, W_lo[:, 1], W_hi[:, 1])
    wb1_lo, wb1_hi = iv_add(c_lo, c_hi, d_lo, d_hi)

    W_lo = np.stack([wb0_lo, wb1_lo], axis=1)
    W_hi = np.stack([wb0_hi, wb1_hi], axis=1)

    p_b0_lo = np.array([0.0, p_lo])[None, :, None]
    p_b0_hi = np.array([0.0, p_hi])[None, :, None]
    omp_b0_lo = np.array([1.0, omp_lo])[None, :, None]
    omp_b0_hi = np.array([1.0, omp_hi])[None, :, None]

    p_b1_lo = np.array([p_lo, q_lo])[None, :, None]
    p_b1_hi = np.array([p_hi, q_hi])[None, :, None]
    omp_b1_lo = np.array([omp_lo, omq_lo])[None, :, None]
    omp_b1_hi = np.array([omp_hi, omq_hi])[None, :, None]

    for j in range(2, L):
        n_left = 1 << (L - j)
        n_right = 1 << (j - 2)
        W_lo = W_lo.reshape(n_left, 2, 2, n_right)
        W_hi = W_hi.reshape(n_left, 2, 2, n_right)
        w0_lo, w0_hi = W_lo[:, 0, :, :], W_hi[:, 0, :, :]
        w1_lo, w1_hi = W_lo[:, 1, :, :], W_hi[:, 1, :, :]

        t1_lo, t1_hi = iv_mul_nonneg(omp_b0_lo, omp_b0_hi, w0_lo, w0_hi)
        t2_lo, t2_hi = iv_mul_nonneg(p_b0_lo, p_b0_hi, w1_lo, w1_hi)
        wb0_lo, wb0_hi = iv_add(t1_lo, t1_hi, t2_lo, t2_hi)

        t3_lo, t3_hi = iv_mul_nonneg(omp_b1_lo, omp_b1_hi, w0_lo, w0_hi)
        t4_lo, t4_hi = iv_mul_nonneg(p_b1_lo, p_b1_hi, w1_lo, w1_hi)
        wb1_lo, wb1_hi = iv_add(t3_lo, t3_hi, t4_lo, t4_hi)

        W_lo = np.stack([wb0_lo, wb1_lo], axis=1)
        W_hi = np.stack([wb0_hi, wb1_hi], axis=1)

    W_lo = W_lo.reshape(2, 2, 1 << (L - 2))
    W_hi = W_hi.reshape(2, 2, 1 << (L - 2))

    r0a_lo, r0a_hi = iv_mul_nonneg(omp_lo, omp_hi, W_lo[0, 0], W_hi[0, 0])
    r0b_lo, r0b_hi = iv_mul_nonneg(p_lo, p_hi, W_lo[1, 0], W_hi[1, 0])
    res0_lo, res0_hi = iv_add(r0a_lo, r0a_hi, r0b_lo, r0b_hi)

    r1a_lo, r1a_hi = iv_mul_nonneg(omq_lo, omq_hi, W_lo[0, 1], W_hi[0, 1])
    r1b_lo, r1b_hi = iv_mul_nonneg(q_lo, q_hi, W_lo[1, 1], W_hi[1, 1])
    res1_lo, res1_hi = iv_add(r1a_lo, r1a_hi, r1b_lo, r1b_hi)

    res_hi = np.concatenate([res0_hi, res1_hi])
    gap_hi = np.nextafter(res_hi - h, np.inf)
    return float(np.max(gap_hi))


def main():
    t0 = time.time()
    N = 1 << (L_WINDOW - 1)
    p_flt = float(P_TARGET)
    h = np.zeros(N, dtype=np.float64)

    for it in range(250):
        nh = apply_P_plus_d_float(L_WINDOW, p_flt, h)
        diff = nh - h
        d_min = float(np.min(diff))
        d_max = float(np.max(diff))
        h = nh - 0.5 * (d_min + d_max)
        if d_max < -1e-5:
            break

    t1 = time.time()
    max_gap_hi = verify_lyapunov_interval(L_WINDOW, P_TARGET, h)
    t2 = time.time()

    print(
        f"Belitsky-Ritchie right-edge chain L={L_WINDOW} (N={N}), p={P_TARGET} ({float(P_TARGET):.6f}): "
        f"solve={t1 - t0:.2f}s ({it + 1} iters), interval_cert={t2 - t1:.2f}s, "
        f"certified_upper_bound(alpha_L) <= {max_gap_hi:.6e}",
        flush=True,
    )
    if not (max_gap_hi < 0.0):
        raise SystemExit(f"Certification failed: max_gap_hi={max_gap_hi} >= 0")

    print(json.dumps({"interval": [f"{P_TARGET.numerator}/{P_TARGET.denominator}", "1"]}))


if __name__ == "__main__":
    main()
