#!/usr/bin/env python3
"""Certified lower bound on the BB84 one-way secret-key error threshold p*.

Proves in outward-rounded mpmath.iv interval arithmetic (60 decimal digits) that
for p = 131151/1000000 = 0.131151 and independent noisy preprocessing s = 4999/10000
followed by an m-bit repetition code U = (X~_1^X~_2, ..., X~_1^X~_m), V = X~_1,
every admissible symmetric Bell-diagonal state rho_q (q_Y = y in [0, p]) satisfies

    Q_tot(p, y, s) = (1 - p) Q(c_0(y), d) + p Q(c_1(y), d) > B(p, s) = 2 sqrt(eps(1 - eps)),

where:
  - d = 1 - 2s, eps = p(1 - s) + (1 - p)s,
  - c_0(y) = (1 - 3p + 2y)/(1 - p), c_1(y) = (p - 2y)/p,
  - Q(c, d) = Tr(sqrt(tau^{(0)}) sqrt(tau^{(1)})) = 1 - d^2 (1 - c^2) / (1 + sqrt(4s(1 - s)(1 - c^2))).

By the Holevo-trace-distance inequality H(V|U, E^m) >= 2 P_err(sigma_0^{otimes m}, sigma_1^{otimes m}),
the Quantum Chernoff Bound (Audenaert et al. 2007; Nussbaum & Szkola 2009) giving
lim_{m->inf} (1/m) ln P_err = ln Q_tot(p, y, s), and the elementary non-asymptotic bound
H(V|U, Y^m) <= B(p, s)^m (from h_2(q) <= 2 sqrt(q(1 - q))), a uniform strict gap
inf_{y in [0, p]} (Q_tot(p, y, s) - B(p, s)) > 0 certifies r(q) > 0 for every admissible q,
hence p* >= 0.131151. Combined with the published symmetric-extension upper bound
p* <= (2 - sqrt(2))/4 < 0.1464467 (Moroder, Curty & Lutkenhaus, PRA 74, 052301, 2006),
this certifies p* in [0.131151, 0.1464467].
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction

from mpmath import iv


def frac_to_iv(f: Fraction) -> iv.mpf:
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def Q_single_iv(c: iv.mpf, d2: iv.mpf, four_s1s: iv.mpf) -> iv.mpf:
    """Outward-rounded enclosure of Q(c, d) = 1 - d^2*(1-c^2)/(1 + sqrt(4s(1-s)*(1-c^2)))."""
    one = iv.mpf(1)
    u_raw = one - c * c
    # Exact domain identity: c in [-1, 1] => 1 - c^2 in [0, 1]
    u_lo = max(iv.mpf(0).a, u_raw.a)
    u_hi = min(one.b, u_raw.b)
    if u_lo > u_hi:
        u_lo = u_hi
    u = iv.mpf([u_lo, u_hi])
    return one - (d2 * u) / (one + iv.sqrt(four_s1s * u))


def certify_p(p_frac: Fraction, s_frac: Fraction, dps: int = 60, max_depth: int = 24) -> tuple[bool, int, str]:
    """Certify inf_{y in [0, p]} (Q_tot(p, y, s) - B(p, s)) > 0 in outward-rounded mpmath.iv."""
    iv.dps = dps
    one = iv.mpf(1)
    two = iv.mpf(2)
    three = iv.mpf(3)
    four = iv.mpf(4)

    p = frac_to_iv(p_frac)
    s = frac_to_iv(s_frac)
    d = one - two * s
    d2 = d * d
    four_s1s = four * s * (one - s)

    eps = p * (one - s) + (one - p) * s
    B = two * iv.sqrt(eps * (one - eps))

    stack = [(Fraction(0), p_frac, 0)]
    n_intervals = 0
    min_gap_lo = None

    while stack:
        yl, yh, depth = stack.pop()
        y_iv = iv.mpf([frac_to_iv(yl).a, frac_to_iv(yh).b])
        c0 = (one - three * p + two * y_iv) / (one - p)
        c1 = (p - two * y_iv) / p
        Q0 = Q_single_iv(c0, d2, four_s1s)
        Q1 = Q_single_iv(c1, d2, four_s1s)
        Qtot = (one - p) * Q0 + p * Q1
        gap = Qtot - B
        if gap.a > 0:
            n_intervals += 1
            if min_gap_lo is None or gap.a < min_gap_lo:
                min_gap_lo = gap.a
            continue
        if depth >= max_depth:
            return False, n_intervals, str(gap)
        ym = (yl + yh) / 2
        stack.append((ym, yh, depth + 1))
        stack.append((yl, ym, depth + 1))

    return True, n_intervals, str(min_gap_lo)


def main() -> None:
    p_lo = Fraction(131151, 1000000)   # 0.131151 > 0.13011 (PC-250 checker-certified)
    s_opt = Fraction(4999, 10000)      # 0.4999
    p_hi = Fraction(1464467, 10000000) # 0.1464467 > (2 - sqrt(2))/4 = 0.1464466094...

    # Also verify in mpmath.iv that p_hi strictly exceeds (2 - sqrt(2))/4
    iv.dps = 60
    sym_ext = (iv.mpf(2) - iv.sqrt(iv.mpf(2))) / iv.mpf(4)
    if not (frac_to_iv(p_hi).a > sym_ext.b):
        print("FAILED: upper bound check", file=sys.stderr)
        sys.exit(1)

    ok, n_iv, min_gap = certify_p(p_lo, s_opt, dps=60, max_depth=24)
    if not ok:
        print(f"FAILED: could not certify p={p_lo}: {min_gap}", file=sys.stderr)
        sys.exit(1)

    print(f"Certified BB84 one-way threshold: p >= {p_lo} (0.131151) using s = {s_opt}")
    print(f"Verified Q_tot(p, y, s) - B(p, s) >= {min_gap} > 0 across {n_iv} mpmath.iv subintervals covering y in [0, p]")
    print(json.dumps({"interval": ["0.131151", "0.1464467"]}))


if __name__ == "__main__":
    main()
