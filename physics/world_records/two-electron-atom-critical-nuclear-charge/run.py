#!/usr/bin/env python3
"""Certified rigorous upper bound on the critical nuclear charge Z_c for binding two electrons.

Proves Z_c <= 911039/1000000 (= 0.911039) using an explicit 101-term, 3-shell
Chandrasekhar-Hylleraas variational trial wavefunction psi(s, t, u) with exact
integer polynomial coefficients and exact rational exponents. Every integral is
evaluated in 100% exact rational arithmetic (fractions.Fraction) via a closed-form
cancellation-free formula, certifying E(Z) = <psi|H_Z|psi>/<psi|psi> < -Z^2/2.
Combined with Lieb's rigorous lower bound Z_c >= 1/2, this certifies Z_c in [1/2, 911039/1000000].
"""
import json
from fractions import Fraction
from math import factorial

# Three rational exponential shells: (alpha, beta, max_degree omega)
# where psi_shell = sum_{i+j+k <= omega} c_{ijk} s^i t^j u^k * (e^{-a s - b t} + (-1)^j e^{-a s + b t})
# with a = (alpha + beta)/2, b = (alpha - beta)/2 (symmetric under r_1 <-> r_2, i.e., t -> -t).
SHELLS = [
    (Fraction(96, 100), Fraction(36, 100), 5),
    (Fraction(91, 100), Fraction(12, 100), 4),
    (Fraction(91, 100), Fraction(2, 100), 2),
]

# Exact integer coefficients (scaled by 10^10; overall scale cancels in Rayleigh quotient)
INT_COEFFS = [10000000000, 400171463, -1262425, 244497, -933, -49, -581019474, 27419591, -2550975, -40057, 1220, 18854044, -766294, -52091, -1869, -654890, -16698, -2402, 9418, -44, 551, 792633127, 16421076, 3543506, -50664, 281, -56149760, -2117414, 426109, -2580, 1995537, 336321, 11278, 103746, 11815, 3811, 45950998, 384152, -139262, 1998, -1681869, -116542, -24544, -64537, -27755, -12847, -514196, 135773, 10666, -59633, 14554, 12494, 59458, -6067, -2799, -1763, -9612876168, -251285502, -8395644, -1515, 285, -375704592, -18574384, -285097, 6, -8394324, -422776, -2000, -114285, -1727, -16, 528727537, 12761114, 125504, -928, 22215405, 570989, 3611, 432394, 9221, 4133, -9404407, -111085, 1675, -306682, -1516, -3731, 47226, -961, 98, 96, 1932751, -31892, 1639, -2200, 2328, 549, 9642, -787, -1215, -238]

Z_UPPER = Fraction(911039, 1000000)


def precompute_J_exact(max_p, max_q, max_r, g, d):
    """Exact closed-form rational values of
    J(p, q, r; g, d) = int_0^inf ds e^{-g s} s^p int_0^s du u^q int_{-u}^u dt t^r e^{-d t}
    for rational g > |d|. Reversing integration order (0 <= t <= u <= s < inf) yields
    a finite sum of exact rationals with zero numerical quadrature and zero floating point.
    """
    fact = [factorial(k) for k in range(max_p + max_q + max_r + 5)]
    gp = g + d
    gm = g - d
    max_l = max_q + max_p
    inv_gp = [Fraction(1, 1) / (gp ** (k + 1)) for k in range(max_r + max_l + 2)]
    inv_gm = [Fraction(1, 1) / (gm ** (k + 1)) for k in range(max_r + max_l + 2)]
    inv_g = [Fraction(1, 1) / (g ** k) for k in range(max_p + max_q + 4)]
    J = {}
    for p in range(max_p + 1):
        pf = fact[p]
        for q in range(max_q + 1):
            coeffs = [Fraction(0)] * (q + p + 1)
            for l in range(q + p + 1):
                s = Fraction(0)
                for m in range(max(0, l - q), p + 1):
                    s += Fraction(pf * fact[q + m], fact[m] * fact[l])
                coeffs[l] = s * inv_g[p + q - l + 2]
            for r in range(max_r + 1):
                sign = 1 if (r % 2 == 0) else -1
                val = Fraction(0)
                for l in range(q + p + 1):
                    rl = r + l
                    val += coeffs[l] * fact[rl] * (inv_gp[rl] + sign * inv_gm[rl])
                J[(p, q, r)] = val
    return J


def poly_add(A, B):
    res = dict(A)
    for k, v in B.items():
        nv = res.get(k, 0) + v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def poly_mul(A, B):
    res = {}
    for (p1, q1, r1), c1 in A.items():
        for (p2, q2, r2), c2 in B.items():
            k = (p1 + p2, q1 + q2, r1 + r2)
            res[k] = res.get(k, 0) + c1 * c2
    return {k: v for k, v in res.items() if v}


def poly_derivs_int(P, a_num, b_num, den):
    """For P(s, u, t) * e^{-(a_num/den) s - (b_num/den) t}, return (den*P_s, den*P_u, den*P_t)
    with pure integer coefficients (eliminating Fraction GCD overhead during multiplication)."""
    Ps, Pu, Pt = {}, {}, {}
    for (p, q, r), c in P.items():
        Ps[(p, q, r)] = Ps.get((p, q, r), 0) - a_num * c
        if p > 0:
            Ps[(p - 1, q, r)] = Ps.get((p - 1, q, r), 0) + p * den * c
        if q > 0:
            Pu[(p, q - 1, r)] = Pu.get((p, q - 1, r), 0) + q * den * c
        Pt[(p, q, r)] = Pt.get((p, q, r), 0) - b_num * c
        if r > 0:
            Pt[(p, q, r - 1)] = Pt.get((p, q, r - 1), 0) + r * den * c
    return (
        {k: v for k, v in Ps.items() if v},
        {k: v for k, v in Pu.items() if v},
        {k: v for k, v in Pt.items() if v},
    )


def main():
    # All shell exponents have common denominator 200: a = (alpha+beta)/2, b = (alpha-beta)/2
    DEN = 200
    exp_polys = {}  # (a_num, b_num) -> dict[(p, q, r)] -> int
    idx = 0
    for (alpha, beta, om) in SHELLS:
        a = (alpha + beta) / 2
        b = (alpha - beta) / 2
        a_num = int(a * DEN)
        b_num = int(b * DEN)
        assert Fraction(a_num, DEN) == a and Fraction(b_num, DEN) == b
        for i in range(om + 1):
            for j in range(om + 1):
                for k in range(om + 1):
                    if i + j + k <= om:
                        c = INT_COEFFS[idx]
                        idx += 1
                        if c == 0:
                            continue
                        sgn = 1 if (j % 2 == 0) else -1
                        for (bn, w) in ((b_num, c), (-b_num, c * sgn)):
                            d_poly = exp_polys.setdefault((a_num, bn), {})
                            key = (i, k, j)
                            d_poly[key] = d_poly.get(key, 0) + w
    assert idx == len(INT_COEFFS)

    comp_list = [
        (a_num, b_num, P) + poly_derivs_int(P, a_num, b_num, DEN)
        for (a_num, b_num), P in exp_polys.items()
    ]
    max_p = max(k[0] for (_, _, P, _, _, _) in comp_list for k in P) * 2 + 2
    max_q = max(k[1] for (_, _, P, _, _, _) in comp_list for k in P) * 2 + 2
    max_r = max(k[2] for (_, _, P, _, _, _) in comp_list for k in P) * 2 + 2

    # Volume and operator polynomials (after cancelling u(s^2 - t^2) factor):
    # Norm:     u(s^2 - t^2)
    # V_nuc:    -4 Z s u
    # V_ee:     s^2 - t^2
    # Kinetic:  u(s^2-t^2)(psi_s^2 + psi_t^2 + psi_u^2) + 2s(u^2-t^2)psi_s psi_u + 2t(s^2-u^2)psi_t psi_u
    vol = {(2, 1, 0): 1, (0, 1, 2): -1}
    vn = {(1, 1, 0): -4}
    vee = {(2, 0, 0): 1, (0, 0, 2): -1}
    c_su = {(1, 2, 0): 1, (1, 0, 2): -1}
    c_tu = {(2, 0, 1): 1, (0, 2, 1): -1}

    J_cache = {}

    def eval_int(poly, g_num, d_num):
        key = (g_num, d_num)
        if key not in J_cache:
            J_cache[key] = precompute_J_exact(
                max_p, max_q, max_r, Fraction(g_num, DEN), Fraction(d_num, DEN)
            )
        J = J_cache[key]
        return sum(c * J[k] for k, c in poly.items())

    S_tot = Fraction(0)
    T_tot_scaled = Fraction(0)  # multiplied by DEN^2
    Vn_tot = Fraction(0)
    Vee_tot = Fraction(0)

    K = len(comp_list)
    for m in range(K):
        a1, b1, P1, Ps1, Pu1, Pt1 = comp_list[m]
        for n in range(m, K):
            a2, b2, P2, Ps2, Pu2, Pt2 = comp_list[n]
            mult = 1 if m == n else 2
            g_num, d_num = a1 + a2, b1 + b2
            PP = poly_mul(P1, P2)
            S_tot += mult * eval_int(poly_mul(PP, vol), g_num, d_num)
            Vn_tot += mult * eval_int(poly_mul(PP, vn), g_num, d_num)
            Vee_tot += mult * eval_int(poly_mul(PP, vee), g_num, d_num)
            grad_diag = poly_add(
                poly_add(poly_mul(Ps1, Ps2), poly_mul(Pt1, Pt2)),
                poly_mul(Pu1, Pu2),
            )
            su_cross = poly_add(poly_mul(Ps1, Pu2), poly_mul(Pu1, Ps2))
            tu_cross = poly_add(poly_mul(Pt1, Pu2), poly_mul(Pu1, Pt2))
            T_poly = poly_add(
                poly_add(poly_mul(vol, grad_diag), poly_mul(c_su, su_cross)),
                poly_mul(c_tu, tu_cross),
            )
            T_tot_scaled += mult * eval_int(T_poly, g_num, d_num)

    T_tot = T_tot_scaled / (DEN * DEN)
    assert S_tot > 0, "Norm must be strictly positive"
    E_Z = (T_tot + Z_UPPER * Vn_tot + Vee_tot) / S_tot
    threshold = -(Z_UPPER * Z_UPPER) / 2
    assert E_Z < threshold, f"Variational energy {E_Z} not strictly below threshold {threshold}"

    print(json.dumps({"interval": ["1/2", "911039/1000000"]}))


if __name__ == "__main__":
    main()
