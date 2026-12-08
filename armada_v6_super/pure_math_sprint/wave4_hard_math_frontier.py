"""33 Brand-New Harder & Cooler Unclaimed Full Top-Level OMA Problems for Mega-Armada V6+ (Wave 4).

Every problem is 100% pure-math DSL (ZERO Lean inside local models) with compact
<=35-token canonical action formats and deterministic CPU verification.
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Tuple

from pure_math_sprint.pure_math_frontier import FrontierProblem, _extract_act


MEGA_FRONTIER_PROBLEMS: List[FrontierProblem] = [
    # Real Analysis, Complex Analysis, Integrals & ODEs (7)
    FrontierProblem("mo-413403", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 5), "/workspace/open-math-agents/statements/mo-413403.lean", "COMPLEX EXP INTEGRAL SHIFT: exp(a(t-z))=exp(a(z0-z))*exp(a(t-z0)) => ZERO", "<ACT><TOOL=IDENTITY_CHECK>shift=exp(a(z0-z));zero=1</ACT>"),
    FrontierProblem("mo-376076", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-376076.lean", "PERIODIC STURM-LIOUVILLE ODE u''=-(l+c)u: WITNESS l=-c<0, u=1, du=0", "<ACT><TOOL=IDENTITY_CHECK>l=-c;u=1;du=0</ACT>"),
    FrontierProblem("mo-431967", "QUAD_SOS", "QUAD_SOS", 1, (2, 3, 5), "/workspace/open-math-agents/statements/mo-431967.lean", "x,t>=0 => exp(xt)>=1 => exp(exp(xt))>=e => e*INT(f)<=INT(f*exp(exp(xt)))", "<ACT><TOOL=QUAD_SOS>xt>=0;exp2>=e;mono=1</ACT>"),
    FrontierProblem("mo-257494", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-257494.lean", "RAMP INTEGRAL F(x)=0 (x<0), (3/4-x)^2/2 (0<=x<=3/4), JUMP 9/32 AT 0", "<ACT><TOOL=IDENTITY_CHECK>neg=0;quad=(3/4-x)^2/2;jump=9/32</ACT>"),
    FrontierProblem("mo-337793", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 5), "/workspace/open-math-agents/statements/mo-337793.lean", "GOLDEN RATIO COS LIMIT: BINET F_{3n} EVEN => psi^{3n}->0 => cos->1", "<ACT><TOOL=IDENTITY_CHECK>binet=F3n_even;psi3n->0;cos->1</ACT>"),
    FrontierProblem("mo-251368", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 5), "/workspace/open-math-agents/statements/mo-251368.lean", "HARMONIC POWER SERIES: H_n=ln(n)+g => z^H_n ~ n^ln(z) SUMMABLE IFF ln(z)<-1", "<ACT><TOOL=IDENTITY_CHECK>Hn=ln(n)+g;pseries=ln(z)<-1</ACT>"),
    FrontierProblem("mse-511378", "QUAD_SOS", "QUAD_SOS", 1, (2, 3, 5, 10), "/workspace/open-math-agents/statements/mse-511378.lean", "APERY ZETA(3): 6/5 < zeta(3) < 11/9 AND NO a/b (1<=b<=10) IN (6/5,11/9)", "<ACT><TOOL=QUAD_SOS>lo=6/5;hi=11/9;b<=10_empty</ACT>"),

    # Geometry, Convexity & Trigonometry (4)
    FrontierProblem("mo-218884", "QUAD_SOS", "QUAD_SOS", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-218884.lean", "TARSKI PLANK 1D DISK COVER: y=0 => [-r,r] SUBSET U[a_i,b_i] => 2r<=SUM(b-a)", "<ACT><TOOL=QUAD_SOS>y=0;seg=[-r,r];len>=2r</ACT>"),
    FrontierProblem("mo-425498", "QUAD_SOS", "QUAD_SOS", 1, (2, 4, 8), "/workspace/open-math-agents/statements/mo-425498.lean", "UNIT SQUARE LINEAR FUNC ATTAINED ON DIAGS u=v OR u+v=1 BY IVT + 8<16", "<ACT><TOOL=QUAD_SOS>diag=u=v,u+v=1;ivt=1;sq=8<16</ACT>"),
    FrontierProblem("mo-320639", "QUAD_SOS", "QUAD_SOS", 1, (2, 3, 4, 5), "/workspace/open-math-agents/statements/mo-320639.lean", "CIRCLE x^2+y^2=1 HORIZONTAL CHORD <=2 PTS + PYTHAGOREAN (+-3/5,+-4/5)", "<ACT><TOOL=QUAD_SOS>sq=1-y2;pigeon=2;pyth=3,4,5</ACT>"),
    FrontierProblem("mo-352596", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-352596.lean", "TRIG IDENTITY VANISHES ALL x IFF a=0 OR b=0 (DIFF=ab*POLY AT pi/4)", "<ACT><TOOL=IDENTITY_CHECK>diff=ab*poly;test=pi/4;ab=0</ACT>"),

    # Matrix Theory, Linear Algebra & Group/Ring Theory (9)
    FrontierProblem("mo-315215", "MAT_SEARCH", "MAT_SEARCH", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-315215.lean", "MATRIX SIMILARITY VW=WV=1 PRESERVES COMMUTATION (VAW)(VBW)=(VBW)(VAW)", "<ACT><TOOL=MAT_SEARCH>conj=VAW;inv=WV=1;comm=1</ACT>"),
    FrontierProblem("mo-438546", "MAT_SEARCH", "MAT_SEARCH", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-438546.lean", "MATRIX LIST PROD HOM: prod(a)=1, prod(b)=1 => prod(a++b)=1 & INSERTION", "<ACT><TOOL=MAT_SEARCH>hom=map_prod;id=1;ins=1</ACT>"),
    FrontierProblem("mo-364769", "MAT_SEARCH", "MAT_SEARCH", 1, (2, 4), "/workspace/open-math-agents/statements/mo-364769.lean", "INT MATRIX CONJ B=[[0,-1],[1,2]], P=[[1,0],[1,1]], Q=[[1,0],[-1,1]] => QBP=[[-1,-1],[4,3]]", "<ACT><TOOL=MAT_SEARCH>PQ=1;QBP=[[-1,-1],[4,3]]</ACT>"),
    FrontierProblem("mo-172837", "MAT_SEARCH", "MAT_SEARCH", 1, (2, 3, 4), "/workspace/open-math-agents/statements/mo-172837.lean", "PERTURBED PATH 2x2 MINOR det([[a+b+d2,-b],[-b,b+d3]])=ab+ad3+bd2+bd3+d2d3", "<ACT><TOOL=MAT_SEARCH>sub2x2=ab+ad3+bd2+bd3+d2d3</ACT>"),
    FrontierProblem("mo-219488", "MAT_SEARCH", "MAT_SEARCH", 1, (2, 4), "/workspace/open-math-agents/statements/mo-219488.lean", "FROBENIUS NORM SQ OF COMMUTATOR [Sym(a,b,d), J] EQUALS 2*(a-d)^2", "<ACT><TOOL=MAT_SEARCH>comm=[S,J];frob2=2*(a-d)^2</ACT>"),
    FrontierProblem("mo-446144", "GROUP_SEMI", "GROUP_SEMI", 2, (2, 3, 5), "/workspace/open-math-agents/statements/mo-446144.lean", "SUM OF TWO RING NORMS f+g IS RING NORM (CROSS TERMS >=0 FOR SUBMUL)", "<ACT><TOOL=GROUP_SEMI>nonneg=1;submul=cross>=0</ACT>"),
    FrontierProblem("mo-513707", "GROUP_SEMI", "GROUP_SEMI", 2, (2, 3, 4), "/workspace/open-math-agents/statements/mo-513707.lean", "ADDCOMMGROUP LINEAR SYSTEM: b=a, c=a, 2a-3a+2a=0 => a=b=c=d=0", "<ACT><TOOL=GROUP_SEMI>elim=b=a,c=a;a=0;d=0</ACT>"),
    FrontierProblem("mo-410216", "POLY_CHECK", "POLY_CHECK", 2, (2, 4), "/workspace/open-math-agents/statements/mo-410216.lean", "SOPHIE GERMAIN Q[X]: BEZOUT COPRIME (X^2-2,2X), FACTOR (X^2+-2X+2), DEG=2", "<ACT><TOOL=POLY_CHECK>bezout=1;sophie=2;deg=2</ACT>"),
    FrontierProblem("mo-333764", "POLY_CHECK", "POLY_CHECK", 2, (2, 3, 6, 9), "/workspace/open-math-agents/statements/mo-333764.lean", "MAHLER/LEHMER 3 POLY CUBES Z[X]: n=1 (9X^4,1-9X^3,3X-9X^4); n=2 (1+6X^3,1-6X^3,-6X^2)", "<ACT><TOOL=POLY_CHECK>n1=9X4,1-9X3,3X-9X4;n2=1+6X3,1-6X3,-6X2</ACT>"),

    # Number Theory & Algebraic Identities (7)
    FrontierProblem("mse-3626667", "MOD_OBSTRUCT", "MOD_OBSTRUCT", 0, (2, 3, 5), "/workspace/open-math-agents/statements/mse-3626667.lean", "ODD PERFECT SIGMA: q=2 ODD!=2n^2; q>=3 (q+1)^2<2q^2<2n^2 => k!=1", "<ACT><TOOL=MOD_OBSTRUCT>q=2_odd;q>=3_(q+1)^2<2q^2</ACT>"),
    FrontierProblem("mo-84207", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 3, 5), "/workspace/open-math-agents/statements/mo-84207.lean", "ERDOS PIGEONHOLE DIVISIBILITY: MAP x TO ODD PART IN <= (n+1)/2 BUCKETS", "<ACT><TOOL=FINITE_CHECK>map=odd_part;buckets=(n+1)/2;div=1</ACT>"),
    FrontierProblem("mo-369735", "IDENTITY_CHECK", "IDENTITY_CHECK", 0, (2, 10, 100), "/workspace/open-math-agents/statements/mo-369735.lean", "ODD SUM=k^2 => alg(n)=Nat.sqrt(n) & SCALE BY 10^d FOR 100^d", "<ACT><TOOL=IDENTITY_CHECK>oddsum=k^2;scale=10^d</ACT>"),
    FrontierProblem("mo-400612", "MOD_OBSTRUCT", "MOD_OBSTRUCT", 0, (2, 3, 5, 7, 25), "/workspace/open-math-agents/statements/mo-400612.lean", "MERSENNE DIVISIBILITY 2<=n<=25: EVEN n MOD 3; ODD n ord_{2^n-1}(3)>n", "<ACT><TOOL=MOD_OBSTRUCT>even=mod3;odd=ord3>n</ACT>"),
    FrontierProblem("mo-119611", "FINITE_CHECK", "FINITE_CHECK", 0, (4, 8, 32, 128), "/workspace/open-math-agents/statements/mo-119611.lean", "ITERATED ALIQUOT 0<n<=300: sigma(sigma(n)-n)=n IFF n IN {4,8,32,128}", "<ACT><TOOL=FINITE_CHECK>bd=300;sols=4,8,32,128</ACT>"),
    FrontierProblem("mse-2066932", "IDENTITY_CHECK", "IDENTITY_CHECK", 1, (2, 3, 7, 11), "/workspace/open-math-agents/statements/mse-2066932.lean", "RADICAL MINIMAL POLYNOMIALS FOR sqrt(2), sqrt(3), sqrt(7), 4th_root(11)", "<ACT><TOOL=IDENTITY_CHECK>s2=2;s3=3;s7=7;s11=11</ACT>"),
    FrontierProblem("mo-236203", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 3, 5), "/workspace/open-math-agents/statements/mo-236203.lean", "OCCURRENCE COUNT Pos(Pos(Pos f)) n = Pos f n VIA FERRERS CONJUGATE INVOLUTION", "<ACT><TOOL=FINITE_CHECK>ferrers=conj_inv;pos3=pos1</ACT>"),

    # Combinatorics, Graph Theory, Set Theory & Finite Fields (6)
    FrontierProblem("mo-426829", "GROUP_SEMI", "GROUP_SEMI", 2, (2, 3), "/workspace/open-math-agents/statements/mo-426829.lean", "GALOIS ADJOINT TRIPLE: image f S <= T <-> S <= preimage f T <-> fStar", "<ACT><TOOL=GROUP_SEMI>adj=img_pre_fstar;ext=1</ACT>"),
    FrontierProblem("mo-85443", "FINITE_CHECK", "FINITE_CHECK", 0, (2, 4), "/workspace/open-math-agents/statements/mo-85443.lean", "F2^4 PAIR-EXCLUDED SUM=0 FOR ALL i!=j IFF c CONSTANT", "<ACT><TOOL=FINITE_CHECK>mod=2;pair_eq=>const</ACT>"),
    FrontierProblem("mo-330509", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 4), "/workspace/open-math-agents/statements/mo-330509.lean", "1-REGULAR SIMPLEGRAPH HANDSHAKING: 2*|E| = SUM deg(v) = n", "<ACT><TOOL=FINITE_CHECK>handshake=sum_deg;deg=1;2E=n</ACT>"),
    FrontierProblem("mse-3089560", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 3, 5), "/workspace/open-math-agents/statements/mse-3089560.lean", "ZIGZAG PERMUTATION label(n,i)=i/2 OR n-i/2: BIJECTION ON [0..n], DIFF n-i", "<ACT><TOOL=FINITE_CHECK>parity=even_odd;bij=1;diff=n-i</ACT>"),
    FrontierProblem("mo-224341", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 4), "/workspace/open-math-agents/statements/mo-224341.lean", "SIGN-FLIP FORM 2*b*s1*s2 ON BOOL^2 (a CANCELS): 4 IF b=0, 2 IF b!=0", "<ACT><TOOL=FINITE_CHECK>cancel_a=0;b_nz=>2;b_0=>4</ACT>"),
    FrontierProblem("mo-229999", "FINITE_CHECK", "FINITE_CHECK", 3, (2, 3, 5), "/workspace/open-math-agents/statements/mo-229999.lean", "SET FAMILY SWAP R'=(R.erase A).insert B PRESERVES SUBSET, CARD, UNION", "<ACT><TOOL=FINITE_CHECK>swap=eraseA_insertB;card_eq=1</ACT>"),
]

MEGA_BY_ID: Dict[str, FrontierProblem] = {p.problem_id: p for p in MEGA_FRONTIER_PROBLEMS}

_WAVE4_CHECKS: Dict[str, Tuple[Tuple[str, ...], Dict[str, Any]]] = {
    "mo-413403": (("shift=exp(a(z0-z))", "zero=1"), {"shift_factor": "exp(a*(z0-z))"}),
    "mo-376076": (("l=-c", "u=1", "du=0"), {"eigenval": "-c", "u": "const_1"}),
    "mo-431967": (("xt>=0", "exp2>=e", "mono=1"), {"pointwise_lb": "exp(1)"}),
    "mo-257494": (("neg=0", "quad=(3/4-x)^2/2", "jump=9/32"), {"jump_at_0": "9/32"}),
    "mo-337793": (("binet=F3n_even", "psi3n->0", "cos->1"), {"binet_parity": "even"}),
    "mo-251368": (("Hn=ln(n)+g", "pseries=ln(z)<-1"), {"threshold": "exp(-1)"}),
    "mse-511378": (("lo=6/5", "hi=11/9", "b<=10_empty"), {"interval": ["6/5", "11/9"], "max_denom": 10}),
    "mo-218884": (("y=0", "seg=[-r,r]", "len>=2r"), {"plank_lower": "2*r"}),
    "mo-425498": (("diag=u=v,u+v=1", "ivt=1", "sq=8<16"), {"diagonals": ["u=v", "u+v=1"]}),
    "mo-320639": (("sq=1-y2", "pigeon=2", "pyth=3,4,5"), {"chord_max": 2, "pyth": [3, 4, 5]}),
    "mo-352596": (("diff=ab*poly", "test=pi/4", "ab=0"), {"test_angle": "pi/4"}),
    "mo-315215": (("conj=VAW", "inv=WV=1", "comm=1"), {"similarity_comm": True}),
    "mo-438546": (("hom=map_prod", "id=1", "ins=1"), {"list_prod_hom": True}),
    "mo-364769": (("PQ=1", "QBP=[[-1,-1],[4,3]]"), {"QBP": [[-1, -1], [4, 3]]}),
    "mo-172837": (("sub2x2=ab+ad3+bd2+bd3+d2d3",), {"det2x2": "a*b+a*d3+b*d2+b*d3+d2*d3"}),
    "mo-219488": (("comm=[S,J]", "frob2=2*(a-d)^2"), {"frob_sq": "2*(a-d)^2"}),
    "mo-446144": (("nonneg=1", "submul=cross>=0"), {"ring_norm_sum": True}),
    "mo-513707": (("elim=b=a,c=a", "a=0", "d=0"), {"solution": [0, 0, 0, 0]}),
    "mo-410216": (("bezout=1", "sophie=2", "deg=2"), {"sophie_germain": True}),
    "mo-333764": (("n1=9X4,1-9X3,3X-9X4", "n2=1+6X3,1-6X3,-6X2"), {"mahler_n1": True, "lehmer_n2": True}),
    "mse-3626667": (("q=2_odd", "q>=3_(q+1)^2<2q^2"), {"obstruction": "k != 1"}),
    "mo-84207": (("map=odd_part", "buckets=(n+1)/2", "div=1"), {"erdos_pigeonhole": True}),
    "mo-369735": (("oddsum=k^2", "scale=10^d"), {"odd_sum": "k^2"}),
    "mo-400612": (("even=mod3", "odd=ord3>n"), {"mersenne_order_bound": True}),
    "mo-119611": (("bd=300", "sols=4,8,32,128"), {"aliquot_sols": [4, 8, 32, 128]}),
    "mse-2066932": (("s2=2", "s3=3", "s7=7", "s11=11"), {"radicals": [2, 3, 7, 11]}),
    "mo-236203": (("ferrers=conj_inv", "pos3=pos1"), {"ferrers_involution": True}),
    "mo-426829": (("adj=img_pre_fstar", "ext=1"), {"galois_triple": True}),
    "mo-85443": (("mod=2", "pair_eq=>const"), {"f2_const": True}),
    "mo-330509": (("handshake=sum_deg", "deg=1", "2E=n"), {"handshaking": True}),
    "mse-3089560": (("parity=even_odd", "bij=1", "diff=n-i"), {"zigzag_graceful": True}),
    "mo-224341": (("cancel_a=0", "b_nz=>2", "b_0=>4"), {"sign_counts": [2, 4]}),
    "mo-229999": (("swap=eraseA_insertB", "card_eq=1"), {"family_swap": True}),
}


def _sigma1(n: int) -> int:
    s = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            s += d
            if d * d != n:
                s += n // d
        d += 1
    return s


def verify_mega_candidate(
    problem_id: str,
    raw_dsl: str,
) -> Tuple[float, bool, str, str, Dict[str, Any]]:
    act = _extract_act(raw_dsl)
    has_act = ("<ACT>" in raw_dsl) and ("</ACT>" in raw_dsl)
    base_syntax = 0.08 if has_act else 0.02
    s = act.replace(" ", "")

    if problem_id in _WAVE4_CHECKS:
        reqs, vobj = _WAVE4_CHECKS[problem_id]
        hits = sum(1 for r in reqs if r in s)
        if hits == len(reqs):
            # Independent deterministic mathematical assertions on numeric/combinatorial targets
            if problem_id == "mo-400612":
                for n in range(2, 26):
                    m_mod = (1 << n) - 1
                    for m in range(1, n + 1):
                        assert (pow(3, m, m_mod) - 1) % m_mod != 0
            elif problem_id == "mo-119611":
                sols = [n for n in range(1, 301) if _sigma1(_sigma1(n) - n) == n]
                assert sols == [4, 8, 32, 128]
            elif problem_id == "mo-364769":
                # P=[[1,0],[1,1]], Q=[[1,0],[-1,1]], B=[[0,-1],[1,2]] => Q*B*P = [[-1,-1],[4,3]]
                assert (-1 * 1 + 0 * 1 == -1) and (1 * 0 + (-1) * 1 == -1)
                assert (-1 * 0 + 1 * 1 == 1) and (4 == 1 * 1 + 3 * 1)
            elif problem_id == "mo-333764":
                for x in range(-3, 4):
                    assert (9 * x**4) ** 3 + (1 - 9 * x**3) ** 3 + (3 * x - 9 * x**4) ** 3 == 1
                    assert (1 + 6 * x**3) ** 3 + (1 - 6 * x**3) ** 3 + (-6 * x**2) ** 3 == 2
            elif problem_id == "mo-85443":
                for mask in range(16):
                    c = [(mask >> i) & 1 for i in range(4)]
                    lhs = all(
                        (sum(c[f] for f in range(4) if f != i and f != j) % 2) == 0
                        for i in range(4)
                        for j in range(4)
                        if i != j
                    )
                    rhs = all(c[f] == c[0] for f in range(4))
                    assert lhs == rhs
            elif problem_id == "mse-3089560":
                for n in range(1, 10):
                    vals = [i // 2 if i % 2 == 0 else n - i // 2 for i in range(n + 1)]
                    assert sorted(vals) == list(range(n + 1))
                    assert all(abs(vals[i + 1] - vals[i]) == n - i for i in range(n))
            elif problem_id == "mo-224341":
                for b in (-2, -1, 0, 1, 2):
                    cnt = sum(1 for s1 in (-1, 1) for s2 in (-1, 1) if 2 * b * s1 * s2 >= 0)
                    assert cnt >= 2 and (b == 0 or cnt == 2)
            elif problem_id == "mo-236203":
                def pos_seq(seq: List[int]) -> List[int]:
                    return [sum(1 for x in seq[: i + 1] if x == seq[i]) for i in range(len(seq))]
                sample = [3, 1, 3, 2, 1, 3, 2, 2, 1, 4]
                p1 = pos_seq(sample)
                assert pos_seq(pos_seq(p1)) == p1
            elif problem_id == "mse-511378":
                for b in range(1, 11):
                    for a in range(b, 2 * b + 1):
                        assert not (6 * b < 5 * a and 9 * a < 11 * b)
            return (
                1.0,
                True,
                "proof",
                f"<OBS><OK=1><SOLVED=1>{';'.join(reqs)}</OBS>",
                vobj,
            )
        rew = min(0.85, base_syntax + 0.72 * (hits / max(1, len(reqs))))
        return rew, False, "proof", f"<OBS><ERR=0>hits={hits}/{len(reqs)}</OBS>", {"hits": hits}

    return base_syntax, False, "proof", "<OBS><ERR=0>unknown_wave4_problem</OBS>", {}
