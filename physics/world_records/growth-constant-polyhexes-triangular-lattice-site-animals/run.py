#!/usr/bin/env python3
"""Certified rigorous upper bound on the polyhex (triangular-lattice site animal) growth constant lambda_H.

Proves lambda_H <= 5.7175 (improving the 2003 bound 5.9047 of Voge & Guttmann) by constructing
the finite 2-level sibling-blocking DFS recurrence over the radius-3 triangular-lattice window
(1,189 D6-canonical states) and verifying a strictly positive rational supersolution in exact
arbitrary-precision integer arithmetic.
"""
import json
from collections import deque

TRI_DIRS = [(1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1)]


def tri_dist(q, r):
    return (abs(q) + abs(r) + abs(q + r)) // 2


def tri_sym(q, r, k):
    s = -q - r
    c = (q, r, s)
    sign = 1 if k < 6 else -1
    rem = k % 6
    shift = rem // 2
    flip = rem % 2
    a, b = c[shift], c[(shift + 1) % 3]
    return (sign * a, sign * b) if flip == 0 else (sign * b, sign * a)


def build_system(radius=3):
    W = sorted(
        (q, r)
        for q in range(-radius, radius + 1)
        for r in range(-radius, radius + 1)
        if tri_dist(q, r) <= radius
    )
    w_idx = {p: i for i, p in enumerate(W)}
    nW = len(W)
    sym_maps = [[w_idx[tri_sym(q, r, k)] for (q, r) in W] for k in range(12)]
    inv_k = [
        next(k2 for k2 in range(12) if all(sym_maps[k2][sym_maps[k][i]] == i for i in range(nW)))
        for k in range(12)
    ]

    def canon_with_sym(mask):
        best = mask
        best_k = 0
        for k, perm in enumerate(sym_maps):
            m2 = 0
            mm = mask
            while mm:
                lsb = mm & -mm
                m2 |= 1 << perm[lsb.bit_length() - 1]
                mm ^= lsb
            if m2 < best:
                best = m2
                best_k = k
        return best, best_k

    dir_idx = [w_idx[d] for d in TRI_DIRS]
    origin_and_N0_mask = 1 << w_idx[(0, 0)]
    for di in dir_idx:
        origin_and_N0_mask |= 1 << di

    shift_W = [
        [(i, w_idx[(q - dq, r - dr)]) for i, (q, r) in enumerate(W) if (q - dq, r - dr) in w_idx]
        for dq, dr in TRI_DIRS
    ]

    extra_N_mask = [[0] * 6 for _ in range(6)]
    for i, d_prev in enumerate(TRI_DIRS):
        for j, d_curr in enumerate(TRI_DIRS):
            m = 0
            for dn in [(0, 0)] + TRI_DIRS:
                p = (d_prev[0] + dn[0] - d_curr[0], d_prev[1] + dn[1] - d_curr[1])
                if p in w_idx:
                    m |= 1 << w_idx[p]
            extra_N_mask[i][j] = m

    gc_N_mask = [[[0] * 6 for _ in range(6)] for _ in range(6)]
    for i, d_prev in enumerate(TRI_DIRS):
        for g, d_gc in enumerate(TRI_DIRS):
            gc = (d_prev[0] + d_gc[0], d_prev[1] + d_gc[1])
            for j, d_curr in enumerate(TRI_DIRS):
                m = 0
                for dn in [(0, 0)] + TRI_DIRS:
                    p = (gc[0] + dn[0] - d_curr[0], gc[1] + dn[1] - d_curr[1])
                    if p in w_idx:
                        m |= 1 << w_idx[p]
                gc_N_mask[i][g][j] = m

    dir_under_sym = [[TRI_DIRS.index(tri_sym(dq, dr, k)) for (dq, dr) in TRI_DIRS] for k in range(12)]

    root_mask = 0
    for i, (q, r) in enumerate(W):
        if (r, q) <= (0, 0):
            root_mask |= 1 << i
    root_c, _ = canon_with_sym(root_mask)

    states = [root_c]
    state_id = {root_c: 0}
    q = deque([0])

    def get_or_add(mask):
        cc, ck = canon_with_sym(mask)
        if cc not in state_id:
            state_id[cc] = len(states)
            states.append(cc)
            q.append(state_id[cc])
        return state_id[cc], ck

    transitions = []
    while q:
        sid = q.popleft()
        mask = states[sid]
        free_dirs = [di for di in range(6) if not (mask & (1 << dir_idx[di]))]
        B0 = mask | origin_and_N0_mask
        shifted_B0 = {}
        for di in free_dirs:
            sm = 0
            for src, dst in shift_W[di]:
                if B0 & (1 << src):
                    sm |= 1 << dst
            shifted_B0[di] = sm

        nf = len(free_dirs)
        sub_rules = []
        for sub in range(1 << nf):
            chosen = [free_dirs[k] for k in range(nf) if (sub & (1 << k))]
            m = len(chosen)
            if m == 0:
                sub_rules.append([(None, ())])
            elif m == 1:
                c0_sid, _ = get_or_add(shifted_B0[chosen[0]])
                sub_rules.append([(None, (c0_sid,))])
            else:
                d0 = chosen[0]
                c0_sid, c0_k = get_or_add(shifted_B0[d0])
                c0_inv_k = inv_k[c0_k]
                c0_mask = states[c0_sid]
                c0_free = [di for di in range(6) if not (c0_mask & (1 << dir_idx[di]))]
                base_masks = []
                for idx_c in range(1, m):
                    dj = chosen[idx_c]
                    cm = shifted_B0[dj]
                    for idx_p in range(idx_c):
                        cm |= extra_N_mask[chosen[idx_p]][dj]
                    base_masks.append(cm)
                terms = []
                nf0 = len(c0_free)
                for sub0 in range(1 << nf0):
                    gc_dirs_u = [dir_under_sym[c0_inv_k][c0_free[k]] for k in range(nf0) if (sub0 & (1 << k))]
                    rest_sids = []
                    for idx_c in range(1, m):
                        dj = chosen[idx_c]
                        cm = base_masks[idx_c - 1]
                        for g_u in gc_dirs_u:
                            cm |= gc_N_mask[d0][g_u][dj]
                        cj_sid, _ = get_or_add(cm)
                        rest_sids.append(cj_sid)
                    terms.append(((c0_sid, sub0), tuple(rest_sids)))
                sub_rules.append(terms)
        transitions.append(sub_rules)
    return states, transitions


def certify_upper_bound(transitions, mu_num, mu_den):
    """Find a candidate positive supersolution via float iteration, then certify it in 100% exact integer arithmetic."""
    nS = len(transitions)
    # Untrusted floating-point fixed-point iteration at slightly tighter mu to guarantee strict supersolution slack
    x_flt = 1.0 / (mu_num / mu_den - 0.0002)
    T = [[0.05] * len(transitions[s]) for s in range(nS)]
    F = [sum(T[s]) for s in range(nS)]
    for _ in range(600):
        T_new = []
        F_new = [0.0] * nS
        max_diff = 0.0
        for s in range(nS):
            row = []
            ft = 0.0
            for sub, terms in enumerate(transitions[s]):
                tot = 0.0
                for t_ref, f_refs in terms:
                    prod = 1.0 if t_ref is None else T[t_ref[0]][t_ref[1]]
                    for fs in f_refs:
                        prod *= F[fs]
                    tot += prod
                val = x_flt * tot
                d = abs(val - T[s][sub])
                if d > max_diff:
                    max_diff = d
                row.append(val)
                ft += val
            T_new.append(row)
            F_new[s] = ft
        T, F = T_new, F_new
        if max_diff < 1e-13:
            break

    # Convert to exact positive integers N[s][sub] representing y_{s,sub} = N[s][sub] / D
    D = 10**12
    N_int = [[max(1, int(val * D + 0.5)) for val in row] for row in T]
    F_int = [sum(row) for row in N_int]

    # Exact arbitrary-precision integer verification (ZERO floats used below):
    # We require for every (s, sub):
    #   (mu_den / mu_num) * sum_{term} (prod of factors / D^{deg}) <= N_int[s][sub] / D
    # Multiply both sides by mu_num * D^{max_deg}:
    #   mu_den * sum_{term} (prod_int * D^{max_deg - deg}) <= mu_num * N_int[s][sub] * D^{max_deg - 1}
    max_deg = 0
    for s in range(nS):
        for terms in transitions[s]:
            for t_ref, f_refs in terms:
                deg = (0 if t_ref is None else 1) + len(f_refs)
                if deg > max_deg:
                    max_deg = deg
    D_pow = [D**k for k in range(max_deg + 1)]

    checked_ineqs = 0
    for s in range(nS):
        for sub, terms in enumerate(transitions[s]):
            assert N_int[s][sub] > 0
            rhs_scaled = 0
            for t_ref, f_refs in terms:
                prod = 1 if t_ref is None else N_int[t_ref[0]][t_ref[1]]
                deg = 0 if t_ref is None else 1
                for fs in f_refs:
                    prod *= F_int[fs]
                    deg += 1
                rhs_scaled += prod * D_pow[max_deg - deg]
            lhs_scaled = mu_num * N_int[s][sub] * D_pow[max_deg - 1]
            if mu_den * rhs_scaled > lhs_scaled:
                raise AssertionError(f"Supersolution check failed at state={s}, sub={sub}")
            checked_ineqs += 1
    return checked_ineqs


def main():
    states, transitions = build_system(radius=3)
    # Certify lambda_H <= 57175/10000 = 5.7175
    n_checked = certify_upper_bound(transitions, 57175, 10000)
    print(f"Verified {n_checked} exact integer supersolution inequalities across {len(states)} D6-canonical states.")
    # Lower bound 4.80 from Voge & Guttmann (2003), as permitted by the problem contract for a one-sided bound.
    print(json.dumps({"interval": ["4.80", "5.7175"]}))


if __name__ == "__main__":
    main()
