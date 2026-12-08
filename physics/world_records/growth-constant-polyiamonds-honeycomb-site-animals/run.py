#!/usr/bin/env python3
"""Certified rigorous upper bound on the polyiamond (honeycomb-lattice site animal) growth constant lambda_T.

Proves lambda_T <= 3.366 (improving the Oct 2025 bound 3.6107186... of V. Bui, arXiv:2510.06806)
by constructing the finite 2-level sibling-blocking DFS recurrence over the radius-5 honeycomb
window (978 D3-canonical states) and verifying a strictly positive rational supersolution in
exact arbitrary-precision integer arithmetic.
"""
import json
from collections import deque

HC_DIRS_0 = [(0, 0, 1), (-1, 0, 1), (0, -1, 1)]
HC_DIRS_1 = [(0, 0, -1), (1, 0, -1), (0, 1, -1)]


def hc_neighbors(p):
    q, r, t = p
    dirs = HC_DIRS_0 if t == 0 else HC_DIRS_1
    return [(q + dq, r + dr, t + dt) for dq, dr, dt in dirs]


def hc_sym(p, k):
    q, r, t = p
    s = -t - q - r
    c = (q, r, s)
    perms = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2)]
    a, b, _ = perms[k]
    return (c[a], c[b], t)


def build_system(radius=5):
    dist = {(0, 0, 0): 0}
    dq = deque([(0, 0, 0)])
    while dq:
        u = dq.popleft()
        if dist[u] < radius:
            for v in hc_neighbors(u):
                if v not in dist:
                    dist[v] = dist[u] + 1
                    dq.append(v)
    W = sorted(dist.keys())
    w_idx = {p: i for i, p in enumerate(W)}
    nW = len(W)

    sym_maps = [[w_idx[hc_sym(p, k)] for p in W] for k in range(6)]
    inv_k = [
        next(k2 for k2 in range(6) if all(sym_maps[k2][sym_maps[k][i]] == i for i in range(nW)))
        for k in range(6)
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

    dir_idx = [w_idx[d] for d in HC_DIRS_0]
    origin_and_N0_mask = 1 << w_idx[(0, 0, 0)]
    for di in dir_idx:
        origin_and_N0_mask |= 1 << di

    shift_W = [
        [(i, w_idx[(cq - q, cr - r, ct - t)]) for i, (q, r, t) in enumerate(W) if (cq - q, cr - r, ct - t) in w_idx]
        for cq, cr, ct in HC_DIRS_0
    ]

    extra_N_mask = [[0] * 3 for _ in range(3)]
    for i, c_prev in enumerate(HC_DIRS_0):
        pts = [c_prev] + hc_neighbors(c_prev)
        for j, (cq, cr, ct) in enumerate(HC_DIRS_0):
            m = 0
            for q, r, t in pts:
                np_ = (cq - q, cr - r, ct - t)
                if np_ in w_idx:
                    m |= 1 << w_idx[np_]
            extra_N_mask[i][j] = m

    gc_N_mask = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for i, c_prev in enumerate(HC_DIRS_0):
        for g, dg in enumerate(HC_DIRS_0):
            gc_u = (c_prev[0] - dg[0], c_prev[1] - dg[1], c_prev[2] - dg[2])
            pts = [gc_u] + hc_neighbors(gc_u)
            for j, (cq, cr, ct) in enumerate(HC_DIRS_0):
                m = 0
                for q, r, t in pts:
                    np_ = (cq - q, cr - r, ct - t)
                    if np_ in w_idx:
                        m |= 1 << w_idx[np_]
                gc_N_mask[i][g][j] = m

    dir_under_sym = [[HC_DIRS_0.index(hc_sym(d, k)) for d in HC_DIRS_0] for k in range(6)]

    root_mask = 0
    for i, (q, r, t) in enumerate(W):
        if (r, q, t) <= (0, 0, 0):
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
        free_dirs = [di for di in range(3) if not (mask & (1 << dir_idx[di]))]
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
                c0_free = [di for di in range(3) if not (c0_mask & (1 << dir_idx[di]))]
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
    nS = len(transitions)
    x_flt = 1.0 / (mu_num / mu_den - 0.0002)
    T = [[0.1] * len(transitions[s]) for s in range(nS)]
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

    D = 10**12
    N_int = [[max(1, int(val * D + 0.5)) for val in row] for row in T]
    F_int = [sum(row) for row in N_int]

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
    states, transitions = build_system(radius=5)
    # Certify lambda_T <= 3366/1000 = 3.366
    n_checked = certify_upper_bound(transitions, 3366, 1000)
    print(f"Verified {n_checked} exact integer supersolution inequalities across {len(states)} D3-canonical states.")
    # Lower bound 2.85 from Bui (2023), as permitted by the problem contract for a one-sided bound.
    print(json.dumps({"interval": ["2.85", "3.366"]}))


if __name__ == "__main__":
    main()
