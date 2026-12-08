import time
from collections import deque
from itertools import permutations, product

DIRS = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]

# Build 48 symmetries of O_h
OH_SYMS = []
for perm in permutations((0, 1, 2)):
    for signs in product((1, -1), repeat=3):
        OH_SYMS.append((perm, signs))

def apply_oh(p, sym):
    perm, signs = sym
    return (signs[0]*p[perm[0]], signs[1]*p[perm[1]], signs[2]*p[perm[2]])

def test_window(name, W, two_level=False, max_states=15000):
    t0 = time.time()
    W = sorted(W)
    w_idx = {p: i for i, p in enumerate(W)}
    nW = len(W)
    sym_maps = [[w_idx[apply_oh(p, sym)] for p in W] for sym in OH_SYMS]
    # Find inverse symmetry index and dir_under_sym
    inv_k = []
    for k in range(48):
        m = sym_maps[k]
        for k2 in range(48):
            m2 = sym_maps[k2]
            if all(m2[m[i]] == i for i in range(nW)):
                inv_k.append(k2)
                break
    dir_under_sym = [[DIRS.index(apply_oh(d, sym)) for d in DIRS] for sym in OH_SYMS]
    dir_idx = [w_idx[d] for d in DIRS]

    origin_and_N0 = 1 << w_idx[(0,0,0)]
    for di in dir_idx:
        origin_and_N0 |= (1 << di)

    # shift_W[d]: maps index of p in W to index of p - d in W
    shift_W = []
    for dx, dy, dz in DIRS:
        pairs = []
        for i, (x, y, z) in enumerate(W):
            q = (x - dx, y - dy, z - dz)
            if q in w_idx:
                pairs.append((i, w_idx[q]))
        shift_W.append(pairs)

    # extra_N_mask[i][j]: neighbors of DIRS[i] (and DIRS[i] itself) expressed relative to DIRS[j]
    extra_N_mask = [[0]*6 for _ in range(6)]
    for i, c_prev in enumerate(DIRS):
        pts = [c_prev] + [(c_prev[0]+d[0], c_prev[1]+d[1], c_prev[2]+d[2]) for d in DIRS]
        for j, cj in enumerate(DIRS):
            m = 0
            for p in pts:
                q = (p[0]-cj[0], p[1]-cj[1], p[2]-cj[2])
                if q in w_idx:
                    m |= (1 << w_idx[q])
            extra_N_mask[i][j] = m

    # gc_N_mask[i][g][j]: grandchild c_prev + DIRS[g] and its neighbors expressed relative to DIRS[j]
    gc_N_mask = [[[0]*6 for _ in range(6)] for _ in range(6)]
    for i, c_prev in enumerate(DIRS):
        for g, dg in enumerate(DIRS):
            gc = (c_prev[0]+dg[0], c_prev[1]+dg[1], c_prev[2]+dg[2])
            pts = [gc] + [(gc[0]+d[0], gc[1]+d[1], gc[2]+d[2]) for d in DIRS]
            for j, cj in enumerate(DIRS):
                m = 0
                for p in pts:
                    q = (p[0]-cj[0], p[1]-cj[1], p[2]-cj[2])
                    if q in w_idx:
                        m |= (1 << w_idx[q])
                gc_N_mask[i][g][j] = m

    canon_cache = {}
    def canon(mask):
        res = canon_cache.get(mask)
        if res is not None:
            return res
        best = mask
        best_k = 0
        # Fast bit extraction
        bits = []
        mm = mask
        while mm:
            lsb = mm & -mm
            bits.append(lsb.bit_length() - 1)
            mm ^= lsb
        for k, perm in enumerate(sym_maps):
            m2 = 0
            for b in bits:
                m2 |= (1 << perm[b])
            if m2 < best:
                best = m2
                best_k = k
        res = (best, best_k)
        canon_cache[mask] = res
        return res

    # Root mask: lexicographically <= (0,0,0) in (z,y,x)
    root_mask = 0
    for i, (x, y, z) in enumerate(W):
        if (z, y, x) <= (0, 0, 0):
            root_mask |= (1 << i)
    root_c, _ = canon(root_mask)

    state_id = {root_c: 0}
    states = [root_c]
    # Transitions:
    # For 1-level: trans[s] = list of tuples of child state ids (one tuple per subset C of free dirs)
    # For 2-level: trans[s] = list of (C_tuple, [(c0_sub_mask, [child_ids for j>=1]) ...])
    trans_1 = []
    trans_2 = []
    q = deque([0])
    while q:
        sid = q.popleft()
        mask = states[sid]
        free = [d for d in range(6) if not (mask & (1 << dir_idx[d]))]
        B0 = mask | origin_and_N0
        shifted_B0 = {}
        for d in free:
            sm = 0
            for src, dst in shift_W[d]:
                if B0 & (1 << src):
                    sm |= (1 << dst)
            shifted_B0[d] = sm

        nf = len(free)
        if not two_level:
            tlist = []
            for sub in range(1 << nf):
                chosen = [free[b] for b in range(nf) if (sub >> b) & 1]
                kids = []
                for idx_c, dj in enumerate(chosen):
                    cm = shifted_B0[dj]
                    for idx_p in range(idx_c):
                        cm |= extra_N_mask[chosen[idx_p]][dj]
                    cc, _ = canon(cm)
                    cid = state_id.get(cc)
                    if cid is None:
                        cid = len(states)
                        state_id[cc] = cid
                        states.append(cc)
                        q.append(cid)
                        if len(states) > max_states:
                            print(f"[{name} 1L] exceeded {max_states} states, aborting")
                            return
                    kids.append(cid)
                tlist.append(tuple(kids))
            trans_1.append(tlist)
        else:
            # 2-level: partition by chosen subset C (as bitmask of free), and if |C|>=2 also by c0's immediate children!
            # We represent each state s's generating function split by its chosen-subset index (or we just store F_s = sum_sub T_{s,sub}).
            tlist = []
            for sub in range(1 << nf):
                chosen = [free[b] for b in range(nf) if (sub >> b) & 1]
                if len(chosen) == 0:
                    tlist.append(("leaf",))
                elif len(chosen) == 1:
                    dj = chosen[0]
                    cc, _ = canon(shifted_B0[dj])
                    cid = state_id.get(cc)
                    if cid is None:
                        cid = len(states)
                        state_id[cc] = cid
                        states.append(cc)
                        q.append(cid)
                        if len(states) > max_states:
                            print(f"[{name} 2L] exceeded {max_states} states, aborting")
                            return
                    tlist.append(("single", cid))
                else:
                    d0 = chosen[0]
                    c0_cc, c0_k = canon(shifted_B0[d0])
                    c0_id = state_id.get(c0_cc)
                    if c0_id is None:
                        c0_id = len(states)
                        state_id[c0_cc] = c0_id
                        states.append(c0_cc)
                        q.append(c0_id)
                        if len(states) > max_states:
                            print(f"[{name} 2L] exceeded {max_states} states, aborting")
                            return
                    # Enumerate c0's free dirs in c0's canonical frame
                    c0_free = [d for d in range(6) if not (c0_cc & (1 << dir_idx[d]))]
                    c0_inv_k = inv_k[c0_k]
                    c0_nf = len(c0_free)
                    branches = []
                    for sub0 in range(1 << c0_nf):
                        # c0's chosen dirs in u's frame:
                        gc_u = [dir_under_sym[c0_inv_k][c0_free[b]] for b in range(c0_nf) if (sub0 >> b) & 1]
                        rest_ids = []
                        for idx_c in range(1, len(chosen)):
                            dj = chosen[idx_c]
                            cm = shifted_B0[dj]
                            for idx_p in range(idx_c):
                                cm |= extra_N_mask[chosen[idx_p]][dj]
                            for g_u in gc_u:
                                cm |= gc_N_mask[d0][g_u][dj]
                            cc, _ = canon(cm)
                            cid = state_id.get(cc)
                            if cid is None:
                                cid = len(states)
                                state_id[cc] = cid
                                states.append(cc)
                                q.append(cid)
                                if len(states) > max_states:
                                    print(f"[{name} 2L] exceeded {max_states} states, aborting")
                                    return
                            rest_ids.append(cid)
                        branches.append((sub0, tuple(rest_ids)))
                    tlist.append(("multi", c0_id, branches))
            trans_2.append(tlist)

    nS = len(states)
    t_build = time.time() - t0

    # Binary search for minimum mu (maximum x = 1/mu) where fixed point converges!
    if not two_level:
        def converges(mu):
            x = 1.0 / mu
            F = [0.0] * nS
            for it in range(400):
                F_new = [0.0] * nS
                mx_diff = 0.0
                for s in range(nS):
                    acc = 0.0
                    for kids in trans_1[s]:
                        p = 1.0
                        for c in kids:
                            p *= F[c]
                        acc += p
                    v = x * acc
                    if v > 1e6:
                        return False
                    diff = abs(v - F[s])
                    if diff > mx_diff:
                        mx_diff = diff
                    F_new[s] = v
                F = F_new
                if mx_diff < 1e-11:
                    return True
            return False
    else:
        # F_sub[s][sub] is the generating function for state s choosing subset sub
        # F_tot[s] = sum_sub F_sub[s][sub]
        def converges(mu):
            x = 1.0 / mu
            F_sub = [[0.0] * len(trans_2[s]) for s in range(nS)]
            F_tot = [0.0] * nS
            for it in range(400):
                F_sub_new = [[0.0] * len(trans_2[s]) for s in range(nS)]
                F_tot_new = [0.0] * nS
                mx_diff = 0.0
                for s in range(nS):
                    tot = 0.0
                    for sub, item in enumerate(trans_2[s]):
                        kind = item[0]
                        if kind == "leaf":
                            v = x
                        elif kind == "single":
                            v = x * F_tot[item[1]]
                        else:
                            c0_id = item[1]
                            acc = 0.0
                            f_c0 = F_sub[c0_id]
                            for sub0, rest_ids in item[2]:
                                p = f_c0[sub0]
                                for r in rest_ids:
                                    p *= F_tot[r]
                                acc += p
                            v = x * acc
                        if v > 1e6:
                            return False
                        F_sub_new[s][sub] = v
                        tot += v
                    diff = abs(tot - F_tot[s])
                    if diff > mx_diff:
                        mx_diff = diff
                    F_tot_new[s] = tot
                F_sub = F_sub_new
                F_tot = F_tot_new
                if mx_diff < 1e-11:
                    return True
            return False

    lo, hi = 8.0, 12.0
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if converges(mid):
            hi = mid
        else:
            lo = mid
    print(f"[{name} {'2L' if two_level else '1L'}] |W|={nW}, states={nS}, build={t_build:.2f}s, mu <= {hi:.6f} (total={time.time()-t0:.2f}s)", flush=True)

if __name__ == "__main__":
    W_r1 = [(x,y,z) for x in range(-1,2) for y in range(-1,2) for z in range(-1,2) if abs(x)+abs(y)+abs(z) <= 1]
    W_r2 = [(x,y,z) for x in range(-2,3) for y in range(-2,3) for z in range(-2,3) if abs(x)+abs(y)+abs(z) <= 2]
    W_cube = [(x,y,z) for x in range(-1,2) for y in range(-1,2) for z in range(-1,2)]
    test_window("r1", W_r1, two_level=False)
    test_window("r1", W_r1, two_level=True)
    test_window("r2", W_r2, two_level=False)
    test_window("r2", W_r2, two_level=True)
    test_window("cube3x3x3", W_cube, two_level=False)
    test_window("cube3x3x3", W_cube, two_level=True)
