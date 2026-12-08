import time
from itertools import permutations, product

DIRS = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
OH_SYMS = [(perm, signs) for perm in permutations((0, 1, 2)) for signs in product((1, -1), repeat=3)]

def apply_oh(p, sym):
    perm, signs = sym
    return (signs[0]*p[perm[0]], signs[1]*p[perm[1]], signs[2]*p[perm[2]])

def audit_polycubes(max_n=6):
    t0 = time.time()
    anims = {1: {frozenset([(0, 0, 0)])}}
    for n in range(2, max_n + 1):
        nxt = set()
        for anim in anims[n - 1]:
            for u in anim:
                for d in DIRS:
                    v = (u[0]+d[0], u[1]+d[1], u[2]+d[2])
                    if v not in anim and (v[2], v[1], v[0]) > (0, 0, 0):
                        nxt.add(anim | {v})
        anims[n] = nxt
    oeis = [1, 3, 15, 86, 534, 3481]
    for n in range(1, max_n + 1):
        assert len(anims[n]) == oeis[n-1], f"n={n}: got {len(anims[n])}, expected {oeis[n-1]}"
    print(f"Verified OEIS A001931 n=1..{max_n}: {[len(anims[n]) for n in range(1, max_n+1)]} ({time.time()-t0:.2f}s)", flush=True)

    W = sorted([(x,y,z) for x in range(-1,2) for y in range(-1,2) for z in range(-1,2)])
    w_idx = {p: i for i, p in enumerate(W)}
    nW = len(W)
    sym_maps = [[w_idx[apply_oh(p, sym)] for p in W] for sym in OH_SYMS]
    inv_k = [next(k2 for k2 in range(48) if all(sym_maps[k2][sym_maps[k][i]] == i for i in range(nW))) for k in range(48)]
    # Group composition: comp[k1][k2] applies k2 then k1
    comp = [[0]*48 for _ in range(48)]
    for k1 in range(48):
        for k2 in range(48):
            m1, m2 = sym_maps[k1], sym_maps[k2]
            comp[k1][k2] = next(k3 for k3 in range(48) if all(sym_maps[k3][i] == m1[m2[i]] for i in range(nW)))

    dir_idx = [w_idx[d] for d in DIRS]
    origin_and_N0 = 1 << w_idx[(0,0,0)]
    for di in dir_idx:
        origin_and_N0 |= (1 << di)

    shift_W = []
    for dx, dy, dz in DIRS:
        shift_W.append([(i, w_idx[(x-dx, y-dy, z-dz)]) for i, (x,y,z) in enumerate(W) if (x-dx, y-dy, z-dz) in w_idx])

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

    canon_cache = {}
    def canon(mask):
        res = canon_cache.get(mask)
        if res is not None:
            return res
        best = mask
        best_k = 0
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

    root_mask = 0
    for i, (x, y, z) in enumerate(W):
        if (z, y, x) <= (0, 0, 0):
            root_mask |= (1 << i)
    root_c, root_k = canon(root_mask)

    checked = 0
    for n in range(1, max_n + 1):
        for anim in anims[n]:
            explicit_blocked = {(0, 0, 0)}
            def is_blocked(v):
                return (v in explicit_blocked) or ((v[2], v[1], v[0]) <= (0, 0, 0))
            visited = set()

            def dfs(u, frame_k, canon_B):
                visited.add(u)
                # Verify invariant: every bit in canon_B maps via frame_k to a blocked world site
                mm = canon_B
                while mm:
                    lsb = mm & -mm
                    p = W[lsb.bit_length() - 1]
                    ps = apply_oh(p, OH_SYMS[frame_k])
                    wv = (u[0]+ps[0], u[1]+ps[1], u[2]+ps[2])
                    assert is_blocked(wv), f"INVARIANT FAILED at u={u}, wv={wv}"
                    mm ^= lsb
                free_dirs = [di for di in range(6) if not (canon_B & (1 << dir_idx[di]))]
                chosen = []
                for di in free_dirs:
                    ps = apply_oh(DIRS[di], OH_SYMS[frame_k])
                    wv = (u[0]+ps[0], u[1]+ps[1], u[2]+ps[2])
                    if (not is_blocked(wv)) and (wv in anim):
                        chosen.append(di)
                for d in DIRS:
                    ps = apply_oh(d, OH_SYMS[frame_k])
                    explicit_blocked.add((u[0]+ps[0], u[1]+ps[1], u[2]+ps[2]))

                B0 = canon_B | origin_and_N0
                shifted_B0 = {}
                for di in chosen:
                    sm = 0
                    for src, dst in shift_W[di]:
                        if B0 & (1 << src):
                            sm |= (1 << dst)
                    shifted_B0[di] = sm

                for idx_c, dj in enumerate(chosen):
                    cm = shifted_B0[dj]
                    for idx_p in range(idx_c):
                        cm |= extra_N_mask[chosen[idx_p]][dj]
                    cc, ck = canon(cm)
                    child_frame_k = comp[frame_k][inv_k[ck]]
                    ps = apply_oh(DIRS[dj], OH_SYMS[frame_k])
                    child_u = (u[0]+ps[0], u[1]+ps[1], u[2]+ps[2])
                    dfs(child_u, child_frame_k, cc)

            dfs((0, 0, 0), inv_k[root_k], root_c)
            assert visited == anim, f"Missed vertices: {anim - visited}"
            checked += 1
    print(f"AUDIT PASSED: 100% of {checked} polycubes (n=1..{max_n}) satisfied DFS blocking invariant! ({time.time()-t0:.2f}s)")

if __name__ == "__main__":
    audit_polycubes(6)
