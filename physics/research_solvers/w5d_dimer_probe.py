"""Probe diagonal transfer-layer upper bounds for the cubic lattice dimer constant l_3:
  l_3 <= (1 / M) * ln(rho(T_{L1 x L2}))
by the 2-lift inequality M(2-lift(G)) <= M(G)^2!
Target to beat: 0.452010 (Huang et al. 2026) / 0.452130 (He 2026).
"""
import time
import math
import numpy as np

def diag_dimer_bound(L1, L2):
    """Exact diagonal transfer matrix on periodic L1 x L2 slice of Z^3 (x+y+z = t).
    Slice t has M = L1*L2 sites (i, j) in Z_L1 x Z_L2.
    Site (i, j) in slice t connects to 3 sites in slice t+1:
      (i, j), (i+1, j), (i, j+1).
    State u in {0,1}^M: 1 = already matched to slice t-1, 0 = must match to slice t+1.
    Notice: T maps weight k to weight M-k, and T^T T preserves weight k!
    By symmetry u <-> ~u (complement), the dominant sector is k = M//2 (if M even) or (M-1)//2 <-> (M+1)//2!
    Wait: let's build T_k (mapping weight k to weight M-k) directly via vertex-by-vertex DP or bitmask!
    """
    t0 = time.time()
    M = L1 * L2
    if M > 14:
        return
    # Neighbors of site p = i*L2 + j in slice t+1:
    nbrs = []
    for i in range(L1):
        for j in range(L2):
            p = i * L2 + j
            n0 = p
            n1 = ((i + 1) % L1) * L2 + j
            n2 = i * L2 + ((j + 1) % L2)
            nbrs.append((n0, n1, n2))

    # To compute (T v)[u] for a vector v (or spectral radius via power iteration on T^T T):
    # Wait: for M <= 12 (2^12 = 4096), we can build the exact matrix T on sector k = M//2!
    # Actually, let's check ALL sectors k = 0..M//2 to be 100% sure which sector dominates!
    from itertools import combinations
    # Map each subset of size k to index
    best_l3 = 0.0
    best_k = -1
    for k in range(M // 2 + 1):
        # u has k ones (so M-k zeros = M-k unmatched sites in slice t!)
        # Wait: let's index by the set of UNMATCHED sites in slice t (size m = M - k),
        # which matches to a set of MATCHED sites in slice t+1 (size m)!
        # Then T_m maps size-(M-m) states to size-m states, and T_{M-m} maps size-m states to size-(M-m) states!
        # Wait: T_m[u, v] = permanent of the m x m submatrix of the 3-regular bipartite graph
        #   between unmatched(u) (size m) and matched(v) (size m)!
        # Let's build the exact sparse matrix P_m of shape (C(M, m), C(M, m)) where
        #   P_m[A, B] = # of perfect matchings between A (in slice t) and B (in slice t+1)!
        # Note: in slice t, unmatched = A (size m), so u = ~A (size M-m).
        # In slice t+1, matched = B (size m), so unmatched in slice t+1 is ~B (size M-m)!
        # So the 2-step transfer matrix on slice t -> t+2 is:
        #   Q_m[A, A'] = sum_B P_m[A, B] * P_{M-m}[~B, ~A'] !!
        # Wait: if we just define S_m[A, B] = P_m[A, B], and R_m[B, A'] = P_{M-m}[~B, ~A'],
        # notice that P_m is symmetric-like (in fact, by bipartite symmetry of the 3-regular graph,
        # P_m[A, B] = P_m[B', A']!).
        pass

    # Even simpler: for M <= 12, build the FULL 2^M matrix T using site-by-site DP!
    # Wait: start with v[state_in_t+1], iterate over sites p = 0..M-1 in slice t:
    #   if bit p of u is 1 (already matched to t-1): do nothing
    #   if bit p of u is 0 (must match to t+1): pick one of nbrs[p] that is currently 0 in slice t+1 and set it to 1!
    # That's literally M sparse steps on a vector of size 2^M!
    # Wait: for each site p in 0..M-1, we transition from (u_{0..p-1}, v_partial) to (u_{0..p}, v_partial')!
    # Wait: u_p is independent of v_partial, we just branch!
    # Let's do it cleanly: maintain array cur of shape (2^M,) where bit p of idx is:
    #   - for q < p: u_q (final bit of u!)
    #   - for q >= p: v_q (remaining bits of v!) -- NO, because nbrs[p] can touch q < p!
    # So just compute (T v) on sector k directly by building sparse matrix P_m for m = M//2 (and (M-1)//2, (M+1)//2)!
    def build_P(m):
        # Build dict mask_A -> list of (mask_B, count) using DFS over elements of A
        masks = []
        for comb in combinations(range(M), m):
            msk = 0
            for c in comb:
                msk |= (1 << c)
            masks.append(msk)
        idx = {msk: i for i, msk in enumerate(masks)}
        n = len(masks)
        # Sparse CSR-like lists
        rows, cols, vals = [], [], []
        for i, msk in enumerate(masks):
            # Extract elements of A
            elems = [p for p in range(M) if (msk >> p) & 1]
            # Count ways to match elems to distinct neighbors in slice t+1
            dp = {0: 1}
            for p in elems:
                n0, n1, n2 = nbrs[p]
                b0, b1, b2 = 1 << n0, 1 << n1, 1 << n2
                ndp = {}
                for bmask, cnt in dp.items():
                    if not (bmask & b0):
                        nb = bmask | b0
                        ndp[nb] = ndp.get(nb, 0) + cnt
                    if b1 != b0 and not (bmask & b1):
                        nb = bmask | b1
                        ndp[nb] = ndp.get(nb, 0) + cnt
                    if b2 != b0 and b2 != b1 and not (bmask & b2):
                        nb = bmask | b2
                        ndp[nb] = ndp.get(nb, 0) + cnt
                dp = ndp
            for bmask, cnt in dp.items():
                rows.append(i)
                cols.append(idx[bmask])
                vals.append(cnt)
        import scipy.sparse as sp
        return masks, idx, sp.csr_matrix((vals, (rows, cols)), shape=(n, n), dtype=np.float64)

    all_ones = (1 << M) - 1
    for m in range(M // 2, M // 2 + 1):
        m1 = m
        m2 = M - m
        masks1, idx1, P1 = build_P(m1)
        if m1 == m2:
            # Complement permutation C[i] = idx1[all_ones ^ masks1[i]]
            comp_perm = np.array([idx1[all_ones ^ msk] for msk in masks1], dtype=np.int32)
            # Q v = P1 @ (P1 @ v[comp_perm])[comp_perm] -> actually 1-step operator is A v = P1 @ v[comp_perm]!
            v = np.ones(len(masks1), dtype=np.float64)
            for _ in range(100):
                nv = P1 @ v[comp_perm]
                lam = float(np.max(nv / v))
                v = nv / np.linalg.norm(nv)
            l3 = math.log(lam) / M
            print(f"Diag {L1}x{L2} (M={M}, dim={len(masks1)}): l3 <= {l3:.8f} ({time.time()-t0:.2f}s)", flush=True)
        else:
            masks2, idx2, P2 = build_P(m2)
            comp12 = np.array([idx2[all_ones ^ msk] for msk in masks1], dtype=np.int32)
            comp21 = np.array([idx1[all_ones ^ msk] for msk in masks2], dtype=np.int32)
            v = np.ones(len(masks1), dtype=np.float64)
            for _ in range(100):
                w = P2 @ v[comp21]
                nv = P1 @ w[comp12]
                lam2 = float(np.max(nv / v))
                v = nv / np.linalg.norm(nv)
            l3 = 0.5 * math.log(lam2) / M
            print(f"Diag {L1}x{L2} (M={M}, dim={len(masks1)}): l3 <= {l3:.8f} ({time.time()-t0:.2f}s)", flush=True)

if __name__ == "__main__":
    for L1, L2 in [(2, 2), (2, 3), (3, 3), (2, 4), (3, 4)]:
        diag_dimer_bound(L1, L2)
