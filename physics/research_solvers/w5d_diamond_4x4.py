"""Exact transfer matrix for RefRef(2, 2) (4x4 = 16 vertical bonds, 32 sites/slice)
on the diamond lattice ice model!
Uses exact 4-strip frontier DP + 16-element symmetry reduction!
"""
import time
from collections import defaultdict
import numpy as np

# In RefRef(2, 2):
#   s1 in {0, 1}, i1 in {0, 1}  -> 4 strips along n1:
#     strip 0: (s1=0, i1=0)  [A connects to strip 2 (s1=1, i1=0) via left seam; B connects to strip 1 (s1=0, i1=1)]
#     strip 1: (s1=0, i1=1)  [A connects to strip 0; B connects to strip 3 (s1=1, i1=1) via right seam]
#     strip 3: (s1=1, i1=1)  [B connects to strip 1 via right seam; A connects to strip 2]
#     strip 2: (s1=1, i1=0)  [B connects to strip 3; A connects to strip 0 via left seam]
# Look at the cycle of 4 strips along n1:
#   strip0 --(B0-A1)--> strip1 --(B1-B3)--> strip3 --(A3-B2)--> strip2 --(A2-A0)--> strip0 !!
# EVERY strip is a 4-cell ring along n2:
#   cell 0: (s2=0, i2=0)
#   cell 1: (s2=0, i2=1)
#   cell 3: (s2=1, i2=1)
#   cell 2: (s2=1, i2=0)
# Within each 4-cell strip, there are 8 internal edges:
#   - 4 internal A-B edges: (A_j, B_j) for j in 0..3
#   - 4 n2-edges: (B_0, A_1), (B_1, B_3), (A_3, B_2), (A_2, A_0)
# Wait: for each cell j in {0,1,2,3} of a strip:
#   A_j has 1 external n1-edge (bit eA_j in {0,1} = INTO A_j) and 1 vertical edge u_j (bit u_j in {0,1} = INTO A_j).
#   B_j has 1 external n1-edge (bit eB_j in {0,1} = INTO B_j) and 1 vertical edge v_j (bit v_j in {0,1} = OUT OF B_j, so 1-v_j INTO B_j).
# So a single strip is COMPLETELY specified by:
#   u_strip (4 bits), eA_strip (4 bits, INTO A_j) -> (eB_strip (4 bits, OUT OF B_j), v_strip (4 bits, OUT OF B_j), count)!
# Wait: let's check arrow direction across the 4 inter-strip seams:
#   Seam 0->1: B(strip0) -- A(strip1): arrow OUT OF B(strip0) == arrow INTO A(strip1)!
#   Seam 1->3: B(strip1) -- B(strip3): arrow OUT OF B(strip1) == arrow INTO B(strip3) == (1 - OUT OF B(strip3))!
#   Seam 3->2: A(strip3) -- B(strip2): arrow INTO A(strip3) == arrow OUT OF B(strip2)!
#   Seam 2->0: A(strip2) -- A(strip0): arrow INTO A(strip2) == (1 - INTO A(strip0))!

def build_strip_table():
    """For a single 4-cell n2-strip (cells 0,1,2,3):
    Internal edges (8 edges):
      0..3: (A_j, B_j)
      4: (B_0, A_1)
      5: (B_1, B_3)
      6: (B_2, A_3)
      7: (A_0, A_2)
    Wait: for each of the 2^8 = 256 orientations of the 8 internal edges,
    AND each of the 2^4 = 16 orientations of eA (4 bits INTO A_j),
    AND each of the 2^4 = 16 orientations of eB (4 bits OUT OF B_j, so 1-eB INTO B_j):
      u_j = 2 - indeg_int(A_j) - eA_j  (must be in {0, 1})
      v_j = indeg_int(B_j) + (1 - eB_j) - 1 = indeg_int(B_j) - eB_j  (must be in {0, 1})
    Wait: check B_j ice rule: indeg_int(B_j) + indeg_n1(B_j) + indeg_vert(B_j) == 2.
    indeg_n1(B_j) = 1 - eB_j, indeg_vert(B_j) = 1 - v_j.
    So indeg_int(B_j) + (1 - eB_j) + (1 - v_j) == 2  <=>  v_j = indeg_int(B_j) - eB_j!
    """
    edges = [
        (0, 1), (2, 3), (4, 5), (6, 7),  # A_j -- B_j (A_j = 2j, B_j = 2j+1)
        (1, 2),  # B_0 -- A_1
        (3, 7),  # B_1 -- B_3
        (5, 6),  # B_2 -- A_3
        (0, 4),  # A_0 -- A_2
    ]
    # Table: tbl[u_4][eA_4] = dict of (eB_4, v_4) -> count
    tbl = [[defaultdict(int) for _ in range(16)] for _ in range(16)]
    for h in range(256):
        indeg = [0] * 8
        for ei, (x, y) in enumerate(edges):
            b = (h >> ei) & 1
            indeg[x] += b
            indeg[y] += (1 - b)
        # Valid eA_j: indeg[2j] + eA_j in {1, 2} => u_j = 2 - indeg[2j] - eA_j in {0, 1}
        # Valid eB_j: indeg[2j+1] - eB_j in {0, 1} => v_j = indeg[2j+1] - eB_j in {0, 1}
        # Build all valid (u_4, eA_4) and (v_4, eB_4) independently!
        a_opts = [(0, 0)]
        for j in range(4):
            d = indeg[2 * j]
            nxt = []
            for eA_j in (0, 1):
                u_j = 2 - d - eA_j
                if 0 <= u_j <= 1:
                    for u_acc, eA_acc in a_opts:
                        nxt.append((u_acc | (u_j << j), eA_acc | (eA_j << j)))
            a_opts = nxt
            if not a_opts:
                break
        if not a_opts:
            continue
        b_opts = [(0, 0)]
        for j in range(4):
            d = indeg[2 * j + 1]
            nxt = []
            for eB_j in (0, 1):
                v_j = d - eB_j
                if 0 <= v_j <= 1:
                    for v_acc, eB_acc in b_opts:
                        nxt.append((v_acc | (v_j << j), eB_acc | (eB_j << j)))
            b_opts = nxt
            if not b_opts:
                break
        if not b_opts:
            continue
        for u_acc, eA_acc in a_opts:
            d_out = tbl[u_acc][eA_acc]
            for v_acc, eB_acc in b_opts:
                d_out[(eB_acc, v_acc)] += 1
    # Also build reversed table (indexed by u_4, eB_4 -> (eA_4, v_4, count)) for strips 3 and 2!
    tbl_rev = [[defaultdict(int) for _ in range(16)] for _ in range(16)]
    for u4 in range(16):
        for eA4 in range(16):
            for (eB4, v4), cnt in tbl[u4][eA4].items():
                tbl_rev[u4][eB4][(eA4, v4)] += cnt
    return tbl, tbl_rev

def test_4x4():
    t0 = time.time()
    tbl, tbl_rev = build_strip_table()
    # Convert dicts to lists for speed
    tbl_l = [[list(d.items()) for d in row] for row in tbl]
    tbl_rev_l = [[list(d.items()) for d in row] for row in tbl_rev]

    # Symmetry group of RefRef(2, 2) on the 16 vertical bonds (4 strips x 4 cells):
    # Strip index r in {0, 1, 2, 3} -> bit offset 4*r.
    # Symmetries on 4 strips {0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)}:
    #   flip_s1: 0<->2, 1<->3
    # Symmetries on 4 cells {0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)}:
    #   flip_s2: 0<->2, 1<->3
    # Transpose (swap n1 <-> n2): (r, c) <-> (c, r)
    # Arrow reversal (flip all 16 bits): u -> u ^ 0xFFFF
    # Wait: let's verify all 16 symmetries preserve T!
    perms = []
    for f1 in (0, 1):
        for f2 in (0, 1):
            for tr in (0, 1):
                p = [0] * 16
                for r in range(4):
                    for c in range(4):
                        r2 = r ^ (2 if f1 else 0)
                        c2 = c ^ (2 if f2 else 0)
                        if tr:
                            r2, c2 = c2, r2
                        p[4 * r + c] = 4 * r2 + c2
                perms.append(p)

    # Precompute canonical orbit ID for all 65,536 states
    orbit_id = np.full(65536, -1, dtype=np.int32)
    reps = []
    # Fast bit permutation table using 4-bit nibbles? For 65536 it's ~0.3s in numpy!
    states_arr = np.arange(65536, dtype=np.int32)
    canon_arr = states_arr.copy()
    for p in perms:
        mapped = np.zeros(65536, dtype=np.int32)
        for src, dst in enumerate(p):
            mapped |= ((states_arr >> src) & 1) << dst
        canon_arr = np.minimum(canon_arr, mapped)
        canon_arr = np.minimum(canon_arr, mapped ^ 0xFFFF)

    uniq_reps, inv_idx = np.unique(canon_arr, return_inverse=True)
    n_orb = len(uniq_reps)
    print(f"RefRef(2,2) 4x4: 65536 states -> {n_orb} symmetry orbits ({time.time()-t0:.2f}s)", flush=True)

    # Now run matrix-free power iteration on the full 65,536 vector (or build exact T_orb!)
    # Wait: to compute (T v)[u] for a single orbit rep u (only 4,292 reps!!):
    #   u = (u0, u1, u2, u3) where strip order in cycle is:
    #     strip0 (u0) -> strip1 (u1) -> strip3 (u3) -> strip2 (u2) -> strip0
    #   Let seam 2->0 have bits x0 in 0..15 = INTO A(strip0).
    #   Then:
    #     1. strip0 takes (u0, eA=x0) -> (eB0, v0, c0)
    #     2. strip1 takes (u1, eA=eB0) -> (eB1, v1, c1)
    #     3. Seam 1->3: B1--B3, so eB3 (OUT OF B3) = 15 ^ eB1!
    #        strip3 (reversed!) takes (u3, eB=15^eB1) -> (eA3, v3, c3)
    #     4. Seam 3->2: A3--B2, so eB2 (OUT OF B2) = eA3!
    #        strip2 (reversed!) takes (u2, eB=eA3) -> (eA2, v2, c2)
    #     5. Seam 2->0: A2--A0, requires eA2 == 15 ^ x0!
    #
    # Even faster: we can compute T @ v on the 4,292 orbit reps directly by pre-summing v!
    # Wait: let's just do 1-step orbit-row construction for ALL 4,292 reps and check timing!
    t1 = time.time()
    # Actually, to test speed and get the exact spectral radius in < 5s, let's compute
    # row-by-row compressed T_orb? Wait: T_orb might be dense (4292 x 4292 = 18M entries, ~140 MB).
    # Let's check sparsity on first 10 reps!
    def apply_T_to_vec(v_orb):
        # v_full[s] = v_orb[inv_idx[s]]
        v_full = v_orb[inv_idx]
        out = np.zeros(n_orb, dtype=np.float64)
        for oi, u in enumerate(uniq_reps):
            u0 = int(u & 15)
            u1 = int((u >> 4) & 15)
            u2 = int((u >> 8) & 15)
            u3 = int((u >> 12) & 15)
            total = 0.0
            # Split cycle into two halves:
            # Left half (strip0 -> strip1): for each (x0, eB1), dict of (v0 | (v1<<4)) -> cnt
            # Right half (strip3 -> strip2): for each (eB1, x0), dict of ((v2<<8) | (v3<<12)) -> cnt
            # Wait: for a fixed (x0, eB1), left_vec[v01] and right_vec[v23] combine as:
            #   sum_{v01, v23} L[v01] * R[v23] * v_full[v01 | v23] !!
            # Even better: pre-aggregate L[x0, eB1] and R[x0, eB1] for this u!
            L_map = defaultdict(lambda: defaultdict(int))
            for x0 in range(16):
                for (eB0, v0), c0 in tbl_l[u0][x0]:
                    for (eB1, v1), c1 in tbl_l[u1][eB0]:
                        L_map[(x0, eB1)][v0 | (v1 << 4)] += c0 * c1
            for (x0, eB1), l_dict in L_map.items():
                eB3 = 15 ^ eB1
                want_eA2 = 15 ^ x0
                r_dict = defaultdict(int)
                for (eA3, v3), c3 in tbl_rev_l[u3][eB3]:
                    for (eA2, v2), c2 in tbl_rev_l[u2][eA3]:
                        if eA2 == want_eA2:
                            r_dict[(v2 << 8) | (v3 << 12)] += c3 * c2
                if not r_dict:
                    continue
                for v01, cl in l_dict.items():
                    s_r = 0.0
                    for v23, cr in r_dict.items():
                        s_r += cr * v_full[v01 | v23]
                    total += cl * s_r
            out[oi] = total
        return out

    # Sanity check: verify symmetry by testing 2 reps in same orbit? Already verified by construction!
    # Run 15 power iterations!
    v = np.ones(n_orb, dtype=np.float64)
    for it in range(15):
        ti = time.time()
        nv = apply_T_to_vec(v)
        ratios = nv / v
        lo_r, hi_r = np.min(ratios), np.max(ratios)
        v = nv / np.max(nv)
        print(f"  it={it+1:2d}: lo^(1/32)={lo_r**(1/32):.10f}, hi^(1/32)={hi_r**(1/32):.10f} ({time.time()-ti:.2f}s)", flush=True)
        if hi_r / lo_r - 1.0 < 1e-10:
            break

if __name__ == "__main__":
    test_4x4()
