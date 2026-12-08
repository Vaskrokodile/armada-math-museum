"""Test the 100%-rigorous reflected-torus transfer-matrix upper bound:
  w <= rho(T_{ref,ref}(2*m1, 2*m2))^(1 / (2 * (2*m1) * (2*m2)))
using ONLY the universal matrix inequality |Tr(A^(2k))| <= (Tr(A^T A))^k
(Weyl's inequality + Schatten norm monotonicity, zero RP assumptions!).
"""
import time
import numpy as np

def build_refref_slice_edges(m1, m2):
    """Build the 2D horizontal slice graph (one n3-layer) of the (ref, ref) diamond tube
    of cross-section L1 = 2*m1 by L2 = 2*m2.
    In the original diamond lattice, within a fixed n3 slice:
      A(i, j) connects to:
        B(i, j)     [internal to cell (i,j)]
        B(i-1, j)   [crosses boundary between i-1 and i]
        B(i, j-1)   [crosses boundary between j-1 and j]
      And vertical edges connect B(i, j, n3) -- A(i, j, n3+1).

    When we take A1 = (m1 layers along n1: i = 0..m1-1) and glue A1^T (mirrored copy i' = 0..m1-1):
      - Original left boundary of A1: edges entering A(0, j) from i=-1.
      - Original right boundary of A1: edges leaving B(m1-1, j) to i=m1.
      - In Tr(A1^T A1):
        * Right boundary of A1 (leaving B(m1-1, j)) glues to right boundary of A1^T (leaving B'(m1-1, j))!
        * Left boundary of A1 (entering A(0, j)) glues to left boundary of A1^T (entering A'(0, j))!
      - Notice that in the glued graph, the arrow on a glued edge e = (u, u') has:
        * If original arrow entered A(0,j) (from left), in A1^T it ALSO enters A'(0,j),
          WAIT: in A1^T A1 = sum_{x, y} A1[x, y] * A1[x, y] (where x = left boundary config, y = right boundary config):
          the boundary edge at x has the SAME bit in A1 and A1^T!
          In A1, bit=1 means arrow INTO A(0,j); in A1^T, bit=1 ALSO means arrow INTO A'(0,j)!
          To make it a valid directed edge between A(0,j) and A'(0,j) (one into A, one out of A'),
          we simply FLIP ALL ARROWS in the A1^T copy (which is an exact bijection on Eulerian orientations!!)!
          After flipping all arrows in A1^T, bit=1 means INTO A(0,j) and OUT OF A'(0,j) — a standard directed edge!
    Same for n2 (m2 layers glued to mirrored m2 layers)!
    """
    L1 = 2 * m1
    L2 = 2 * m2
    M = L1 * L2
    # Label cells by (s1, i1, s2, i2) where s1 in {0,1} (0=orig, 1=ref1), i1 in 0..m1-1,
    # s2 in {0,1} (0=orig, 1=ref2), i2 in 0..m2-1.
    # Each cell c has an A-vertex (2*c) and a B-vertex (2*c + 1).
    def cid(s1, i1, s2, i2):
        return (((s1 * m1 + i1) * 2 + s2) * m2 + i2)

    edges = [] # list of (u_vertex, v_vertex) for horizontal edges in one n3-layer
    # Note: vertices are 0..2M-1: even = A(c), odd = B(c).
    # 1. Internal edge A(c) -- B(c) for every cell c
    for c in range(M):
        edges.append((2 * c, 2 * c + 1))

    # 2. n1-direction edges:
    #    For each (s2, i2):
    #      Within s1=0: B(0, i1, ...) -- A(0, i1+1, ...) for i1 = 0..m1-2
    #      Within s1=1: B(1, i1, ...) -- A(1, i1+1, ...) for i1 = 0..m1-2
    #      Left seam:   A(0, 0, ...) -- A(1, 0, ...)
    #      Right seam:  B(0, m1-1, ...) -- B(1, m1-1, ...)
    for s2 in range(2):
        for i2 in range(m2):
            for s1 in range(2):
                for i1 in range(m1 - 1):
                    c_b = cid(s1, i1, s2, i2)
                    c_a = cid(s1, i1 + 1, s2, i2)
                    edges.append((2 * c_b + 1, 2 * c_a))
            # Left seam: A(0,0) -- A(1,0)
            edges.append((2 * cid(0, 0, s2, i2), 2 * cid(1, 0, s2, i2)))
            # Right seam: B(0,m1-1) -- B(1,m1-1)
            edges.append((2 * cid(0, m1 - 1, s2, i2) + 1, 2 * cid(1, m1 - 1, s2, i2) + 1))

    # 3. n2-direction edges:
    #    For each (s1, i1):
    #      Within s2=0: B(..., 0, i2) -- A(..., 0, i2+1) for i2 = 0..m2-2
    #      Within s2=1: B(..., 1, i2) -- A(..., 1, i2+1) for i2 = 0..m2-2
    #      Left seam:   A(..., 0, 0) -- A(..., 1, 0)
    #      Right seam:  B(..., 0, m2-1) -- B(..., 1, m2-1)
    for s1 in range(2):
        for i1 in range(m1):
            for s2 in range(2):
                for i2 in range(m2 - 1):
                    c_b = cid(s1, i1, s2, i2)
                    c_a = cid(s1, i1, s2, i2 + 1)
                    edges.append((2 * c_b + 1, 2 * c_a))
            edges.append((2 * cid(s1, i1, 0, 0), 2 * cid(s1, i1, 1, 0)))
            edges.append((2 * cid(s1, i1, 0, m2 - 1) + 1, 2 * cid(s1, i1, 1, m2 - 1) + 1))

    # Verify every vertex has horizontal degree 3!
    deg = [0] * (2 * M)
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg), f"Bad degrees: {set(deg)}"
    assert len(edges) == 3 * M
    return M, edges

def eval_refref(m1, m2):
    t0 = time.time()
    M, edges = build_refref_slice_edges(m1, m2)
    dim = 1 << M
    # Wait: for each horizontal edge (u, v), orient h in {0 (u->v), 1 (v->u)}.
    # in_deg_h(u) += h, in_deg_h(v) += (1 - h).
    # For each cell c:
    #   A(c) has 1 vertical edge from BELOW (bit u_c in {0,1} = into A(c)).
    #     Wait: in the reflected copies (s1^s2 == 1), we flipped ALL arrows (including vertical!),
    #     which just swaps u_c <-> 1-u_c and v_c <-> 1-v_c simultaneously on EVERY n3 slice —
    #     a pure basis relabeling of the vertical transfer matrix! So the vertical edges are STILL
    #     B(c, n3) -- A(c, n3+1) for every cell c!
    #   Ice rule at A(c) (vertex 2c): in_deg_h(2c) + u_c == 2 => u_c = 2 - in_deg_h(2c) in {0, 1}.
    #   Ice rule at B(c) (vertex 2c+1): in_deg_h(2c+1) + (1 - v_c) == 2 => v_c = in_deg_h(2c+1) - 1 in {0, 1}.
    T = np.zeros((dim, dim), dtype=np.float64)
    n_edges = 3 * M
    chunk = 1 << min(n_edges, 20)
    for start in range(0, 1 << n_edges, chunk):
        end = min(1 << n_edges, start + chunk)
        h = np.arange(start, end, dtype=np.int32)
        indeg = np.zeros((2 * M, end - start), dtype=np.int8)
        for ei, (u, v) in enumerate(edges):
            bit = ((h >> ei) & 1).astype(np.int8)
            indeg[u] += bit
            indeg[v] += (1 - bit)
        u_vals = 2 - indeg[0::2]
        v_vals = indeg[1::2] - 1
        valid = np.all((u_vals >= 0) & (u_vals <= 1), axis=0) & np.all((v_vals >= 0) & (v_vals <= 1), axis=0)
        u_v = u_vals[:, valid]
        v_v = v_vals[:, valid]
        if u_v.shape[1] == 0:
            continue
        weights = (1 << np.arange(M, dtype=np.int32))[:, None]
        u_idx = np.sum(u_v * weights, axis=0)
        v_idx = np.sum(v_v * weights, axis=0)
        np.add.at(T, (u_idx, v_idx), 1.0)
    # Power iteration
    x = np.ones(dim, dtype=np.float64)
    for _ in range(200):
        y = T @ x
        lam = np.max(y / np.maximum(x, 1e-30))
        x = y / np.linalg.norm(y)
    w_bound = lam ** (1.0 / (2 * M))
    print(f"RefRef ({2*m1}x{2*m2}, 2M={2*M} sites/slice): w <= {w_bound:.10f} ({time.time()-t0:.2f}s)", flush=True)

if __name__ == "__main__":
    eval_refref(1, 1)  # 2x2 (M=4)
    eval_refref(1, 2)  # 2x4 (M=8)
