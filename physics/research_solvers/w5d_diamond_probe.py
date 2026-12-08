"""Probe Finner's generalized Holder inequality & periodic transfer matrices
for the diamond lattice ice model (Eulerian orientations).
"""
import numpy as np

# Diamond lattice in FCC primitive coordinates (n1, n2, n3) with sublattice s in {0 (A), 1 (B)}:
# A(n1,n2,n3) connects to:
#   B(n1,n2,n3), B(n1-1,n2,n3), B(n1,n2-1,n3), B(n1,n2,n3-1)

def test_periodic_111_tube(L1, L2):
    """Exact transfer matrix along n3 for a periodic L1 x L2 diamond tube.
    Each slice has L1*L2 A-sites and L1*L2 B-sites (2*L1*L2 vertices total).
    State between slice k and k+1 is the orientation of the L1*L2 vertical bonds B(n1,n2,k) -- A(n1,n2,k+1).
    """
    M = L1 * L2
    dim = 1 << M
    # Map (i, j) -> bit index
    def idx(i, j):
        return (i % L1) * L2 + (j % L2)

    # Honeycomb edges in a single slice:
    # A(i,j) connects to B(i,j), B(i-1,j), B(i,j-1) -> 3*M horizontal edges!
    # Wait: for M <= 6 (e.g. 2x2=4, 2x3=6), we can enumerate all 2^(3*M) horizontal configs?
    # Better: use DP / row-by-row or for small M just build T directly!
    edges = []
    for i in range(L1):
        for j in range(L2):
            a = idx(i, j)
            for (bi, bj) in [(i, j), (i - 1, j), (i, j - 1)]:
                edges.append((a, idx(bi, bj)))
    # Each horizontal edge e = (a, b) has orientation h in {0 (a->b), 1 (b->a)}:
    # Wait: let u_a in {0,1} be vertical arrow INTO A_a (1 = into A_a from below, 0 = out of A_a to below).
    # Let v_b in {0,1} be vertical arrow OUT OF B_b to above (1 = into A_b above, i.e. OUT of B_b).
    # Wait: ice rule at A_a: in_deg(A_a) = u_a + sum_{e=(a,b)} h_e == 2.
    # Ice rule at B_b: in_deg(B_b) = (1 - v_b) + sum_{e=(a,b)} (1 - h_e) == 2
    #   <=> v_b + sum_{e=(a,b)} h_e == 2!
    # Notice: for each horizontal edge config h, u_a = 2 - sum_{e incident to a} h_e (must be in {0,1})!
    # And v_b = 2 - sum_{e incident to b} h_e (must be in {0,1})!
    # That means h UNIQUELY DETERMINES BOTH u AND v!!
    # Wait: for 3*M <= 24 (M <= 8), we can enumerate ALL 2^(3*M) horizontal configs in numpy!
    if 3 * M > 24:
        return None
    T = np.zeros((dim, dim), dtype=np.float64)
    # Vectorized over all 2^(3*M) configs in chunks
    n_edges = 3 * M
    chunk = 1 << min(n_edges, 20)
    for start in range(0, 1 << n_edges, chunk):
        end = min(1 << n_edges, start + chunk)
        h = np.arange(start, end, dtype=np.int32)
        degA = np.zeros((M, end - start), dtype=np.int8)
        degB = np.zeros((M, end - start), dtype=np.int8)
        for ei, (a, b) in enumerate(edges):
            bit = ((h >> ei) & 1).astype(np.int8)
            degA[a] += bit
            degB[b] += bit
        u_vals = 2 - degA
        v_vals = 2 - degB
        valid = np.all((u_vals >= 0) & (u_vals <= 1), axis=0) & np.all((v_vals >= 0) & (v_vals <= 1), axis=0)
        u_v = u_vals[:, valid]
        v_v = v_vals[:, valid]
        if u_v.shape[1] == 0:
            continue
        weights = (1 << np.arange(M, dtype=np.int32))[:, None]
        u_idx = np.sum(u_v * weights, axis=0)
        v_idx = np.sum(v_v * weights, axis=0)
        np.add.at(T, (u_idx, v_idx), 1.0)
    # Power iteration for spectral radius of T (non-negative matrix!)
    x = np.ones(dim, dtype=np.float64)
    for _ in range(200):
        y = T @ x
        lam = np.max(y / np.maximum(x, 1e-30))
        x = y / np.linalg.norm(y)
    # Also singular value (norm of T)
    smax = np.linalg.norm(T, 2)
    w_rho = lam ** (1.0 / (2 * M))
    w_sv = smax ** (1.0 / (2 * M))
    print(f"Periodic (1,1,1) {L1}x{L2} (2M={2*M} sites/slice): rho^(1/2M)={w_rho:.8f}, smax^(1/2M)={w_sv:.8f}")
    return T

def test_free_cluster_finner():
    """Test Finner's inequality on finite clusters / 1D tubes with FREE boundary edges:
    w <= Z_free(V0)^(2 / |E(V0)|).
    """
    # 1. Single 6-cycle (chair hexagon in diamond lattice)
    # 6 vertices, 6 internal edges, 12 dangling edges -> |E| = 18.
    # For each internal config h in {0,1}^6, each vertex v has 2 internal edges -> in_int in {0,1,2}.
    # Ways to orient its 2 dangling edges so total in-deg = 2:
    #   if in_int == 0: need 2 in -> C(2,2) = 1
    #   if in_int == 1: need 1 in -> C(2,1) = 2
    #   if in_int == 2: need 0 in -> C(2,0) = 1
    Z_c6 = 0
    for h in range(1 << 6):
        ways = 1
        for v in range(6):
            e_in = (h >> v) & 1
            e_out = (h >> ((v + 1) % 6)) & 1
            in_int = e_in + (1 - e_out)
            ways *= (2 if in_int == 1 else 1)
        Z_c6 += ways
    print(f"Finner C6 (6v, 18e): Z_free={Z_c6}, w <= Z^(2/18) = {Z_c6**(2/18):.8f}")

    # 2. Adamantane cage (10 vertices: 4 deg-3, 6 deg-2, 12 internal edges, 16 dangling edges -> |E|=28)
    # Wait: in diamond lattice, an adamantane unit has 4 A-sites and 6 B-sites (or vice versa):
    # A-sites: (0,0,0), (1,0,0), (0,1,0), (0,0,1)? Wait: let's build by BFS of radius 2 from an edge or vertex!
    pass

if __name__ == "__main__":
    test_free_cluster_finner()
    for L1, L2 in [(2, 2), (2, 3), (2, 4), (3, 3)]:
        if 3 * L1 * L2 <= 24:
            test_periodic_111_tube(L1, L2)
