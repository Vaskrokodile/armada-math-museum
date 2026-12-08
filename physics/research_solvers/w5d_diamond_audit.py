import time
import numpy as np
import sys
sys.path.insert(0, "/workspace/runs/wave5_supreme/physics_ready")
from w5d_diamond_4x4 import build_strip_table
from w5d_diamond_refref import build_refref_slice_edges

# 1. Audit: Build 2x4 RefRef(1, 2) using 2 strips (strip0 and strip2, seam B0-B2 and A2-A0)
#    and compare ENTRY-BY-ENTRY (all 256x256 entries!) against direct 2^24 edge enumeration!
tbl, _ = build_strip_table()
M = np.zeros((16, 16, 16, 16), dtype=np.int64)
for u in range(16):
    for eA in range(16):
        for (eB, v), cnt in tbl[u][eA].items():
            M[u, eA, eB, v] = cnt

# For RefRef(1, 2): 2 strips: strip0 (s1=0, i1=0) and strip1 (s1=1, i1=0).
# Seams: A0 -- A1 (so eA1 = 15 ^ eA0) and B0 -- B1 (so eB1 = 15 ^ eB0)!
T_strip = np.zeros((256, 256), dtype=np.int64)
for u0 in range(16):
    for u1 in range(16):
        u = u0 | (u1 << 4)
        for eA0 in range(16):
            for eB0 in range(16):
                m0 = M[u0, eA0, eB0, :] # (16,)
                if not np.any(m0):
                    continue
                m1 = M[u1, 15 ^ eA0, 15 ^ eB0, :] # (16,)
                if not np.any(m1):
                    continue
                T_strip[u] += np.outer(m1, m0).reshape(256) # v0 | (v1<<4)

# Direct edge enumeration for RefRef(1, 2)
M_cells, edges = build_refref_slice_edges(1, 2)
assert M_cells == 8 and len(edges) == 24
# Note cell ordering in build_refref_slice_edges(1, 2):
#   cid(s1, 0, s2, i2) = (s1 * 2 + s2) * 2 + i2 -> s1=0: cells 0,1,2,3 (s2=0,i2=0,1; s2=1,i2=0,1)
#   Exact same ordering as strip0 (bits 0..3) and strip1 (bits 4..7)!
T_direct = np.zeros((256, 256), dtype=np.int64)
chunk = 1 << 20
for start in range(0, 1 << 24, chunk):
    end = min(1 << 24, start + chunk)
    h = np.arange(start, end, dtype=np.int32)
    indeg = np.zeros((16, end - start), dtype=np.int8)
    for ei, (x, y) in enumerate(edges):
        bit = ((h >> ei) & 1).astype(np.int8)
        indeg[x] += bit
        indeg[y] += (1 - bit)
    u_vals = 2 - indeg[0::2]
    v_vals = indeg[1::2] - 1
    valid = np.all((u_vals >= 0) & (u_vals <= 1), axis=0) & np.all((v_vals >= 0) & (v_vals <= 1), axis=0)
    u_v = u_vals[:, valid]
    v_v = v_vals[:, valid]
    w = (1 << np.arange(8, dtype=np.int32))[:, None]
    np.add.at(T_direct, (np.sum(u_v * w, axis=0), np.sum(v_v * w, axis=0)), 1)

diff = int(np.max(np.abs(T_strip - T_direct)))
print(f"2x4 RefRef(1,2) ENTRY-BY-ENTRY AUDIT (65,536 entries): max_diff = {diff}", flush=True)
assert diff == 0, "MISMATCH!"

# 2. Also verify 4x4 RefRef(2,2) exact int64 contraction speed under OMP_NUM_THREADS=1
#    and verify row sum for u=0 (all 16 vertical arrows down) matches!
M0 = np.transpose(M, (1, 0, 2, 3)).copy()
M1_mat = np.transpose(M, (1, 3, 0, 2)).reshape(256, 256).copy()
M3 = np.zeros((16, 16, 16, 16), dtype=np.int64)
for u3 in range(16):
    for eA3 in range(16):
        for eB1 in range(16):
            M3[eB1, :, u3, eA3] = M[u3, eA3, 15 ^ eB1, :]
M3_mat = M3.reshape(256, 256).copy()
M2_mats = [np.transpose(M[:, 15 ^ x0, :, :], (1, 2, 0)).reshape(256, 16).copy() for x0 in range(16)]

def apply_T_int64(V):
    out = np.zeros((16, 16, 16, 16), dtype=np.int64)
    V_flat0 = V.reshape(16, 4096)
    for x0 in range(16):
        W1 = (M0[x0].reshape(256, 16) @ V_flat0).reshape(16, 16, 16, 16, 16)
        W2 = (np.transpose(W1, (0, 3, 4, 1, 2)).reshape(4096, 256) @ M1_mat).reshape(16, 16, 16, 16, 16)
        W3 = (np.transpose(W2, (0, 3, 1, 4, 2)).reshape(4096, 256) @ M3_mat).reshape(16, 16, 16, 16, 16)
        W4 = (np.transpose(W3, (0, 1, 3, 4, 2)).reshape(4096, 256) @ M2_mats[x0]).reshape(16, 16, 16, 16)
        out += np.transpose(W4, (0, 1, 3, 2))
    return out

t0 = time.time()
V_ones = np.ones((16, 16, 16, 16), dtype=np.int64)
res = apply_T_int64(V_ones)
dt = time.time() - t0
print(f"4x4 int64 single pass (OMP_NUM_THREADS=1): {dt:.3f}s, res[0,0,0,0]={res[0,0,0,0]}, max={res.max()}", flush=True)
