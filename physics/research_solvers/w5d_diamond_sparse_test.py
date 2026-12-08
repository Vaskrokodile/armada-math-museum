import time
import numpy as np
import sys
sys.path.insert(0, "/workspace/runs/wave5_supreme/physics_ready")
from w5d_diamond_4x4 import build_strip_table

tbl, _ = build_strip_table()
M = np.zeros((16, 16, 16, 16), dtype=np.int64)
for u in range(16):
    for eA in range(16):
        for (eB, v), cnt in tbl[u][eA].items():
            M[u, eA, eB, v] = cnt

M0 = np.transpose(M, (1, 0, 2, 3)).copy()
M1_mat = np.transpose(M, (1, 3, 0, 2)).reshape(256, 256).copy()
M3 = np.zeros((16, 16, 16, 16), dtype=np.int64)
for u3 in range(16):
    for eA3 in range(16):
        for eB1 in range(16):
            M3[eB1, :, u3, eA3] = M[u3, eA3, 15 ^ eB1, :]
M3_mat = M3.reshape(256, 256).copy()
M2_mats = [np.transpose(M[:, 15 ^ x0, :, :], (1, 2, 0)).reshape(256, 16).copy() for x0 in range(16)]

print(f"nnz: M={np.count_nonzero(M)}/65536, M1={np.count_nonzero(M1_mat)}/65536, M3={np.count_nonzero(M3_mat)}/65536")

def sparse_rmatmul_int64(A, B_nz, out_cols):
    # A: (4096, 256) int64, B_nz: list of (row, col, val)
    out = np.zeros((A.shape[0], out_cols), dtype=np.int64)
    for r, c, val in B_nz:
        if val == 1:
            out[:, c] += A[:, r]
        else:
            out[:, c] += A[:, r] * val
    return out

def to_nz(mat):
    rs, cs = np.nonzero(mat)
    return [(int(r), int(c), int(mat[r, c])) for r, c in zip(rs, cs)]

M0_nz = [to_nz(M0[x0].reshape(256, 16)) for x0 in range(16)]
M1_nz = to_nz(M1_mat)
M3_nz = to_nz(M3_mat)
M2_nz = [to_nz(M2_mats[x0]) for x0 in range(16)]

def apply_T_sparse_int64(V):
    out = np.zeros((16, 16, 16, 16), dtype=np.int64)
    V_flat0 = V.reshape(16, 4096)
    for x0 in range(16):
        # W1: (256, 4096)
        W1 = np.zeros((256, 4096), dtype=np.int64)
        for r, c, val in M0_nz[x0]:
            if val == 1:
                W1[r] += V_flat0[c]
            else:
                W1[r] += V_flat0[c] * val
        W1 = W1.reshape(16, 16, 16, 16, 16)
        W2 = sparse_rmatmul_int64(np.transpose(W1, (0, 3, 4, 1, 2)).reshape(4096, 256), M1_nz, 256).reshape(16, 16, 16, 16, 16)
        W3 = sparse_rmatmul_int64(np.transpose(W2, (0, 3, 1, 4, 2)).reshape(4096, 256), M3_nz, 256).reshape(16, 16, 16, 16, 16)
        W4 = sparse_rmatmul_int64(np.transpose(W3, (0, 1, 3, 4, 2)).reshape(4096, 256), M2_nz[x0], 16).reshape(16, 16, 16, 16)
        out += np.transpose(W4, (0, 1, 3, 2))
    return out

t0 = time.time()
V_ones = np.ones((16, 16, 16, 16), dtype=np.int64)
res = apply_T_sparse_int64(V_ones)
dt = time.time() - t0
print(f"4x4 SPARSE int64 single pass (OMP_NUM_THREADS=1): {dt:.3f}s, res[0,0,0,0]={res[0,0,0,0]}, max={res.max()}", flush=True)
