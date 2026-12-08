"""Ultra-fast exact tensor-contraction power iteration for RefRef(2, 2) (4x4 = 32 sites/slice)
on the diamond lattice ice model!
"""
import time
import numpy as np
import sys
sys.path.insert(0, "/workspace/runs/wave5_supreme/physics_ready")
from w5d_diamond_4x4 import build_strip_table

def main():
    t0 = time.time()
    tbl, tbl_rev = build_strip_table()
    # Build exact integer 4D tensors:
    # M[u, eA, eB, v] of shape (16, 16, 16, 16)
    M = np.zeros((16, 16, 16, 16), dtype=np.float64)
    for u in range(16):
        for eA in range(16):
            for (eB, v), cnt in tbl[u][eA].items():
                M[u, eA, eB, v] = cnt

    # Strip 0: M0[x0, u0, eB0, v0] = M[u0, x0, eB0, v0]
    M0 = np.transpose(M, (1, 0, 2, 3)).copy()  # (16, 16, 16, 16)
    # Strip 1: M1[eB0, v1, u1, eB1] = M[u1, eB0, eB1, v1]
    M1_mat = np.transpose(M, (1, 3, 0, 2)).reshape(256, 256).copy()
    # Strip 3 (reversed, with eB3 = 15 ^ eB1):
    # M3[eB1, v3, u3, eA3] = M[u3, eA3, 15^eB1, v3]
    M3 = np.zeros((16, 16, 16, 16), dtype=np.float64)
    for u3 in range(16):
        for eA3 in range(16):
            for eB1 in range(16):
                M3[eB1, :, u3, eA3] = M[u3, eA3, 15 ^ eB1, :]
    M3_mat = M3.reshape(256, 256).copy()
    # Strip 2 (reversed, with eA2 = 15 ^ x0):
    # M2[x0, eA3, v2, u2] = M[u2, 15^x0, eA3, v2]
    M2 = np.zeros((16, 16, 16, 16), dtype=np.float64)
    for x0 in range(16):
        M2[x0] = np.transpose(M[:, 15 ^ x0, :, :], (1, 2, 0)) # (eA3, v2, u2)
    M2_mats = [M2[x0].reshape(256, 16).copy() for x0 in range(16)]

    def apply_T(V):
        # V has shape (16, 16, 16, 16) indexed by (v0, v1, v2, v3)
        out = np.zeros((16, 16, 16, 16), dtype=np.float64)
        V_flat0 = V.reshape(16, 4096) # (v0, v1*v2*v3)
        for x0 in range(16):
            # 1. Strip 0: M0[x0] has shape (u0, eB0, v0) -> (256, 16) @ (16, 4096) -> (u0, eB0, v1, v2, v3)
            W1 = (M0[x0].reshape(256, 16) @ V_flat0).reshape(16, 16, 16, 16, 16)
            # 2. Strip 1: contract (eB0, v1) with M1_mat -> (u0, v2, v3, u1, eB1)
            W1_t = np.transpose(W1, (0, 3, 4, 1, 2)).reshape(4096, 256)
            W2 = (W1_t @ M1_mat).reshape(16, 16, 16, 16, 16) # (u0, v2, v3, u1, eB1)
            # 3. Strip 3: contract (eB1, v3) with M3_mat -> (u0, u1, v2, u3, eA3)
            W2_t = np.transpose(W2, (0, 3, 1, 4, 2)).reshape(4096, 256)
            W3 = (W2_t @ M3_mat).reshape(16, 16, 16, 16, 16) # (u0, u1, v2, u3, eA3)
            # 4. Strip 2: contract (eA3, v2) with M2_mats[x0] -> (u0, u1, u3, u2)
            W3_t = np.transpose(W3, (0, 1, 3, 4, 2)).reshape(4096, 256)
            W4 = (W3_t @ M2_mats[x0]).reshape(16, 16, 16, 16) # (u0, u1, u3, u2)
            out += np.transpose(W4, (0, 1, 3, 2)) # (u0, u1, u2, u3)
        return out

    # Power iteration
    V = np.ones((16, 16, 16, 16), dtype=np.float64)
    for it in range(30):
        ti = time.time()
        NV = apply_T(V)
        ratios = NV / V
        lo_r, hi_r = float(np.min(ratios)), float(np.max(ratios))
        V = NV / float(np.max(NV))
        print(f"it={it+1:2d}: lo^(1/32)={lo_r**(1/32):.10f}, hi^(1/32)={hi_r**(1/32):.10f} ({time.time()-ti:.3f}s)", flush=True)
        if hi_r / lo_r - 1.0 < 1e-11:
            break
    print(f"Total time: {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
