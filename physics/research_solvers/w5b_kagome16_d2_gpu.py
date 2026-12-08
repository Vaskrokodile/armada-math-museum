"""FP32-accelerated + FP64-polished GPU dual optimizer on 16-site D_2-symmetric Kagome cluster
(David Star + 2 opposite triangles = 8 complete triangles, 24 NN bonds).

Abelian symmetry group X (spin-flip) x R_1 (u<->v) x C_2 (u,v -> -u,-v) of order 8
splits S_z = 0 (dim=12870) into EIGHT blocks of dim ~1610 each!
Target: e_0 > -0.454976!
"""
from __future__ import annotations

import json
import time
from itertools import combinations
from pathlib import Path
from typing import List, Tuple

import numpy as np
from scipy.optimize import minimize
import torch

OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")

KAG16 = sorted([
    (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
    (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    (1, 2), (2, 1), (-1, -2), (-2, -1),
])


def d6_action(u: int, v: int, g: int) -> Tuple[int, int]:
    rot = g % 6
    refl = g // 6
    x, y = u, v
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x + y
    return (x, y)


def canonical_kagome(pts_groups):
    best = None
    for g in range(12):
        t_groups = []
        all_pts = []
        for grp in pts_groups:
            tg = [d6_action(u, v, g) for (u, v) in grp]
            t_groups.append(tg)
            all_pts.extend(tg)
        u_min, v_min = min(all_pts)
        su = 2 * (u_min // 2)
        sv = 2 * (v_min // 2)
        norm = tuple(sorted(
            tuple(sorted((u - su, v - sv) for (u, v) in tg))
            for tg in t_groups
        ))
        if best is None or norm < best:
            best = norm
    return best


def tri_dist_sq(p1, p2):
    du = p2[0] - p1[0]
    dv = p2[1] - p1[1]
    return du * du + du * dv + dv * dv


def build_spinflip_blocks(n: int) -> np.ndarray:
    half = n // 2
    reps = []
    for comb in combinations(range(n - 1), half):
        s = 0
        for bit in comb:
            s |= (1 << bit)
        reps.append(s)
    arr = np.array(reps, dtype=np.int32)
    arr.sort()
    return arr


def build_d2_basis(n: int, reps_arr: np.ndarray, perm_r1: List[int], perm_c2: List[int]):
    """Build exact sparse/dense orthonormal basis matrices for the 8 irreps of X x R_1 x C_2."""
    dim = len(reps_arr)
    mask = (1 << n) - 1
    msb = 1 << (n - 1)

    def apply_perm(s: int, perm: List[int]) -> int:
        out = 0
        for i in range(n):
            if (s >> i) & 1:
                out |= (1 << perm[i])
        return out

    def map_rep(perm):
        idx_arr = np.empty(dim, dtype=np.int32)
        sgn_m = np.empty(dim, dtype=np.float64)
        for idx, s in enumerate(reps_arr):
            sp = apply_perm(int(s), perm)
            if sp & msb:
                canon = sp ^ mask
                sgn_m[idx] = -1.0
            else:
                canon = sp
                sgn_m[idx] = 1.0
            idx_arr[idx] = int(np.searchsorted(reps_arr, canon))
        return idx_arr, sgn_m

    r1_idx, r1_sgn_m = map_rep(perm_r1)
    c2_idx, c2_sgn_m = map_rep(perm_c2)
    # R2 = C2 o R1
    r2_idx = c2_idx[r1_idx]
    r2_sgn_m = r1_sgn_m * c2_sgn_m[r1_idx]

    # Build 4 blocks for X=+1 (all signs +1) and 4 blocks for X=-1 (signs r1_sgn_m, c2_sgn_m, r2_sgn_m)
    def make_4blocks(s_r1, s_c2, s_r2):
        # Group indices into D_2 orbits
        seen = np.zeros(dim, dtype=bool)
        cols = [[] for _ in range(4)]  # (++), (+-), (-+), (--)
        chars = [(1.0, 1.0, 1.0), (1.0, -1.0, -1.0), (-1.0, 1.0, -1.0), (-1.0, -1.0, 1.0)]
        for i in range(dim):
            if seen[i]:
                continue
            orb_elems = [
                (i, 1.0),
                (int(r1_idx[i]), float(s_r1[i])),
                (int(c2_idx[i]), float(s_c2[i])),
                (int(r2_idx[i]), float(s_r2[i])),
            ]
            for j, _ in orb_elems:
                seen[j] = True
            for ci, (cr1, cc2, cr2) in enumerate(chars):
                vec = {}
                for (j, sgn), ch in zip(orb_elems, (1.0, cr1, cc2, cr2)):
                    vec[j] = vec.get(j, 0.0) + sgn * ch
                norm2 = sum(v * v for v in vec.values())
                if norm2 > 1e-9:
                    inv_n = 1.0 / np.sqrt(norm2)
                    cols[ci].append([(j, v * inv_n) for j, v in vec.items() if abs(v) > 1e-12])
        Us = []
        for ci in range(4):
            U = np.zeros((dim, len(cols[ci])), dtype=np.float32)
            for c_idx, entries in enumerate(cols[ci]):
                for j, val in entries:
                    U[j, c_idx] = val
            Us.append(U)
        return Us

    ones = np.ones(dim, dtype=np.float64)
    U_p_list = make_4blocks(ones, ones, ones)
    U_m_list = make_4blocks(r1_sgn_m, c2_sgn_m, r2_sgn_m)
    return U_p_list, U_m_list


def pair_apply_block_gpu(n: int, reps_arr: np.ndarray, i: int, j: int, U_t, is_minus: bool, device):
    mask = (1 << n) - 1
    msb = 1 << (n - 1)
    bi = (reps_arr >> i) & 1
    bj = (reps_arr >> j) & 1
    same = (bi == bj)
    dval = torch.tensor(np.where(same, 0.25, -0.25), dtype=torch.float32, device=device)[:, None]
    diff_idx = np.nonzero(~same)[0]
    flipped = reps_arr[diff_idx] ^ ((1 << i) | (1 << j))
    is_hi = (flipped & msb) != 0
    canon = np.where(is_hi, flipped ^ mask, flipped)
    target_idx = torch.tensor(np.searchsorted(reps_arr, canon), dtype=torch.long, device=device)
    diff_t = torch.tensor(diff_idx, dtype=torch.long, device=device)
    out = dval * U_t
    if is_minus:
        sgn = torch.tensor(np.where(is_hi, -0.5, 0.5), dtype=torch.float32, device=device)[:, None]
        out.index_add_(0, diff_t, sgn * U_t[target_idx])
    else:
        out.index_add_(0, diff_t, 0.5 * U_t[target_idx])
    return out


def main():
    t0 = time.perf_counter()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    coords = KAG16
    n = len(coords)
    pos_to_idx = {c: i for i, c in enumerate(coords)}
    perm_r1 = [pos_to_idx[(v, u)] for (u, v) in coords]
    perm_c2 = [pos_to_idx[(-u, -v)] for (u, v) in coords]
    perm_r2 = [perm_c2[perm_r1[i]] for i in range(n)]
    perms = [list(range(n)), perm_r1, perm_c2, perm_r2]

    reps_arr = build_spinflip_blocks(n)
    U_p_list, U_m_list = build_d2_basis(n, reps_arr, perm_r1, perm_c2)
    b_dims = [u.shape[1] for u in U_p_list] + [u.shape[1] for u in U_m_list]
    print(f"KAG16_d2 8 block dims: {b_dims} (sum={sum(b_dims)}, device={device})", flush=True)

    # Precompute ALL local-D_2-symmetrized 2-body matrices directly in the 8 blocks!
    U_gpu = [torch.tensor(u, dtype=torch.float32, device=device) for u in U_p_list] + [
        torch.tensor(u, dtype=torch.float32, device=device) for u in U_m_list
    ]
    is_m = [False] * 4 + [True] * 4

    # Also build NN bond matrices in full X=+1 and X=-1? No, just in the 8 blocks for 2-body,
    # and for NN-3b/4b we can compute (S_p1)(S_p2) via U_all!
    # Wait: first check how high 2-body + NN 3b/4b gets!
    # For NN bonds (24 bonds), compute S_p @ U_k (6435 x 1610) — wait: to multiply two NN bonds S_a S_b
    # in block k, note that S_a does NOT preserve block k individually, only the D_2-orbit sum does!
    # So to compute U_k^T (S_a S_b) U_k, simply compute (S_a U_k)^T (S_b U_k)!!
    # WHOA!! Since S_a is symmetric, U_k^T (S_a S_b) U_k = (S_a U_k)^T (S_b U_k)!!
    # ZERO full 6435x6435 matrices needed!! Only 24 tensors of size 6435 x 1610!!

    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if tri_dist_sq(coords[i], coords[j]) == 1]
    assert len(nn_bonds) == 24

    # 1) Local D_2 orbits of 2-body pairs
    loc2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            orb_p = [tuple(sorted((pm[i], pm[j]))) for pm in perms]
            loc = min(orb_p)
            glob = canonical_kagome(((coords[i], coords[j]),))
            loc2.setdefault((glob, loc), []).append((i, j))

    # 2) Local D_2 orbits of NN 3b and 4b pairs
    loc34 = {}
    for idx1 in range(len(nn_bonds)):
        p1 = nn_bonds[idx1]
        for idx2 in range(idx1 + 1, len(nn_bonds)):
            p2 = nn_bonds[idx2]
            sz = len({p1[0], p1[1], p2[0], p2[1]})
            if sz in (3, 4):
                pts = ((coords[p1[0]], coords[p1[1]]), (coords[p2[0]], coords[p2[1]]))
                glob = canonical_kagome(pts)
                orb_pp = [
                    tuple(sorted((tuple(sorted((pm[p1[0]], pm[p1[1]]))), tuple(sorted((pm[p2[0]], pm[p2[1]]))))))
                    for pm in perms
                ]
                loc = min(orb_pp)
                loc34.setdefault((sz, glob, loc), []).append((p1, p2))

    # Group by global orbit to know which ops are actually needed in diffs
    by_glob2 = {}
    for (glob, loc), items in loc2.items():
        by_glob2.setdefault(glob, []).append(items)
    by_glob34 = {}
    for (sz, glob, loc), items in loc34.items():
        by_glob34.setdefault((sz, glob), []).append(items)

    op_specs = []
    for glob, lst in by_glob2.items():
        if len(lst) > 1:
            for items in lst[1:]:
                op_specs.append(("2b", [list(p) for p in items], [list(p) for p in lst[0]]))
    for (sz, glob), lst in by_glob34.items():
        if len(lst) > 1:
            tag = "3b" if sz == 3 else "4b"
            for items in lst[1:]:
                op_specs.append((tag, [[list(a), list(b)] for a, b in items], [[list(a), list(b)] for a, b in lst[0]]))

    n_ops = len(op_specs)
    print(f"KAG16_d2 total D_2-symmetrized dual ops (2b + NN 3b/4b): {n_ops} [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Build H0 and D_k on CPU (8 blocks x n_ops x 1610^2 would be ~12 GB -> keep on CPU float32, transfer 1 block at a time or fit in 15 GB GPU!)
    # Wait: 8 * n_ops * 1610^2 * 4 bytes: for n_ops=100, that's 8.3 GB! Fits in 15 GB GPU OR stream per block!
    # Streaming 1 block at a time uses only ~1.1 GB VRAM!
    H0_cpu = []
    D_cpu = [[] for _ in range(8)]

    for bi in range(8):
        Uk = U_gpu[bi]
        dk = Uk.shape[1]
        # Precompute S_p @ Uk for all 24 NN bonds on GPU!
        nn_SU = {}
        for p in nn_bonds:
            nn_SU[p] = pair_apply_block_gpu(n, reps_arr, p[0], p[1], Uk, is_m[bi], device)

        # H0_k = (2/24) * sum_{nn} Uk^T (S_p Uk)
        hk = torch.zeros((dk, dk), dtype=torch.float32, device=device)
        for p in nn_bonds:
            hk += Uk.T @ nn_SU[p]
        hk *= (2.0 / 24.0)
        hk = 0.5 * (hk + hk.T)
        H0_cpu.append(hk.cpu())

        # Cache 2-body Uk^T S_p Uk
        p2_cache = {}
        def get_2b(items):
            key = tuple(items)
            if key not in p2_cache:
                acc = torch.zeros((dk, dk), dtype=torch.float32, device=device)
                for i, j in items:
                    if (i, j) in nn_SU:
                        acc += Uk.T @ nn_SU[(i, j)]
                    else:
                        acc += Uk.T @ pair_apply_block_gpu(n, reps_arr, i, j, Uk, is_m[bi], device)
                acc /= len(items)
                p2_cache[key] = 0.5 * (acc + acc.T)
            return p2_cache[key]

        def get_34b(tag, items):
            acc = torch.zeros((dk, dk), dtype=torch.float32, device=device)
            for p1, p2 in items:
                acc += nn_SU[tuple(p1)].T @ nn_SU[tuple(p2)]
            acc /= len(items)
            return 0.5 * (acc + acc.T)

        ops_k = []
        for tag, cur_it, ref_it in op_specs:
            if tag == "2b":
                dm = get_2b([tuple(p) for p in cur_it]) - get_2b([tuple(p) for p in ref_it])
            else:
                dm = get_34b(tag, cur_it) - get_34b(tag, ref_it)
            ops_k.append(dm.cpu())
        D_cpu[bi] = torch.stack(ops_k, dim=0)
        del nn_SU, p2_cache
        torch.cuda.empty_cache()
        print(f"  Built block {bi}/8 (dim={dk}) in {time.perf_counter()-t0:.1f}s", flush=True)

    # Optimize via L-BFGS-B with GPU eigh (streaming 1 block at a time -> < 1.5 GB VRAM!)
    best_lam = -1e9
    best_y = np.zeros(n_ops, dtype=np.float64)
    y_cur = np.zeros(n_ops, dtype=np.float64)

    for beta, maxit in [(40.0, 35), (200.0, 45), (800.0, 50)]:
        def obj_and_grad(y_np):
            nonlocal best_lam, best_y
            y_t = torch.tensor(y_np, dtype=torch.float32)
            # First pass: eigenvalues and eigenvectors per block
            all_ev = []
            blk_data = []
            for bi in range(8):
                M_cpu = H0_cpu[bi] + torch.tensordot(y_t, D_cpu[bi], dims=([0], [0]))
                M_gpu = M_cpu.to(device)
                M_gpu = 0.5 * (M_gpu + M_gpu.T)
                ev, vec = torch.linalg.eigh(M_gpu)
                ev_low = ev[:16].cpu().numpy().astype(np.float64)
                vec_low = vec[:, :16].cpu().numpy().astype(np.float64)
                all_ev.append(ev_low)
                blk_data.append((ev_low, vec_low))
            cat_e = np.concatenate(all_ev)
            e0 = float(np.min(cat_e))
            if e0 > best_lam:
                best_lam = e0
                best_y = y_np.copy()
            z = -beta * (cat_e - e0)
            ez = np.exp(z)
            Z = float(np.sum(ez))
            val = -(e0 - np.log(Z) / beta)
            w = ez / Z

            grad = np.zeros(n_ops, dtype=np.float64)
            offset = 0
            for bi in range(8):
                ev_low, vec_low = blk_data[bi]
                wb = w[offset : offset + len(ev_low)]
                offset += len(ev_low)
                kp = wb > 1e-12
                if np.any(kp):
                    vk = vec_low[:, kp] * np.sqrt(wb[kp])[None, :]
                    rho_t = torch.tensor(vk @ vk.T, dtype=torch.float32)
                    # grad += sum_{i,j} D_cpu[bi][m, i, j] * rho[i, j]
                    gb = torch.tensordot(D_cpu[bi], rho_t, dims=([1, 2], [0, 1])).numpy().astype(np.float64)
                    grad -= gb
            return val, grad

        res = minimize(obj_and_grad, y_cur, method="L-BFGS-B", jac=True, options={"maxiter": maxit, "ftol": 1e-11})
        y_cur = res.x
        print(f"  beta={beta:5.1f} nit={res.nit:2d}: best e0 >= {best_lam:.6f} (target -0.454976) [{time.perf_counter()-t0:.1f}s]", flush=True)

    # Exact float64 verification on GPU!
    y_t = torch.tensor(best_y, dtype=torch.float32)
    lam_f64 = 1e9
    for bi in range(8):
        M_cpu = H0_cpu[bi].double() + torch.tensordot(torch.tensor(best_y, dtype=torch.float64), D_cpu[bi].double(), dims=([0], [0]))
        M_gpu = M_cpu.to(device)
        M_gpu = 0.5 * (M_gpu + M_gpu.T)
        ev = float(torch.linalg.eigvalsh(M_gpu)[0].item())
        lam_f64 = min(lam_f64, ev)
    print(f"FINAL KAG16_d2 DUAL LOWER BOUND (fp64): e0 >= {lam_f64:.6f} (target -0.454976) in {time.perf_counter()-t0:.1f}s", flush=True)

    out = {
        "lattice": "kagome",
        "cluster_name": "kag_16_d2_8tris",
        "coords": [list(c) for c in coords],
        "nn_bonds": [list(p) for p in nn_bonds],
        "op_specs": op_specs,
        "y_float": [float(v) for v in best_y],
        "lam_float": float(lam_f64),
    }
    (OUT_DIR / "kagome16_d2_best.json").write_text(json.dumps(out))


if __name__ == "__main__":
    main()
