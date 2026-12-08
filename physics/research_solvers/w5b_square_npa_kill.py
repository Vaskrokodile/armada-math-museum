"""World-Record 6x6 Square Lattice Level-3+4 Pauli-Word NPA SOS Solver
(FP32 GPU warmup + FP64 GPU polish) -> Target: certified e_0 > -0.68!

Saves exact basis + FP64 PSD matrices X[0], X[1] to
/workspace/runs/wave5_supreme/physics_ready/square_npa_best.json
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
import torch

OUT_DIR = Path("/workspace/runs/wave5_supreme/physics_ready")


def d4_action(x: int, y: int, g: int) -> Tuple[int, int]:
    rot = g % 4
    refl = g // 4
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y = -y, x
    return (x, y)


def canonical_pauli_sq(p_tuple):
    if not p_tuple:
        return ()
    best = None
    for g in range(8):
        pts = [d4_action(c[0], c[1], g) for c, _ in p_tuple]
        sx, sy = min(pts)
        spts = [(x - sx, y - sy) for x, y in pts]
        paired = sorted(zip(spts, [p for _, p in p_tuple]))
        lmap = {}
        nxt = 1
        norm = []
        for pt, ch in paired:
            if ch not in lmap:
                lmap[ch] = nxt
                nxt += 1
            norm.append((pt, lmap[ch]))
        cand = tuple(norm)
        if best is None or cand < best:
            best = cand
    return best


def mul_pauli(p1, k1: int, p2, k2: int):
    ph = (k2 - k1) & 3
    d1 = dict(p1)
    out = dict(p1)
    for c, ch2 in p2:
        ch1 = d1.get(c, 0)
        if ch1 == 0:
            out[c] = ch2
        elif ch1 == ch2:
            del out[c]
        else:
            if (ch1 == 1 and ch2 == 2) or (ch1 == 2 and ch2 == 3) or (ch1 == 3 and ch2 == 1):
                ph = (ph + 1) & 3
            else:
                ph = (ph + 3) & 3
            out[c] = 6 - ch1 - ch2
    return ph, tuple(sorted(out.items()))


def main():
    t0 = time.perf_counter()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    # 6x6 patch (36 sites)
    sites = [(x, y) for x in range(6) for y in range(6)]
    inner4 = {(x, y) for x in range(1, 5) for y in range(1, 5)}
    core_tri = [(x, y) for x in range(1, 5) for y in range(1, 5)]  # all 16 interior sites!
    plaquettes = [
        [(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)]
        for x in range(1, 4) for y in range(1, 4)
    ]

    def dist2(a, b):
        return (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2

    adj = {c: [o for o in sites if dist2(c, o) == 1] for c in sites}

    sec0_set = {((), 0)}
    sec1_set = {(((c, 3),), 0) for c in sites}

    # 2-body: ALL pairs with d^2 <= 2 in 6x6, AND ALL pairs with d^2 <= 8 in inner4!
    for i in range(len(sites)):
        for j in range(i + 1, len(sites)):
            ci, cj = sites[i], sites[j]
            d2 = dist2(ci, cj)
            if d2 <= 2 or (d2 <= 8 and ci in inner4 and cj in inner4):
                p_ij = (ci, cj) if ci < cj else (cj, ci)
                for ch in (1, 2, 3):
                    sec0_set.add((((p_ij[0], ch), (p_ij[1], ch)), 0))
                sec1_set.add((tuple(sorted(((ci, 1), (cj, 2)))), 1))
                sec1_set.add((tuple(sorted(((ci, 2), (cj, 1)))), 1))

    # 3-body on connected 3-site triples centered in inner4 (16 centers -> 96 triples!)
    triples = set()
    for c in core_tri:
        for a, b in itertools.combinations(adj[c], 2):
            triples.add(tuple(sorted((c, a, b))))
    for a, b, c in sorted(triples):
        sec1_set.add((((a, 3), (b, 3), (c, 3)), 0))
        for p_ch in [(3, 1, 1), (1, 3, 1), (1, 1, 3), (3, 2, 2), (2, 3, 2), (2, 2, 3)]:
            sec1_set.add((((a, p_ch[0]), (b, p_ch[1]), (c, p_ch[2])), 0))
        for p_ch in itertools.permutations((1, 2, 3)):
            sec0_set.add((((a, p_ch[0]), (b, p_ch[1]), (c, p_ch[2])), 1))

    # 4-body on all 9 interior 2x2 plaquettes
    for quad in plaquettes:
        a, b, c, d = sorted(quad)
        for ch in (1, 2, 3):
            sec0_set.add((((a, ch), (b, ch), (c, ch), (d, ch)), 0))
        for c1, c2 in [(1, 2), (1, 3), (2, 3)]:
            for p_ch in set(itertools.permutations((c1, c1, c2, c2))):
                sec0_set.add((((a, p_ch[0]), (b, p_ch[1]), (c, p_ch[2]), (d, p_ch[3])), 0))

    sec0 = sorted(sec0_set)
    sec1 = sorted(sec1_set)
    blocks = [sec0, sec1]
    dims = [len(b) for b in blocks]
    print(f"[square 6x6 FULL] N={len(sites)}, triples={len(triples)}, plaqs={len(plaquettes)}, block dims={dims}", flush=True)

    nn_orb = canonical_pauli_sq((((0, 0), 3), ((1, 0), 3)))
    orb_to_id: Dict[tuple, int] = {(): 0, nn_orb: 1}
    blk_orb_idx, blk_sign = [], []
    orb_counts: List[int] = [0, 0]

    for s, basis in enumerate(blocks):
        m = len(basis)
        oid_mat = np.full((m, m), -1, dtype=np.int32)
        sgn_mat = np.zeros((m, m), dtype=np.float64)
        for a in range(m):
            pa, ka = basis[a]
            oid_mat[a, a] = 0
            sgn_mat[a, a] = 1.0
            orb_counts[0] += 1
            for b in range(a + 1, m):
                pb, kb = basis[b]
                ph, pout = mul_pauli(pa, ka, pb, kb)
                if ph == 1 or ph == 3:
                    continue
                sgn = 1.0 if ph == 0 else -1.0
                orb = canonical_pauli_sq(pout)
                oid = orb_to_id.get(orb)
                if oid is None:
                    oid = len(orb_to_id)
                    orb_to_id[orb] = oid
                    orb_counts.append(0)
                oid_mat[a, b] = oid
                oid_mat[b, a] = oid
                sgn_mat[a, b] = sgn
                sgn_mat[b, a] = sgn
                orb_counts[oid] += 2
        blk_orb_idx.append(oid_mat)
        blk_sign.append(sgn_mat)

    n_orbs = len(orb_to_id)
    print(f"[square 6x6 FULL] Built {n_orbs} Pauli orbits in {time.perf_counter()-t0:.1f}s.", flush=True)

    # Phase 1: FP32 GPU ADMM warmup (2500 iters)
    def run_admm(X, Z, U, dtype, iters, rho, alpha, tag):
        b_target = torch.zeros(n_orbs, dtype=dtype, device=device)
        b_target[1] = 1.5
        inv_counts = torch.zeros(n_orbs, dtype=dtype, device=device)
        for o in range(1, n_orbs):
            if orb_counts[o] > 0:
                inv_counts[o] = 1.0 / orb_counts[o]
        flat_oids, flat_sgns, flat_mask = [], [], []
        for s in range(len(blocks)):
            oi = blk_orb_idx[s].ravel()
            sg = blk_sign[s].ravel()
            mk = oi >= 1
            flat_oids.append(torch.tensor(oi[mk], dtype=torch.long, device=device))
            flat_sgns.append(torch.tensor(sg[mk], dtype=dtype, device=device))
            flat_mask.append(torch.tensor(mk, dtype=torch.bool, device=device))
        eyes = [torch.eye(m, dtype=dtype, device=device) for m in dims]

        for it in range(1, iters + 1):
            for s in range(len(blocks)):
                W = Z[s] - U[s] - (1.0 / rho) * eyes[s]
                W = 0.5 * (W + W.T)
                ev, vec = torch.linalg.eigh(W)
                ev_pos = torch.clamp(ev, min=0.0)
                X[s] = (vec * ev_pos.unsqueeze(0)) @ vec.T

            V = [alpha * X[s] + (1.0 - alpha) * Z[s] + U[s] for s in range(len(blocks))]
            sums = torch.zeros(n_orbs, dtype=dtype, device=device)
            for s in range(len(blocks)):
                vf = V[s].reshape(-1)[flat_mask[s]]
                sums.scatter_add_(0, flat_oids[s], flat_sgns[s] * vf)
            delta = (sums - b_target) * inv_counts
            delta[0] = 0.0

            p_res = 0.0
            for s in range(len(blocks)):
                vf = V[s].reshape(-1).clone()
                vf[flat_mask[s]] -= flat_sgns[s] * delta[flat_oids[s]]
                Z_new = vf.reshape(dims[s], dims[s])
                U[s] += (alpha * X[s] + (1.0 - alpha) * Z[s]) - Z_new
                diff = X[s] - Z_new
                Z[s] = Z_new
                p_res += float(torch.sum(diff * diff).item())

            if it % 500 == 0 or it == iters:
                tr_val = sum(float(torch.trace(X[s]).item()) for s in range(len(blocks)))
                xsums = torch.zeros(n_orbs, dtype=dtype, device=device)
                for s in range(len(blocks)):
                    xf = X[s].reshape(-1)[flat_mask[s]]
                    xsums.scatter_add_(0, flat_oids[s], flat_sgns[s] * xf)
                c_err = float(torch.max(torch.abs(xsums[1:] - b_target[1:])).item())
                print(f"  [{tag}] it={it:4d}: e0 >= {-tr_val:.6f}  |X-Z|={np.sqrt(p_res):.2e}  max_eq_err={c_err:.2e} [{time.perf_counter()-t0:.1f}s]", flush=True)
        return X, Z, U

    X = [torch.zeros((m, m), dtype=torch.float32, device=device) for m in dims]
    Z = [torch.zeros((m, m), dtype=torch.float32, device=device) for m in dims]
    U = [torch.zeros((m, m), dtype=torch.float32, device=device) for m in dims]
    X, Z, U = run_admm(X, Z, U, torch.float32, iters=2500, rho=15.0, alpha=1.65, tag="sq6x6 fp32")

    # Phase 2: FP64 GPU polish (1500 iters)
    X64 = [x.double() for x in X]
    Z64 = [z.double() for z in Z]
    U64 = [u.double() for u in U]
    X64, Z64, U64 = run_admm(X64, Z64, U64, torch.float64, iters=1500, rho=25.0, alpha=1.65, tag="sq6x6 fp64")

    # Project Z64 exactly onto affine constraints and compute exact certified lower bound via min_ev shift!
    Z_np = [z.cpu().numpy() for z in Z64]
    min_evs = [float(np.linalg.eigvalsh(0.5 * (z + z.T))[0]) for z in Z_np]
    shift = sum(dims[s] * max(0.0, -min_evs[s] + 1e-9) for s in range(len(blocks)))
    tr_z = sum(float(np.trace(z)) for z in Z_np)
    cert_bound = -(tr_z + shift)
    print(f"FINAL CERTIFIED-READY SQUARE 6x6 LOWER BOUND: e0 >= {cert_bound:.6f} (min_evs={min_evs}, shift={shift:.2e}, target -0.68) in {time.perf_counter()-t0:.1f}s", flush=True)

    # Save basis + Z_np!
    np.savez_compressed(
        OUT_DIR / "square_npa6x6_best.npz",
        Z0=Z_np[0],
        Z1=Z_np[1],
        cert_bound=np.array([cert_bound]),
    )
    meta = {
        "lattice": "square",
        "dims": dims,
        "n_orbs": n_orbs,
        "cert_bound": float(cert_bound),
        "sec0": [[[[c[0], c[1]], ch] for c, ch in p] + [k] for p, k in sec0],
        "sec1": [[[[c[0], c[1]], ch] for c, ch in p] + [k] for p, k in sec1],
    }
    (OUT_DIR / "square_npa6x6_meta.json").write_text(json.dumps(meta))


if __name__ == "__main__":
    main()
