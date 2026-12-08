"""Quick 10-second check of bare + 2-body dual bounds on compact complete-triangle
Kagome clusters (14-site, 16-site D_2, 18-site D_3)!
"""
from __future__ import annotations

import time
from itertools import combinations
from typing import Tuple

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh


def tri_dist_sq(p1, p2):
    du = p2[0] - p1[0]
    dv = p2[1] - p1[1]
    return du * du + du * dv + dv * dv


def build_kagome_ball(max_r2: int):
    pts = []
    for u in range(-6, 7):
        for v in range(-6, 7):
            if u % 2 == 0 and v % 2 == 0:
                continue
            r2 = u * u + u * v + v * v
            if r2 <= max_r2:
                pts.append((u, v))
    return sorted(pts)


def build_complete_triangle_clusters():
    # 1) 12-site David Star (6 triangles, 18 bonds)
    ds12 = [
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2),
    ]
    # 2) 16-site: David Star + 2 opposite triangles attached at (1,1) and (-1,-1)
    # Wait: at (1,1), neighbors are (1,0), (0,1) [in DS] and (1,2), (2,1) [new! forms up-tri (1,1)-(1,2)-(2,1)?
    # Check: (1,2)-(1,1)=(0,1) NN, (2,1)-(1,1)=(1,0) NN, (2,1)-(1,2)=(1,-1) NN! YES! Complete triangle!]
    # Opposite at (-1,-1): (-1,-2) and (-2,-1)! Forms complete triangle (-1,-1)-(-1,-2)-(-2,-1)!
    kag16_d2 = sorted(ds12 + [(1, 2), (2, 1), (-1, -2), (-2, -1)])
    # 3) 18-site: 3 hexagons around central triangle (1,0)-(0,1)-(1,1) PLUS 3 outer tips closing all 3 pairs!
    # Wait: let's take 15-site 3-hex:
    kag15 = sorted(set([
        (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
        (1, 0), (1, 1), (2, 1), (3, 0), (3, -1), (2, -1),
        (0, 1), (1, 1), (1, 2), (0, 3), (-1, 3), (-1, 2),
    ]))
    # Check outer degree-2 sites in kag15:
    # Add 3 tips: (2,-2)? No, (2,-2) is hole!
    # Let's check 18-site = David Star + 3 triangles at (1,1), (-2,1), (1,-2) (full D_3 symmetry! 9 complete triangles, 27 bonds!)
    # At (1,1): add (1,2), (2,1)
    # Rotate by 120 deg: (u,v) -> (-u-v, u)
    # (1,1) -> (-2,1), (1,2) -> (-3,1), (2,1) -> (-3,2)
    # (-2,1) -> (1,-2), (-3,1) -> (2,-3), (-3,2) -> (1,-3)
    kag18_d3 = sorted(ds12 + [(1, 2), (2, 1), (-3, 1), (-3, 2), (2, -3), (1, -3)])
    # 4) 18-site compact: 3 hexagons + 3 bridging tips between hexagons:
    # Between Hex(0,0) and Hex(2,0): (1,-1) and (2,-1) are ALREADY NN! (forms down-tri (1,0)-(1,-1)-(2,-1)!)
    # Between Hex(0,0) and Hex(0,2): (-1,1) and (-1,2) are ALREADY NN! (forms down-tri (0,1)-(-1,1)-(-1,2)!)
    # Between Hex(2,0) and Hex(0,2): (2,1) and (1,2) are ALREADY NN! (forms down-tri (1,1)-(2,1)-(1,2)!)
    # Check outer edges of kag15: (-1,0)-(0,-1), (3,0)-(3,-1), (0,3)-(-1,3) -> add their 3 triangle tips:
    # (-1,-1) [forms tri with (-1,0),(0,-1)], (4,-1) [? (4,-1)-(3,0)=(1,-1) NN, (4,-1)-(3,-1)=(1,0) NN!], (-1,4)?
    # (-1,4)-(0,3)=(-1,1) NN, (-1,4)-(-1,3)=(0,1) NN!
    # WAIT: (-1,-1), (4,-1), (-1,4) -> 18 sites, 10 complete triangles? Let's check bond count!
    kag18_3hex_closed = sorted(kag15 + [(-1, -1), (4, -1), (-1, 4)])
    return [("ds12", ds12), ("kag16_d2", kag16_d2), ("kag18_d3", kag18_d3), ("kag18_3hex_closed", kag18_3hex_closed)]


def test_bare(name, coords):
    t0 = time.perf_counter()
    n = len(coords)
    for u, v in coords:
        assert not (u % 2 == 0 and v % 2 == 0), f"Bad site {(u, v)} in {name}"
    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if tri_dist_sq(coords[i], coords[j]) == 1]
    # Count triangles
    adj = {i: set() for i in range(n)}
    for i, j in nn_bonds:
        adj[i].add(j)
        adj[j].add(i)
    tris = 0
    for i in range(n):
        for j in adj[i]:
            if j > i:
                for k in adj[i] & adj[j]:
                    if k > j:
                        tris += 1
    # Build S_z = 0 (even n)
    half = n // 2
    states = np.array(sorted(sum(1 << b for b in c) for c in combinations(range(n), half)), dtype=np.int32)
    dim = len(states)
    # Build H = sum_{nn_bonds} S_i . S_j
    diag = np.zeros(dim, dtype=np.float64)
    rows_l, cols_l = [], []
    for i, j in nn_bonds:
        bi = (states >> i) & 1
        bj = (states >> j) & 1
        same = (bi == bj)
        diag += np.where(same, 0.25, -0.25)
        diff_idx = np.nonzero(~same)[0]
        flipped = states[diff_idx] ^ ((1 << i) | (1 << j))
        target_idx = np.searchsorted(states, flipped)
        rows_l.append(diff_idx.astype(np.int32))
        cols_l.append(target_idx.astype(np.int32))
    rows = np.concatenate([np.arange(dim, dtype=np.int32)] + rows_l)
    cols = np.concatenate([np.arange(dim, dtype=np.int32)] + cols_l)
    vals = np.concatenate([diag] + [np.full(len(r), 0.5, dtype=np.float64) for r in rows_l])
    H = csr_matrix((vals, (rows, cols)), shape=(dim, dim))
    e0 = float(eigsh(H, k=1, which="SA", return_eigenvectors=False)[0])
    # Energy per site bound = (2 / len(nn_bonds)) * e0
    ebound = (2.0 / len(nn_bonds)) * e0
    print(f"{name:20s}: N={n:2d} bonds={len(nn_bonds):2d} tris={tris:2d} dim={dim:5d} E0={e0:.5f} -> bare e0 >= {ebound:.6f} [{time.perf_counter()-t0:.1f}s]", flush=True)


def main():
    for name, coords in build_complete_triangle_clusters():
        test_bare(name, coords)


if __name__ == "__main__":
    main()
