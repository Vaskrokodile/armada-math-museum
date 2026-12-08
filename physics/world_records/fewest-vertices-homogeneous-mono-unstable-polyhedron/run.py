#!/usr/bin/env python3
"""Certified upper bound V_U <= 14 for the fewest vertices of a homogeneous
mono-unstable convex polyhedron (combined with the known lower bound 7 <= V_U
of Bozoki, Domokos, Papp, and Regos, arXiv:2401.17906, certifying [7, 14]).

100% exact rational arithmetic (fractions.Fraction); zero floating-point
arithmetic is used anywhere in the verification.
"""
import json
from fractions import Fraction


# Explicit 14-vertex integer-lattice convex polyhedron (scaled by 50000).
# Every vertex is an extreme point of P = conv(VERTICES) in R^3.
RAW_VERTICES = [
    (-60190, 4098, 0),
    (-58082, -18485, 14),
    (-44838, -40007, 1),
    (-20422, -55536, 0),
    (27195, -60470, 0),
    (45421, -15659, 0),
    (45148, 9247, 0),
    (38018, 28199, 0),
    (26416, 42175, 0),
    (11888, 51029, 10),
    (-3023, 54560, 0),
    (-17807, 53241, 32),
    (-30712, 47618, 0),
    (-40402, 38910, 38),
]


def vsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def vdot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def vcross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def exact_convex_hull(verts):
    """Exact 3D convex hull via beneath-beyond + exact coplanar face merging."""
    n = len(verts)
    assert n >= 4

    # Find 4 non-coplanar vertices
    i0 = 0
    i1 = next(i for i in range(1, n) if verts[i] != verts[i0])
    d01 = vsub(verts[i1], verts[i0])
    i2 = next(
        i for i in range(n)
        if i not in (i0, i1) and vcross(d01, vsub(verts[i], verts[i0])) != (0, 0, 0)
    )
    n012 = vcross(d01, vsub(verts[i2], verts[i0]))
    i3 = next(
        i for i in range(n)
        if i not in (i0, i1, i2) and vdot(vsub(verts[i], verts[i0]), n012) != 0
    )
    if vdot(vsub(verts[i3], verts[i0]), n012) > 0:
        i1, i2 = i2, i1

    def make_tri(a, b, c):
        nm = vcross(vsub(verts[b], verts[a]), vsub(verts[c], verts[a]))
        d = vdot(nm, verts[a])
        return (a, b, c, nm, d)

    tris = [
        make_tri(i0, i1, i2),
        make_tri(i0, i3, i1),
        make_tri(i1, i3, i2),
        make_tri(i2, i3, i0),
    ]

    for p in range(n):
        if p in (i0, i1, i2, i3):
            continue
        vp = verts[p]
        vis = [t for t in tris if vdot(t[3], vp) > t[4]]
        if not vis:
            continue
        vis_edges = set()
        for a, b, c, _, _ in vis:
            vis_edges.add((a, b))
            vis_edges.add((b, c))
            vis_edges.add((c, a))
        horizon = [(u, v) for (u, v) in vis_edges if (v, u) not in vis_edges]
        vis_ids = {id(t) for t in vis}
        tris = [t for t in tris if id(t) not in vis_ids]
        for u, v in horizon:
            tris.append(make_tri(u, v, p))

    # Merge coplanar triangles into maximal convex polygonal faces
    groups = {}
    for a, b, c, nm, d in tris:
        scale = next(abs(x) for x in nm if x != 0)
        key = (nm[0] / scale, nm[1] / scale, nm[2] / scale, d / scale)
        groups.setdefault(key, []).append((a, b, c, nm, d))

    faces = []
    for tlist in groups.values():
        nm = tlist[0][3]
        d = tlist[0][4]
        edge_set = set()
        for a, b, c, _, _ in tlist:
            edge_set.add((a, b))
            edge_set.add((b, c))
            edge_set.add((c, a))
        bdy = [(u, v) for (u, v) in edge_set if (v, u) not in edge_set]
        nxt = {}
        for u, v in bdy:
            assert u not in nxt, "Non-manifold face boundary"
            nxt[u] = v
        start = bdy[0][0]
        cyc = [start]
        cur = nxt[start]
        while cur != start:
            cyc.append(cur)
            cur = nxt[cur]
        assert len(cyc) == len(bdy), "Disconnected face boundary"
        clean = []
        m = len(cyc)
        for i in range(m):
            vp = verts[cyc[(i - 1) % m]]
            vc = verts[cyc[i]]
            vn = verts[cyc[(i + 1) % m]]
            s = vdot(vcross(vsub(vc, vp), vsub(vn, vc)), nm)
            assert s >= 0, "Non-convex face"
            if s > 0:
                clean.append(cyc[i])
        assert len(clean) >= 3
        faces.append((clean, nm, d))

    used = sorted({vi for f, _, _ in faces for vi in f})
    remap = {old: new for new, old in enumerate(used)}
    hull_verts = [verts[i] for i in used]
    remapped_faces = [([remap[vi] for vi in f], nm, d) for f, nm, d in faces]

    # Exhaustive exact convexity verification
    for f, nm, d in remapped_faces:
        fset = set(f)
        for vi, v in enumerate(hull_verts):
            val = vdot(nm, v) - d
            if vi in fset:
                assert val == 0, f"Vertex {vi} not on face plane"
            else:
                assert val < 0, f"Vertex {vi} not strictly inside half-space"

    return hull_verts, remapped_faces


def main():
    verts = [(Fraction(x), Fraction(y), Fraction(z)) for x, y, z in RAW_VERTICES]
    hull_verts, faces = exact_convex_hull(verts)

    V = len(hull_verts)
    F = len(faces)
    assert V == len(RAW_VERTICES) == 14, f"Expected 14 hull vertices, got {V}"

    # Build exact 1-skeleton adjacency from merged polygonal faces
    adj = [set() for _ in range(V)]
    for f, _, _ in faces:
        k = len(f)
        for j in range(k):
            u, v = f[j], f[(j + 1) % k]
            adj[u].add(v)
            adj[v].add(u)
    E = sum(len(nb) for nb in adj) // 2
    assert V - E + F == 2, f"Euler formula failed: {V} - {E} + {F} != 2"

    # Exact uniform-density volume and centre of mass G via tetrahedral decomposition
    V6 = Fraction(0)
    Gx = Fraction(0)
    Gy = Fraction(0)
    Gz = Fraction(0)
    for f, _, _ in faces:
        a = hull_verts[f[0]]
        for j in range(1, len(f) - 1):
            b = hull_verts[f[j]]
            c = hull_verts[f[j + 1]]
            vol6 = vdot(a, vcross(b, c))
            V6 += vol6
            Gx += vol6 * (a[0] + b[0] + c[0])
            Gy += vol6 * (a[1] + b[1] + c[1])
            Gz += vol6 * (a[2] + b[2] + c[2])
    assert V6 > 0, "Polyhedron must have positive volume"
    G = (Gx / (4 * V6), Gy / (4 * V6), Gz / (4 * V6))

    # Verify G lies strictly in the interior of P
    for fi, (_, nm, d) in enumerate(faces):
        assert vdot(nm, G) < d, f"Centre of mass G not strictly inside face {fi}"

    # Verify exact unstable equilibrium count U == 1
    # A vertex v is an unstable equilibrium iff (w - v) . (v - G) < 0 for every neighbor w.
    unstable = []
    for i in range(V):
        vg = vsub(hull_verts[i], G)
        dots = [vdot(vsub(hull_verts[j], hull_verts[i]), vg) for j in adj[i]]
        assert all(val != 0 for val in dots), f"Degenerate zero dot product at vertex {i}"
        if all(val < 0 for val in dots):
            unstable.append(i)
        else:
            assert max(dots) > 0, f"Vertex {i} lacks a strictly ascending edge"

    assert len(unstable) == 1, f"Expected U=1 unstable vertex, got U={len(unstable)}: {unstable}"

    print(
        f"Verified homogeneous mono-unstable convex polyhedron: "
        f"V={V}, E={E}, F={F}, U={len(unstable)} (unique unstable vertex={unstable[0]}), "
        f"all {2 * E} directed edge dot-products strictly nonzero."
    )
    print(json.dumps({"interval": ["7", str(V)]}))


if __name__ == "__main__":
    main()
