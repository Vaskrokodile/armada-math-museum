#!/usr/bin/env python3
import json, os, subprocess, sys
from fractions import Fraction

sys.path.insert(0, "/workspace/runs/wave4_armada_v6/physics_ready")
from pk3_verify_poly import exact_convex_hull, vsub, vdot, vcross

WORK = "/workspace/runs/wave5_supreme/physics_ready"
os.chdir(WORK)

def verify_json(jp, den=100000):
    data = json.load(open(jp))
    verts = [(Fraction(round(x * den), den), Fraction(round(y * den), den), Fraction(round(z * den), den))
             for x, y, z in data["verts"]]
    hull_verts, faces = exact_convex_hull(verts)
    V = len(hull_verts); F = len(faces)
    V6 = Fraction(0); Gx = Fraction(0); Gy = Fraction(0); Gz = Fraction(0)
    for f, nm, d in faces:
        a = hull_verts[f[0]]
        for j in range(1, len(f) - 1):
            b = hull_verts[f[j]]; c = hull_verts[f[j + 1]]
            vol6 = vdot(a, vcross(b, c))
            V6 += vol6
            Gx += vol6 * (a[0] + b[0] + c[0])
            Gy += vol6 * (a[1] + b[1] + c[1])
            Gz += vol6 * (a[2] + b[2] + c[2])
    assert V6 > 0
    G = (Gx / (4 * V6), Gy / (4 * V6), Gz / (4 * V6))
    assert all(vdot(nm, G) < d for f, nm, d in faces), "G not interior!"
    adj = [set() for _ in range(V)]
    for f, nm, d in faces:
        for j in range(len(f)):
            u, v = f[j], f[(j + 1) % len(f)]
            adj[u].add(v); adj[v].add(u)
    unstable = [i for i in range(V) if all(vdot(vsub(hull_verts[j], hull_verts[i]), vsub(hull_verts[i], G)) < 0 for j in adj[i])]
    zero_dots = sum(1 for i in range(V) for j in adj[i] if vdot(vsub(hull_verts[j], hull_verts[i]), vsub(hull_verts[i], G)) == 0)
    print(f"EXACT VERIFY {jp} (DEN={den}): V={V}, F={F}, U={len(unstable)}, unstable={unstable}, zero_dots={zero_dots}", flush=True)
    return V, F, len(unstable), zero_dots

def json_to_seed3d(jp, tp):
    v = json.load(open(jp))["verts"]
    with open(tp, "w") as f:
        f.write(f"{len(v)}\n")
        for x, y, z in v:
            f.write(f"{x:.12f} {y:.12f} {z:.12f}\n")

verify_json("f3d_v14.json", den=100000)

cur_v = 14
while cur_v > 9:
    jp = f"f3d_v{cur_v}.json"
    if not os.path.exists(jp):
        break
    sp = f"seed3d_{cur_v}.txt"
    json_to_seed3d(jp, sp)
    nxt_v = cur_v - 1
    out_jp = f"f3d_v{nxt_v}.json"
    if os.path.exists(out_jp):
        os.remove(out_jp)
    iters = 350000
    print(f"=== 3D Shaving V={cur_v} -> V={nxt_v} (iters={iters}) ===", flush=True)
    subprocess.run(["./w5e_shave_3d_xyz", sp, str(iters), out_jp], check=False)
    if not os.path.exists(out_jp):
        print(f"Stopped at V={cur_v}", flush=True)
        break
    verify_json(out_jp, den=1000000)
    cur_v = nxt_v
