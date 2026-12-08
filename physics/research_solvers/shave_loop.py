#!/usr/bin/env python3
import json, os, subprocess

WORK = "/workspace/runs/wave5_supreme/physics_ready"
os.chdir(WORK)

def json_to_seed(jp, tp):
    v = json.load(open(jp))["verts"]
    with open(tp, "w") as f:
        f.write(f"{len(v) - 1}\n")
        for x, y, z in v:
            f.write(f"{x:.12f} {y:.12f}\n")

cur_v = 16
while cur_v > 10:
    jp = f"fpyr_v{cur_v}.json"
    if not os.path.exists(jp):
        break
    sp = f"seed{cur_v}.txt"
    json_to_seed(jp, sp)
    nxt_v = cur_v - 1
    out_jp = f"fpyr_v{nxt_v}.json"
    iters = 500000 if nxt_v >= 14 else 1000000
    print(f"=== Shaving V={cur_v} -> V={nxt_v} (iters={iters}) ===", flush=True)
    subprocess.run(["./w5e_shave_pyr", sp, str(iters), out_jp], check=False)
    if not os.path.exists(out_jp):
        print(f"Stopped at V={cur_v} (could not shave to V={nxt_v})", flush=True)
        break
    cur_v = nxt_v
