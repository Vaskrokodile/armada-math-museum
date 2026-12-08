#!/usr/bin/env bash
set -euo pipefail

pkill -f "[a]rmada_v6_pure_math_daemon.py" || true
sleep 1

mkdir -p /workspace/runs/pure_math_sprint/{coach_inbox,coach_archive,checkpoints,verified_lean}
rm -f /workspace/runs/pure_math_sprint/daemon.log

cd /workspace/armada_v6_super
PYTHONPATH=/workspace/armada_v6_super nohup python3 -u pure_math_sprint/armada_v6_pure_math_daemon.py \
  --run_dir /workspace/runs/pure_math_sprint \
  --pretrain_steps 15 \
  --max_cycles 160 \
  --target_solves 15 \
  --max_minutes 52 \
  --rotate_after_stale 14 \
  > /workspace/runs/pure_math_sprint/daemon.log 2>&1 < /dev/null &

PID=$!
echo "Launched armada_v6_pure_math_daemon PID=$PID"

# Poll up to 110s until Cycle 1 completes or process exits
for i in $(seq 1 55); do
  if ! kill -0 "$PID" 2>/dev/null; then
    echo "DAEMON_EXITED_EARLY"
    tail -n 60 /workspace/runs/pure_math_sprint/daemon.log || true
    exit 1
  fi
  if [ -f /workspace/runs/pure_math_sprint/telemetry.json ]; then
    sleep 4
    break
  fi
  sleep 2
done

echo "=== DAEMON LOG ==="
tail -n 55 /workspace/runs/pure_math_sprint/daemon.log || true
echo "=== SOLVED FRONTIER ==="
cat /workspace/runs/pure_math_sprint/solved_frontier.jsonl 2>/dev/null || echo "NONE_YET"
echo "=== TELEMETRY SUMMARY ==="
python3 -c '
import json, os
p = "/workspace/runs/pure_math_sprint/telemetry.json"
if os.path.exists(p):
    t = json.load(open(p))
    print(json.dumps({k: t[k] for k in ("cycle","solved_count","solved_ids","mean_decode_tps","swarm_h1_gap","vram_allocated_mb","pretrain_final_ce")}, indent=2))
    for s in t["slots"]:
        print(" SLOT:", s["model"], "prob=", s["active_problem"], "best_r=", s["best_reward"], "top=", (s["top_samples"][0]["dsl"][:70] if s["top_samples"] else ""))
'
