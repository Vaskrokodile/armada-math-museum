#!/usr/bin/env bash
set -euo pipefail
pkill -f "[a]rmada_v6_pure_math_daemon.py" || true
sleep 1
cd /workspace/armada_v6_super
PYTHONPATH=/workspace/armada_v6_super setsid nohup python3 -u pure_math_sprint/armada_v6_pure_math_daemon.py \
  --run_dir /workspace/runs/pure_math_sprint \
  --pretrain_steps 10 \
  --max_cycles 160 \
  --target_solves 45 \
  --max_minutes 52 \
  --rotate_after_stale 8 \
  > /workspace/runs/pure_math_sprint/daemon.log 2>&1 < /dev/null &
sleep 1
ps aux | grep "[a]rmada_v6_pure_math_daemon.py" || true
