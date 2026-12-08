#!/usr/bin/env bash
set -euo pipefail
pkill -f "[m]ega_armada_v6_daemon.py" || true
pkill -f "[a]rmada_v6_pure_math_daemon.py" || true
sleep 1
mkdir -p /workspace/runs/mega_armada_v6/{coach_inbox,coach_archive,rsi_native,checkpoints,oma_accepted_proofs,physics_ready}
cd /workspace/armada_v6_super
PYTHONPATH=/workspace/armada_v6_super setsid nohup python3 -u pure_math_sprint/mega_armada_v6_daemon.py \
  --run_dir /workspace/runs/mega_armada_v6 \
  --pretrain_steps 8 \
  --max_cycles 150 \
  --target_solves 50 \
  --max_minutes 55 \
  --rotate_after_stale 6 \
  > /workspace/runs/mega_armada_v6/daemon.log 2>&1 < /dev/null &
sleep 2
ps aux | grep "[m]ega_armada_v6_daemon.py" || true
