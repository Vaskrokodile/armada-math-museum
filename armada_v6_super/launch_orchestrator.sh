#!/usr/bin/env bash
set -euo pipefail

mkdir -p /workspace/runs/ledgers
pkill -f "armada_super_orchestrator.py" || true
sleep 1

cd /workspace/armada_v6_super
PYTHONPATH=/workspace/armada_v6_super nohup python3 -u world_harness/armada_super_orchestrator.py \
  --server_url http://127.0.0.1:8000 \
  --targets_dir /workspace/armada_v6_super/world_harness/targets \
  --ledger_dir /workspace/runs/ledgers \
  --zig_bin /workspace/armada_v6_super/world_harness/math_world_zig/zig-out/bin/math_world_harness \
  --cycles 20 \
  --batch_size 12 \
  --workers 3 \
  --math_ratio 0.70 \
  --reward_threshold 0.35 \
  > /workspace/runs/orchestrator.log 2>&1 < /dev/null &

ORCH_PID=$!
echo "Launched armada_super_orchestrator PID=$ORCH_PID"
sleep 25
echo "=== ORCHESTRATOR LOG ==="
tail -n 50 /workspace/runs/orchestrator.log || true
echo "=== LEDGERS ==="
ls -la /workspace/runs/ledgers || true
head -n 3 /workspace/runs/ledgers/discoveries_ledger.jsonl 2>/dev/null || true
tail -n 5 /workspace/runs/ledgers/discoveries_ledger.jsonl 2>/dev/null || true
echo "=== METRICS ==="
curl -sf http://127.0.0.1:8000/metrics || true
