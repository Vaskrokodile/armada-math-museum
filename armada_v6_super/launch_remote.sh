#!/usr/bin/env bash
set -euo pipefail

mkdir -p /workspace/runs/ledgers
pkill -f "serving.armada_vllm" || true
sleep 1

cd /workspace/armada_v6_super
PYTHONPATH=/workspace/armada_v6_super nohup python3 -u -m serving.armada_vllm \
  --checkpoint_dir /workspace/runs/fleet_v6 \
  --host 127.0.0.1 \
  --port 8000 \
  --max_slots 512 \
  --buckets 1,4,8,16,32,64,128,256 \
  --warmup_buckets 1,4,8,16,32,64 \
  > /workspace/runs/armada_vllm.log 2>&1 < /dev/null &

SERVER_PID=$!
echo "Launched armada_vllm PID=$SERVER_PID"

READY=0
for i in $(seq 1 90); do
  if curl -sf http://127.0.0.1:8000/health > /tmp/health.json 2>/dev/null; then
    READY=1
    break
  fi
  sleep 1
done

if [ "$READY" -ne 1 ]; then
  echo "SERVER_FAILED_TO_START"
  tail -n 60 /workspace/runs/armada_vllm.log || true
  exit 1
fi

echo "HEALTH:"
cat /tmp/health.json
echo ""
echo "MODELS:"
curl -sf http://127.0.0.1:8000/v1/models
echo ""
