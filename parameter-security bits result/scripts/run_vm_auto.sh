#!/bin/bash
set -u
PROJECT=/root/projects/maxpq-sweep
SAGE_PY=/root/projects/maxpq-sweep/tools/sage/bin/python
export PATH=/root/projects/maxpq-sweep/tools/sage/bin:$PATH
cd "$PROJECT" || exit 1
mkdir -p logs results
LOG="$PROJECT/logs/vm_auto_step1.log"
echo "start $(date -u +%FT%TZ)" >> "$LOG"
for attempt in 1 2 3 4 5; do
  "$SAGE_PY" scripts/run_tasks.py \
    --manifest manifests/manifest_vm_step1.tsv \
    --workers 46 \
    --python "$SAGE_PY" \
    --log-dir "$PROJECT/logs" >> "$LOG" 2>&1
  rc=$?
  echo "attempt $attempt rc=$rc $(date -u +%FT%TZ)" >> "$LOG"
  if [ "$rc" -eq 0 ]; then
    break
  fi
done
echo "vm done $(date -u +%FT%TZ)" >> "$LOG"
