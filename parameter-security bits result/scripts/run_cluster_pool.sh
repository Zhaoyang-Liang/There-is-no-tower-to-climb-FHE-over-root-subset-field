#!/bin/bash
#SBATCH --job-name=maxpq-pool
#SBATCH --partition=cpu
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=24
#SBATCH --mem=64G
#SBATCH --output=logs/pool-%j.out
#SBATCH --error=logs/pool-%j.err

set -euo pipefail
export LC_ALL=C
export LANG=C

PROJECT="${SLURM_SUBMIT_DIR:-$PWD}"
SAGE_ENV="$HOME/projects/tuple8-study-20261017-a/tools/sage"
export PATH="$SAGE_ENV/bin:$PATH"
MANIFEST="${MAXPQ_MANIFEST:-manifest_priority3_cluster.tsv}"
WORKERS="${MAXPQ_WORKERS:-24}"

export PYTHONPATH="$PROJECT/src:${PYTHONPATH:-}"
export ESTIMATOR_COMMIT="6019056"

echo "JobID=$SLURM_JOB_ID Host=$(hostname) CPUs=${SLURM_CPUS_PER_TASK:-1} Mem=${SLURM_MEM_PER_NODE:-unspecified}"
echo "Manifest=$MANIFEST Workers=$WORKERS"
echo "Start=$(date -u +%Y-%m-%dT%H:%M:%SZ)"

"$SAGE_ENV/bin/python" "$PROJECT/scripts/run_tasks.py" \
  --manifest "$PROJECT/$MANIFEST" \
  --workers "$WORKERS" \
  --python "$SAGE_ENV/bin/python" \
  --log-dir "$PROJECT/logs"

echo "End=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
