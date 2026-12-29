#!/bin/bash
#SBATCH --job-name=maxpq-sweep
#SBATCH --partition=cpu
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=1
#SBATCH --mem=8G
#SBATCH --output=logs/sweep-%A_%a.out
#SBATCH --error=logs/sweep-%A_%a.err

set -euo pipefail
export LC_ALL=C
export LANG=C

PROJECT="${SLURM_SUBMIT_DIR:-$PWD}"
SAGE_ENV="$HOME/projects/tuple8-study-20261017-a/tools/sage"
export PATH="$SAGE_ENV/bin:$PATH"
SAGE_PY="$SAGE_ENV/bin/python"
MANIFEST="${MAXPQ_MANIFEST:-manifest.tsv}"

LINE="$(awk -v i="$SLURM_ARRAY_TASK_ID" 'NR==i+2{print; exit}' "$PROJECT/$MANIFEST" | tr -d '\r')"
IFS=$'\t' read -r task_index n secret err model targets out <<< "$LINE"

export PYTHONPATH="$PROJECT/src:${PYTHONPATH:-}"
export ESTIMATOR_COMMIT="6019056"

echo "JobID=$SLURM_JOB_ID ArrayTask=$SLURM_ARRAY_TASK_ID"
echo "Host=$(hostname) CPUs=${SLURM_CPUS_PER_TASK:-1} Mem=${SLURM_MEM_PER_NODE:-unspecified}"
echo "task=$task_index N=$n secret=$secret error=$err model=$model out=$out"
echo "Start=$(date -u +%Y-%m-%dT%H:%M:%SZ)"

"$SAGE_PY" "$PROJECT/scripts/maxpq_sweep.py" \
  --n "$n" \
  --secret "$secret" \
  --error "$err" \
  --model "$model" \
  --targets "$targets" \
  --out "$PROJECT/$out" \
  --x-tol 0.01

echo "End=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
