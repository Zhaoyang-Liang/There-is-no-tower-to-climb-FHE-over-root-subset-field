#!/bin/bash
#SBATCH --job-name=rs-est-g1
#SBATCH --partition=cpu
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=1
#SBATCH --mem=8G
#SBATCH --output=logs/rsest-%j.out
#SBATCH --error=logs/rsest-%j.err

set -euo pipefail
export LC_ALL=C
export LANG=C
PROJECT="${SLURM_SUBMIT_DIR:-$PWD}"
SAGE_ENV="$HOME/projects/tuple8-study-20261017-a/tools/sage"
export PATH="$SAGE_ENV/bin:$PATH"
export PYTHONPATH="$PROJECT/src:$PROJECT/scripts:${PYTHONPATH:-}"
"$SAGE_ENV/bin/python" "$PROJECT/scripts/eval_param_table.py"
