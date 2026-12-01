#!/bin/bash
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --exclude=cn603-25-l
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=14:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%A_%a.log
# usage: sbatch --job-name=bs-<root>-<id> --array=0-(N-1) run_bench.sbatch <root: random-root|cls-root> <reasoner id>
# The competitor run's run_bench.py (copied unchanged) on another root: one core, 240 s, 20 GiB, gold-6248.
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/$1
export TMPDIR=$R/../tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}
mkdir -p "$TMPDIR"; cd "$TMPDIR"
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
/usr/bin/python3.9 $R/harness/run_bench.py --root $R --reasoner "$2" --task "$SLURM_ARRAY_TASK_ID" "${@:3}"
rm -rf "$TMPDIR"; echo TASK-DONE
