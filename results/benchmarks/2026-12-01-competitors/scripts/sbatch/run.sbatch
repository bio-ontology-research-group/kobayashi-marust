#!/bin/bash
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --exclude=cn603-25-l
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=14:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/%x-%A_%a.log
# usage: sbatch --job-name=bc-<id> --array=0-106 run.sbatch <reasoner id> [extra run_bench args]
# KM release protocol: one core, 240 s, 20 GiB (scoped watchdog), gold-6248 nodes.
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
export TMPDIR=$R/tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}
mkdir -p "$TMPDIR"; cd "$TMPDIR"
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
/usr/bin/python3.9 $R/harness/run_bench.py --root $R --reasoner "$1" --task "$SLURM_ARRAY_TASK_ID" "${@:2}"
rm -rf "$TMPDIR"
echo TASK-DONE
