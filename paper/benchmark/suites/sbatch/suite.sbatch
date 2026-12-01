#!/bin/bash
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --exclude=cn603-25-l
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=08:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%A_%a.log
# usage: sbatch --job-name=bs-<suite> --array=0-(N/K)%P suite.sbatch <run_updates.py|run_explain.py> K [--configs a,b]
# array element i runs tasks i*K .. i*K+K-1 one after another (fewer Slurm jobs; each task is measured alone)
# KM release protocol: one core (pinned), 240 s, 20 GiB per measured run, gold-6248 nodes (same as the competitor run).
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
export TMPDIR=$R/tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}; mkdir -p $TMPDIR; cd $TMPDIR
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
for t in $(seq $((SLURM_ARRAY_TASK_ID * $2)) $((SLURM_ARRAY_TASK_ID * $2 + $2 - 1))); do
  /usr/bin/python3.9 $R/src/suites/$1 $t "${@:3}" || echo "task $t failed"
done
rm -rf $TMPDIR; echo TASK-DONE
