#!/bin/bash
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=12:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%A_%a.log
# usage: sbatch --job-name=bs-prep-<mode> --array=0-(N-1) prep.sbatch <random|queries> N   (untimed preparation)
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
export TMPDIR=$R/tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}; mkdir -p $TMPDIR; cd $TMPDIR
/usr/bin/python3.9 $R/src/suites/prep.py "$1" $R ${SLURM_ARRAY_TASK_ID:-0} "${2:-1}"
rm -rf $TMPDIR; echo TASK-DONE
