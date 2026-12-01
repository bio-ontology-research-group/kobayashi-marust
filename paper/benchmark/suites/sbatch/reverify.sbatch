#!/bin/bash
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=04:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%A_%a.log
# usage: sbatch --job-name=bs-reverify --array=0-39 reverify.sbatch 40   (untimed second verification pass)
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
export TMPDIR=$R/tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}; mkdir -p $TMPDIR; cd $TMPDIR
/usr/bin/python3.9 $R/src/suites/reverify.py $SLURM_ARRAY_TASK_ID $1
rm -rf $TMPDIR; echo TASK-DONE
