#!/bin/bash
#SBATCH --job-name=kmb-run
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --export=NONE
#SBATCH --cpus-per-task=2
#SBATCH --mem=70G
#SBATCH --time=03:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205/logs/run-%x-%A_%a.out
# usage: sbatch --array=0-N run2.sbatch SET REASONER
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205
export TMPDIR=$R/tmp/${SLURM_ARRAY_JOB_ID}_${SLURM_ARRAY_TASK_ID}
mkdir -p "$TMPDIR"; cd "$TMPDIR"
for v in $(env | grep -o '^KM_[A-Z0-9_]*' || true); do unset $v; done
/usr/bin/python3.9 $R/harness/run2.py --set "$1" --reasoner "$2" --task "$SLURM_ARRAY_TASK_ID" "${@:3}"
rm -rf "$TMPDIR"
echo TASK-DONE
