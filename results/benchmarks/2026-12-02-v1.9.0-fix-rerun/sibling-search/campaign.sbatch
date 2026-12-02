#!/bin/bash
#SBATCH --job-name=v190fix-camp
#SBATCH --account=pi-hohndor
#SBATCH --partition=batch
#SBATCH --time=4:00:00
#SBATCH --cpus-per-task=2
#SBATCH --mem=12G
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v190-nif-20261202/campaign/logs/task-%A_%a.out
# Sibling search for the 1.9.0 nominal fix: one task per line of tasks.txt (GEN SEED COUNT), the fixed km
# (release defaults, KM_THREADS=1) against HermiT 1.4.3 (hermit/HCheck). Summary: OUT/GEN/SEED/summary.tsv.
set -u
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
module load java/24.0.2 >/dev/null 2>&1
line=$(sed -n "$((SLURM_ARRAY_TASK_ID + 1))p" /ibex/scratch/projects/c2014/hohndor/km/v190-nif-20261202/campaign/tasks.txt)
set -- $line
CP=$(ls /ibex/scratch/hohndor/missed-170/campaign/jars/*.jar | tr '\n' ':')
export TMPDIR=/ibex/scratch/projects/c2014/hohndor/km/v190-nif-20261202/campaign/tmp-$SLURM_ARRAY_JOB_ID-$SLURM_ARRAY_TASK_ID; mkdir -p $TMPDIR
CAMPAIGN_PLAIN=1 python3 /ibex/scratch/projects/c2014/hohndor/km/v190-nif-20261202/campaign/campaign.py $1 $2 $3 /ibex/scratch/projects/c2014/hohndor/km/v190-nif-20261202/campaign/out /ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/bin/km-1.9.0-fix/km java "$CP"
rm -rf $TMPDIR
echo "=== DONE $1 $2 $(date +%T)"
