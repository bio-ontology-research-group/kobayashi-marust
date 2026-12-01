#!/bin/bash
#SBATCH --job-name=bc-features
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=08:00:00
#SBATCH --array=0-15
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/features-%A_%a.log
# Untimed: structural features of every input (km features, KM release-merge head), for the subset analysis.
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201; mkdir -p $R/features
awk -F'\t' -v t=$SLURM_ARRAY_TASK_ID 'NR>1 && (NR-2)%16==t {print $1, $2}' $R/inputs/manifest.tsv | while read n p; do
  [ -s $R/features/$n.json ] && continue
  timeout 600 $R/bin/km-head/km features $p > $R/features/$n.json 2> $R/features/$n.err || echo "{\"ont\": \"$n\", \"status\": \"failed\"}" > $R/features/$n.json
done
echo DONE
