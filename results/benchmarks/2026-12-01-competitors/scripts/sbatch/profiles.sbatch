#!/bin/bash
#SBATCH --job-name=bc-profiles
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=32G
#SBATCH --time=06:00:00
#SBATCH --array=0-7
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/profiles-%A_%a.log
# Untimed: OWL 2 profile membership (OWL API 5.5.1 profile checkers) of every input.
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
args=$(awk -F'\t' -v t=$SLURM_ARRAY_TASK_ID 'NR>1 && (NR-2)%8==t {print $1, $2}' $R/inputs/manifest.tsv)
mkdir -p $R/profiles
/usr/bin/java -Xmx24g -cp $R/harness/java/hermit/target/runner-hermit.jar org.kmbenchmark.ProfileCheck $args > $R/profiles/$SLURM_ARRAY_TASK_ID.tsv
echo DONE
