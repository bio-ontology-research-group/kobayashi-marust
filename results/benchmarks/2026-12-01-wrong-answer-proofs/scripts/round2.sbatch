#!/bin/bash
#SBATCH --job-name=wap-r2
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=16
#SBATCH --mem=120G
#SBATCH --time=12:00:00
#SBATCH --exclude=cn603-25-l
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202/logs/r2-%j.log
# usage: sbatch round2.sbatch LIST   (lines "witness oracle"; 8 at a time)
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
xargs -a "$1" -n 2 -P 8 sh -c "bash $I/scripts/prove_round2.sh \$0 \$1 > $I/logs/r2-w-\$0.log 2>&1"
echo R2-DONE
