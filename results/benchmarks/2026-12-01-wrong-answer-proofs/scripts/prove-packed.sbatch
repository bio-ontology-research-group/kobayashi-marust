#!/bin/bash
#SBATCH --job-name=wap-pack
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=32
#SBATCH --mem=230G
#SBATCH --time=24:00:00
#SBATCH --exclude=cn603-25-l
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202/logs/pack-%j.log
# usage: sbatch prove-packed.sbatch LIST  (runs the witnesses of LIST, 12 at a time)
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
xargs -a "$1" -n 1 -P 12 -I{} bash -c "bash $I/scripts/prove_one.sh {} > $I/logs/pack-w-{}.log 2>&1"
echo PACK-DONE
