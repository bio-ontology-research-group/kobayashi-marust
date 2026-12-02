#!/bin/bash
#SBATCH --job-name=wap-prove
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=40G
#SBATCH --time=20:00:00
#SBATCH --exclude=cn603-25-l
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202/logs/prove-%A_%a.log
# usage: sbatch --array=1-N%P prove.sbatch LIST   (LIST: one witness id per line; task i takes line i)
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
W=$(sed -n "${SLURM_ARRAY_TASK_ID}p" "$1")
[ -n "$W" ] && bash $I/scripts/prove_one.sh "$W"
