#!/bin/bash
#SBATCH --job-name=wap-diff
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=1
#SBATCH --mem=64G
#SBATCH --time=03:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202/logs/diff-%j.log
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
/usr/bin/python3.9 $I/scripts/diff_witness.py $I/wrong-pairs.tsv $I/diff && echo DIFF-DONE
