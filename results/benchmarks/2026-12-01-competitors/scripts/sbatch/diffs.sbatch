#!/bin/bash
#SBATCH --job-name=bc-diffs
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=1
#SBATCH --mem=32G
#SBATCH --time=02:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/diffs-%j.log
# usage: sbatch diffs.sbatch <spec file: one line per case "ontology reasoner1 reasoner2 ...">
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
while read -r line; do [ -n "$line" ] && /usr/bin/python3.9 $R/harness/diff_answers.py $R $line --examples 8; done < "$1"
echo DIFFS-DONE
