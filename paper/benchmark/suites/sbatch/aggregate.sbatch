#!/bin/bash
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=1
#SBATCH --mem=16G
#SBATCH --time=01:00:00
#SBATCH --partition=debug
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%j.log
# usage: sbatch --job-name=bs-agg-<suite> aggregate.sbatch <random|updates|justifications|classification-owlapi>  (untimed)
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201; S=$R/src/suites; P=/usr/bin/python3.9
case "$1" in
  random)
    cat $R/random/prep/*/profile.stdout > $R/random/profiles.tsv
    $P $S/agg_random.py $R/random-root/out $R/random-root/inputs/manifest.tsv $R/random/profiles.tsv $R/report/random $R/random/inputs.tsv ;;
  updates) $P $S/agg_updates.py $R $R/report/updates ;;
  justifications) $P $S/agg_explain.py $R $R/report/justifications ;;
  classification-owlapi)
    # KM Protégé-plugin records next to the competitor run's records (read-only links), one aggregation
    C=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201; mkdir -p $R/cls-records
    for d in $C/out/*/; do ln -sfn $d $R/cls-records/$(basename $d); done
    for d in $R/cls-root/out/*/; do ln -sfn $d $R/cls-records/$(basename $d); done
    P2=$C/profiles/all.tsv; [ -f $P2 ] || { cat $C/profiles/[0-9]*.tsv > $R/cls-profiles.tsv; P2=$R/cls-profiles.tsv; }
    $P $S/agg_random.py $R/cls-records $C/inputs/manifest.tsv $P2 $R/report/classification-owlapi ;;
esac
echo AGG-DONE
