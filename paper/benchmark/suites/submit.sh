#!/bin/bash
# One command per suite (run on the Ibex login node from R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
# after rsync of this directory to $R/src/suites and of the inputs, see the suite README):
#   bash $R/src/suites/submit.sh build                 # tools, KM Protégé-6 plugin jars, Openllet incremental runner
#   bash $R/src/suites/submit.sh prep                  # untimed: random-input signatures/OWL-XML/profiles, update revisions, explanation queries
#   bash $R/src/suites/submit.sh inventory             # (Slurm job) writes inventory-suites.json and the run_bench roots
#   bash $R/src/suites/submit.sh random                # random-ontology suite: every reasoner + KM CLI + KM Protégé plugin
#   bash $R/src/suites/submit.sh updates               # incremental suite
#   bash $R/src/suites/submit.sh justifications        # justification suite
#   bash $R/src/suites/submit.sh classification-owlapi # KM Protégé plugin on the competitor run's 1,708 ORE inputs
#   bash $R/src/suites/submit.sh agg <suite>           # tables + per-input CSV into $R/report/<suite>
# Each prints the Slurm job ids. DEP=<jobid> makes the submissions wait for that job.
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201; S=$R/src/suites/sbatch
D=${DEP:+--dependency=afterok:$DEP}
cd $R
case "$1" in
  build) sbatch --parsable $D $S/build.sbatch ;;
  prep)
    sbatch --parsable $D --job-name=bs-prep-random --array=0-15 $S/prep.sbatch random 16
    sbatch --parsable $D --job-name=bs-prep-updates --array=0-19 $S/prep.sbatch updates 20
    sbatch --parsable $D --job-name=bs-prep-queries --array=0-39 $S/prep.sbatch queries 40 ;;
  inventory)
    sbatch --parsable $D --job-name=bs-inventory --wrap "/usr/bin/python3.9 $R/src/suites/prep.py manifest $R && /usr/bin/python3.9 $R/src/suites/mk_inventory_suites.py" \
      --partition=batch --account=pi-hohndor --mem=8G --time=00:30:00 --output=$R/logs/%x-%j.log ;;
  random)
    n=$(( ($(wc -l < $R/random-root/inputs/manifest.tsv) - 1 + 15) / 16 ))
    for r in km-head km-1.7.0 km-owlapi-head km-owlapi-1.7.0 hermit openllet jfact factpp konclude konclude-head oxidowl rustdl sequoia elk whelk; do
      sbatch --parsable $D --job-name=bs-random-$r --array=0-$((n-1)) $S/run_bench.sbatch random-root $r
    done ;;
  classification-owlapi)
    for r in km-owlapi-head km-owlapi-1.7.0; do
      sbatch --parsable $D --job-name=bs-cls-$r --array=0-106%60 $S/run_bench.sbatch cls-root $r
    done ;;
  updates)
    n=$(( $(ls $R/updates/prep | wc -l) * 14 ))
    sbatch --parsable $D --job-name=bs-updates --array=0-$(( (n-1) / 2 ))%150 $S/suite.sbatch run_updates.py 2 ;;
  justifications)
    n=$(( $(ls -d $R/justifications/queries/*/ | while read d; do [ -f $d/queries.tsv ] && echo; done | wc -l) * 9 ))
    sbatch --parsable $D --job-name=bs-justifications --array=0-$(( (n-1) / 9 ))%150 $S/suite.sbatch run_explain.py 9 ;;
  agg) sbatch --parsable $D --job-name=bs-agg-$2 $S/aggregate.sbatch $2 ;;
esac
