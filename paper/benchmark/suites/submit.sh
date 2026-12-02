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
#   bash $R/src/suites/submit.sh agg <suite> [name]    # tables + per-input CSV into $R/report/<name, default suite>
#   bash $R/src/suites/submit.sh rerun-1.9.0           # KM 1.9.0 rows of the random, plugin and justification suites + tables
#   bash $R/src/suites/submit.sh rerun 1.9.1      # same KM rows for another version
#   bash $R/src/suites/submit.sh rerun-1.9.0-fix       # KM 1.9.0 with the nominal fix: random (CLI, plugin), ORE pool CLI,
#                                                      # incremental KM rows (CLI session, plugin, CLI fresh) + tables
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
  rerun-1.9.0)
    # KM 1.9.0 rows only (docs/RELEASE-1.9.0.md): build + register, then the random suite (CLI, plugin),
    # the plugin on the 1,708 ORE inputs (and the CLI there, for the plugin/CLI ratio of one build),
    # the justification queries (CLI, CLI --max-axioms 4096, plugin), then the four aggregations.
    b=$(sbatch --parsable $D $S/build-1.9.0.sbatch)
    n=$(( ($(wc -l < $R/random-root/inputs/manifest.tsv) - 1 + 15) / 16 ))
    ids=""
    for r in km-1.9.0 km-owlapi-1.9.0; do
      ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-random-$r --array=0-$((n-1)) $S/run_bench.sbatch random-root $r)"
      ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-cls-$r --array=0-106%60 $S/run_bench.sbatch cls-root $r)"
    done
    m=$(ls -d $R/justifications/queries/*/ | while read d; do [ -f $d/queries.tsv ] && echo; done | wc -l)
    ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-justifications-1.9.0 --array=0-$((m-1))%150 \
      $S/suite.sbatch run_explain.py 3 --configs km-1.9.0,km-1.9.0-maxax,km-owlapi-1.9.0)"
    echo "build $b runs ${ids#:}"
    for s in random classification-owlapi justifications; do
      sbatch --parsable --dependency=afterany${ids} --job-name=bs-agg-$s-1.9.0 $S/aggregate.sbatch $s $s-1.9.0
    done ;;
  rerun-1.9.0-fix|rerun)
    # needs $R/src/km-$V.tgz (`git archive HEAD engine protege`) and km-$V.commit
    # `rerun-1.9.0-fix` reruns 1.9.0-fix; `rerun 1.9.1` reruns the given version
    V=${2:-1.9.0-fix}
    b=$(sbatch --parsable $D --job-name=bs-build-$V $S/build-1.9.0.sbatch $V)
    n=$(( ($(wc -l < $R/random-root/inputs/manifest.tsv) - 1 + 15) / 16 ))
    ids=""
    for r in km-$V km-owlapi-$V; do
      ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-random-$r --array=0-$((n-1)) $S/run_bench.sbatch random-root $r)"
    done
    ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-cls-km-$V --array=0-106%60 $S/run_bench.sbatch cls-root km-$V)"
    u=$(( $(ls $R/updates/prep | wc -l) * 3 ))
    ids="$ids:$(sbatch --parsable --dependency=afterok:$b --job-name=bs-updates-$V --array=0-$(( (u-1) / 2 ))%150 \
      $S/suite.sbatch run_updates.py 2 --configs km-$V,km-owlapi-$V,km-$V:fresh)"
    echo "build $b runs ${ids#:}"
    for s in random classification-owlapi updates; do
      sbatch --parsable --dependency=afterany${ids} --job-name=bs-agg-$s-$V $S/aggregate.sbatch $s $s-$V
    done ;;
  agg) sbatch --parsable $D --job-name=bs-agg-$2 $S/aggregate.sbatch $2 ${3:-$2} ;;
esac
