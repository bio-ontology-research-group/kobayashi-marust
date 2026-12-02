#!/bin/bash
#SBATCH --job-name=bs-ab-1.9.0
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --exclude=cn603-25-l
#SBATCH --cpus-per-task=1
#SBATCH --mem=24G
#SBATCH --time=10:00:00
#SBATCH --export=NONE
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%j.log
# Paired timing check of the 1.9.0 rerun: the release-merge head and 1.9.0 builds alternated on one node,
# two repetitions, on the inputs whose times moved most between the two (separately scheduled) array runs.
# Same environment and limits as run_bench.py (one core, 300 s here). Output: TSV on stdout.
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201; C=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
F=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
export TMPDIR=$R/tmp/ab-$SLURM_JOB_ID; mkdir -p $TMPDIR; cd $TMPDIR
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
export OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 KM_THREADS=1 KM_ROUTE=auto
FLAGS="KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_JSON_GRAPH_EDGES=1"
declare -A KM=([head]=$C/bin/km-head/km [1.9.0]=$R/bin/km-1.9.0/km)
declare -A CP=([head]="$R/java/tools5:$(ls $R/java/km-owlapi-head/*.jar):$R/java/km-owlapi-head/lib/*" [1.9.0]="$R/java/tools5:$(ls $R/java/km-owlapi-1.9.0/*.jar):$R/java/km-owlapi-1.9.0/lib/*")
cli_inputs="$R/random/files/scaled-shiq-25000-4.ofn $R/random/files/scaled-alchi-25000-3.ofn $R/random/files/scaled-alchi-25000-4.ofn $R/random/files/scaled-horn-25000-4.ofn $F/ore_ont_9027.owl $F/ore_ont_12451.owl"
plugin_inputs="$F/ore_ont_8480.owl $F/ore_ont_1886.owl $F/ore_ont_11085.owl $F/ore_ont_13229.owl $F/ore_ont_8486.owl $F/ore_ont_12898.owl $F/ore_ont_1123.owl"
echo -e "rep\tkind\tinput\tbuild\texit\twall_s"
t() { local s=$(date +%s.%N); timeout 300 "$@" > out 2> err; local e=$?; echo "$e $(echo "$(date +%s.%N) - $s" | bc)"; }
for rep in 1 2; do
  order="head 1.9.0"; [ $rep = 2 ] && order="1.9.0 head"
  for f in $cli_inputs; do for b in $order; do
    read e w < <(t env $FLAGS ${KM[$b]} classify $f); echo -e "$rep\tcli\t$(basename $f)\t$b\t$e\t$w"
  done; done
  for f in $plugin_inputs; do for b in $order; do
    read e w < <(t env KM_BIN=${KM[$b]} KM_PLUGIN_TIMING=1 /usr/bin/java -Xms256m -Xmx16g -XX:ActiveProcessorCount=1 -cp "${CP[$b]}" \
      org.kmbenchmark.FullIriClassifier org.bioontology.kobayashimarust.protege.KMReasonerFactory $f $TMPDIR/cls.tsv)
    echo -e "$rep\tplugin\t$(basename $f)\t$b\t$e\t$w"; grep KM_PLUGIN_TIMING err | tr '\n' ' ' | sed "s/^/#   /"; echo
  done; done
done
rm -rf $TMPDIR; echo AB-DONE
