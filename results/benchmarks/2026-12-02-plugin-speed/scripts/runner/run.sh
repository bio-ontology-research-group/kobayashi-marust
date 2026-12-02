#!/bin/bash
# usage: run.sh <jar> <km> <ontology> <outdir> [extra]
S=/mnt/data1/leechuck/km-work/plugin-speed
export TMPDIR=$S/tmp
mkdir -p "$4"
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do [ "$v" = KM_PLUGIN_TIMING ] || unset $v; done
export OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 KM_THREADS=1 KM_ROUTE=auto KM_BIN=$2
timeout 600 taskset -c ${CORE:-7} java -Xms256m -Xmx16g -XX:ActiveProcessorCount=1 -Djava.io.tmpdir=$S/tmp \
  -cp "$S/runner/classes:$1:$S/lib6/*" org.kmbenchmark.PhaseRunner \
  org.bioontology.kobayashimarust.protege.KMReasonerFactory "$3" "$4" $5
