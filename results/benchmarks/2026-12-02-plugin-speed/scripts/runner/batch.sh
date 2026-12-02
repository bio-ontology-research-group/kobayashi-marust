#!/bin/bash
# usage: batch.sh <label> <jar> <km> core0 ids...   runs each id on its own core, in parallel, KM_PLUGIN_TIMING on
S=/mnt/data1/leechuck/km-work/plugin-speed; F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
label=$1 jar=$2 km=$3 core=$4; shift 4
mkdir -p $S/out/$label
for i in "$@"; do
  ( CORE=$core KM_PLUGIN_TIMING=1 $S/run.sh $jar $km $F/ore_ont_$i.owl $S/out/$label/$i > $S/out/$label/$i.tsv 2> $S/out/$label/$i.err ) &
  core=$((core+1))
done
wait
cat $S/out/$label/*.tsv > $S/out/$label/all.tsv
