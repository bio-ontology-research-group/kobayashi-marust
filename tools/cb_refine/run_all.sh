#!/bin/bash
# For each corpus ontology: keep the CB worker input, run the worker plain
# and with the insertion history and snapshot, then the CBAlg checker.
# usage: run_all.sh KM_BINARY CHECKER OUTDIR [LIST] [CHECK_TIMEOUT_S]
KM=$1; E=$2; OUT=$3; LIST=${4:-$(dirname $0)/corpus.txt}; TO=${5:-900}
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
mkdir -p $OUT
for o in $(cat $LIST); do
  d=$OUT/${o%.owl}; mkdir -p $d
  if [ ! -f $d/keep/clauses.json ]; then
    KM_KEEP_CLAUSES=$d/keep timeout 300 $KM classify $C/$o > $d/classify.json 2> $d/classify.err
  fi
  [ -f $d/keep/clauses.json ] || { echo "${o%.owl} no CB worker input"; continue; }
  timeout 300 $KM engine < $d/keep/clauses.json > $d/engine-plain.json 2> $d/engine-plain.err
  /usr/bin/time -f "%e %M" -o $d/hist.time env KM_CB_HISTORY=1 KM_CB_LIVE_STATE=$d/hsnap.json timeout 300 $KM engine < $d/keep/clauses.json > $d/hengine.json 2> $d/hengine.err
  same=$(cmp -s $d/hengine.json $d/engine-plain.json && echo same || echo DIFF)
  /usr/bin/time -f "%e %M" -o $d/check.time timeout $TO $E $d/hsnap.json $d/hengine.json > $d/check.out 2>&1
  echo "${o%.owl} out=$same eng=$(cut -d' ' -f1 $d/hist.time)s chk=$(cut -d' ' -f1 $d/check.time)s $(head -3 $d/check.out | tr '\n' ' ' | cut -c1-260)"
done
