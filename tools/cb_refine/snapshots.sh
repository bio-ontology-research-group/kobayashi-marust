#!/bin/bash
# For each corpus ontology: keep the CB worker input (KM_KEEP_CLAUSES), rerun
# the worker alone with KM_CB_LIVE_STATE, and run the closure prototype.
# usage: snapshots.sh KM_BINARY OUTDIR [LIST]
KM=$1; OUT=$2; LIST=${3:-$(dirname $0)/corpus.txt}
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
mkdir -p $OUT
for o in $(cat $LIST); do
  d=$OUT/${o%.owl}; rm -rf $d; mkdir -p $d
  KM_KEEP_CLAUSES=$d/keep timeout 300 $KM classify $C/$o > $d/classify.json 2> $d/classify.err
  echo "classify rc=$?" > $d/status
  if [ -f $d/keep/clauses.json ]; then
    /usr/bin/time -f "%e %M" -o $d/engine.time env KM_CB_LIVE_STATE=$d/snap.json timeout 300 $KM engine < $d/keep/clauses.json > $d/engine.json 2> $d/engine.err
    echo "engine rc=$?" >> $d/status
    [ -f $d/snap.json ] && timeout 600 python3 $(dirname $0)/closure_proto.py $d/snap.json > $d/proto.txt 2>&1
  fi
  echo "$o $(tr '\n' ' ' < $d/status) $(cat $d/engine.time 2>/dev/null) $(tail -1 $d/proto.txt 2>/dev/null)"
done
