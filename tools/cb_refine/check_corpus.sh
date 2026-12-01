#!/bin/bash
# Rerun the CB worker with the insertion history on the kept inputs of
# snapshots.sh and run the CBAlg checker on each snapshot.
# usage: check_corpus.sh KM_BINARY SNAPDIR CHECKER
KM=$1; OUT=$2; E=$3
for d in $OUT/ore_ont_*; do
  [ -f $d/keep/clauses.json ] || continue
  /usr/bin/time -f "%e %M" -o $d/hist.time env KM_CB_HISTORY=1 KM_CB_LIVE_STATE=$d/hsnap.json timeout 300 $KM engine < $d/keep/clauses.json > $d/hengine.json 2> $d/hengine.err
  same=$(cmp -s $d/hengine.json $d/engine-plain.json && echo same || echo DIFF)
  r=$(timeout 900 $E $d/hsnap.json $d/hengine.json 2>&1 | head -4 | tr '\n' ' ' | cut -c1-300)
  echo "$(basename $d) out=$same t=$(cut -d' ' -f1 $d/hist.time) $r"
done
