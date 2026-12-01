#!/bin/bash
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s52
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/js
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
C=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/s50_coverage/dtcheck2.py
while read o rest; do
  j=$TMPDIR/js/$o.json
  (ulimit -v 20000000; KM_DATA_ASSERTION_AS_CLASS=1 timeout 600 $K ofn $F/$o.owl > $j 2>/dev/null)
  r=$(python3 -I $C < $j 2>&1 | tail -1); r0=$(python3 -I $S/dt0check.py < $j 2>&1 | tail -1)
  echo "$o $r | $r0"; rm -f $j
done < $1
echo DT2_DONE
