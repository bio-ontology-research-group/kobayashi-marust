#!/bin/bash
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s51
export TMPDIR=$S/ptmp
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
C=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/s50_coverage/dtcheck2.py
while read o; do
  r=$( (ulimit -v 20000000; KM_DATA_ASSERTION_AS_CLASS=1 KM_NOMINALS=1 timeout 600 $K ofn $F/$o.owl 2>/dev/null) | python3 -I $C 2>&1 | tail -1)
  echo "$o $r"
done < $1
echo DT2_DONE
