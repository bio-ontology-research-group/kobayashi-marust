#!/bin/bash
# usage: run.sh files... : KM --route nominals and default vs HermiT
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s52
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/pr
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
Dd=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential
J=/usr/lib/jvm/java-21-openjdk-amd64/bin/java
CP="/mnt/data2/workspaces/leechuck/software/kobayashi-marust/oracle:/home/leechuck/minimize/hermit_cp/*"
for f in "$@"; do
  o=$(basename $f .ofn); w=$TMPDIR/pr/$o; mkdir -p $w
  timeout 120 $J -Xmx4g -cp "$CP" Oracle $f > $w/h.json 2>/dev/null; eh=$?
  for route in nominals default; do
    if [ $route = default ]; then a=""; else a="--route $route"; fi
    timeout 120 $K classify $a --lines $f > $w/k_$route.txt 2> $w/e_$route.txt; ek=$?
    if [ $eh -ne 0 ]; then vv="HERMIT_FAIL($eh)"; elif [ $ek -ne 0 ]; then vv="KM_FAIL($ek)"; else vv=$(python3 -I $Dd/vs_hermit.py $w/k_$route.txt $w/h.json 2>&1 | tr '\n' ' '); fi
    echo "$o $route: $vv | $(grep -E '^(CONSISTENT|DROPPED|INCONSISTENT)' $w/k_$route.txt | tr '\n' ' ')"
  done
done
