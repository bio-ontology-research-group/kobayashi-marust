#!/bin/bash
# usage: corpus_run.sh LISTFILE : KM --route nominals (CB-only nominal mode) and default vs HermiT
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s55
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/cr
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
Dd=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
J=/usr/lib/jvm/java-21-openjdk-amd64/bin/java
CP="/mnt/data2/workspaces/leechuck/software/kobayashi-marust/oracle:/home/leechuck/minimize/hermit_cp/*"
R="systemd-run --user --scope -q -p MemoryMax=12G"
run_one() { read sz o v <<< "$1";
  f=$F/$o.owl; w=$TMPDIR/cr/$o; mkdir -p $w
  t0=$(date +%s.%N); $R timeout 300 $J -Xmx8g -cp "$CP" Oracle $f > $w/h.json 2>/dev/null; eh=$?; th=$(echo "$(date +%s.%N)-$t0"|bc)
  for route in nominals default; do
    if [ $route = default ]; then a=""; else a="--route $route"; fi
    t0=$(date +%s.%N); KM_TIMING=1 $R timeout 300 $K classify $a --lines $f > $w/k_$route.txt 2> $w/e_$route.txt; ek=$?; tk=$(echo "$(date +%s.%N)-$t0"|bc)
    if [ $eh -ne 0 ]; then vv="HERMIT_FAIL($eh)"; elif [ $ek -ne 0 ]; then vv="KM_FAIL($ek)"; else vv=$(python3 -I $Dd/vs_hermit.py $w/k_$route.txt $w/h.json 2>&1 | tr '\n' ' '); fi
    wk=$(grep -o 'route=[a-z_0-9]*\|answered by [a-z_]*\|winner[^;]*' $w/e_$route.txt | sort -u | tr '\n' ';' | cut -c1-150)
    echo "$o $v $route sz=$sz: $vv | km=${tk}s hermit=${th}s | $(grep -E '^(CONSISTENT|DROPPED)' $w/k_$route.txt | tr '\n' ' ') | $wk"
  done
}
export -f run_one; export S K Dd F J CP R TMPDIR
cat $1 | xargs -P 5 -I{} bash -c "run_one \"{}\""
echo CORPUS_DONE
