#!/bin/bash
# usage: cbrun.sh LIST : KM --route nominals (CB only) vs HermiT, 180 s limits, 2 at a time
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s52
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/cb
export K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
export Dd=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential
export F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
export J=/usr/lib/jvm/java-21-openjdk-amd64/bin/java
export CP="/mnt/data2/workspaces/leechuck/software/kobayashi-marust/oracle:/home/leechuck/minimize/hermit_cp/*"
one() {
  o=$1; v=$2; f=$F/$o.owl; w=$TMPDIR/cb/$o; mkdir -p $w
  R="systemd-run --user --scope -q -p MemoryMax=12G"
  [ -s $w/h.json ] || $R timeout 180 $J -Xmx8g -cp "$CP" Oracle $f > $w/h.json 2>/dev/null; eh=$?
  t0=$(date +%s); KM_THREADS=2 RAYON_NUM_THREADS=2 $R timeout 180 $K classify --route nominals --lines $f > $w/k.txt 2> $w/e.txt; ek=$?; tk=$(( $(date +%s)-t0 ))
  if [ ! -s $w/h.json ]; then vv="HERMIT_FAIL"; elif [ $ek -ne 0 ]; then vv="KM_FAIL($ek)"; else vv=$(python3 -I $Dd/vs_hermit.py $w/k.txt $w/h.json 2>&1 | tr '\n' ' ' | cut -c1-200); fi
  echo "$o $v: $vv | km=${tk}s | $(grep -E '^(CONSISTENT|DROPPED)' $w/k.txt | tr '\n' ' ') $(grep -c WARNING $w/e.txt)"
}
export -f one
cat $1 | xargs -P 2 -L1 bash -c 'one $0 $1'
echo CB_DONE
