#!/bin/bash
# usage: kmrun.sh LIST : KM --route nominals (CB only), 180 s, records answer or refusal reason
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s52
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/km
export K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
export F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
one() {
  o=$1; v=$2; w=$TMPDIR/km/$o
  t0=$(date +%s); KM_TIMING=1 KM_THREADS=2 RAYON_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=12G timeout 180 $K classify --route nominals --lines $F/$o.owl > $w.out 2> $w.err; ek=$?; tk=$(( $(date +%s)-t0 ))
  echo "$o $v rc=$ek t=${tk}s | $(head -1 $w.out | cut -c1-70) | $(grep -iE 'truncat|budget|cap|exhaust|refus|incomplete|WARNING' $w.err | cut -c1-120 | sort -u | head -3 | tr '\n' ';')"
}
export -f one
cat $1 | xargs -P 2 -L1 bash -c 'one $0 $1'
echo KM_DONE
