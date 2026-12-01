#!/bin/bash
# default KM run with KM_TIMING on each declined/open input; records the route and the arm that answered
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s51
export TMPDIR=$S/ptmp; mkdir -p $TMPDIR/eng
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
one() {
  o=$1; w=$TMPDIR/eng/$o
  KM_TIMING=1 systemd-run --user --scope -q -p MemoryMax=12G timeout 180 $K classify --lines $F/$o.owl > $w.out 2> $w.err
  echo "$o rc=$? $(grep -o 'route=[a-z_0-9]*' $w.err | sort -u | tr '\n' ' ') | $(grep -iE 'accepted|answered|winner|fallback|defer|cb ' $w.err | sed 's/KM_TIMING //' | cut -c1-80 | sort -u | head -4 | tr '\n' ';')"
  rm -f $w.out
}
export -f one; export K F TMPDIR
cat dec_open.txt | xargs -P 2 -I{} bash -c 'one {}' > eng.log 2>&1
echo ENG_DONE >> eng.log
