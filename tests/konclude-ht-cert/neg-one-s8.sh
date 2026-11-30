#!/bin/bash
# run.sh CHK ONT -- checker on the certificates in s8/ONT, log in s8/ONT/CHK.out
D=/mnt/data1/leechuck/km-work/konclude-refine-g40; C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
k=$1; b=$2; W=$D/s8/$b; o=${b%-d}
s=$(date +%s.%N)
taskset -c 36-47 timeout ${TO:-600} $D/$k $C/$o.owl $W/none.jsonl $W/cert.json @$W/files.txt 2>&1 | while IFS= read -r l; do echo "$(date +%s) $l"; done > $W/$k.out; rc=${PIPESTATUS[0]}
echo "rc=$rc t=$(echo "$(date +%s.%N) - $s" | bc)" >> $W/$k.out
echo -e "$b\t$k\t$rc\t$(tail -1 $W/$k.out)\t$(head -1 $W/$k.out | cut -c1-150)"
