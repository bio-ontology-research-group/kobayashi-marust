#!/bin/bash
# km classify with two binaries on the corpus list: wall time (best of 3) and output identity.
# usage: speed.sh KM_A KM_B [LIST]
A=$1; B=$2; LIST=${3:-$(dirname $0)/corpus.txt}
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
T=${TMPDIR:-$HOME/tmp}/cb-refine/speed; mkdir -p $T
for o in $(cat $LIST); do
  best() { local km=$1 out=$2 b=999; for r in 1 2 3; do s=$(date +%s.%N); timeout 300 $km classify $C/$o > $out 2>/dev/null; t=$(echo "$(date +%s.%N) - $s" | bc); b=$(echo "if ($t < $b) $t else $b" | bc); done; echo $b; }
  ta=$(best $A $T/a.json); tb=$(best $B $T/b.json)
  cmp -s $T/a.json $T/b.json && same=same || same=DIFF
  printf "%s %.3f %.3f %s\n" $o $ta $tb $same
done
