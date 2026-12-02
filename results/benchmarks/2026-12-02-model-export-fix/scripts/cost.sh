#!/bin/bash
# cost.sh : export time with and without the check on the generated suite
: "${BASE:?km before the fix}" "${NEW:?km after}" "${GEN:?dir of the generated .ofn inputs}" "${OUT:?}"; M=$OUT; G=$GEN
mkdir -p $M/cost; export TMPDIR=${TMPDIR:-$M}
printf 'input\tbase_s\tbase_status\tnew_s\tnew_status\n'
for o in $G/*.ofn; do n=$(basename $o .ofn)
  s=$(date +%s.%N); timeout 600 $BASE classify --lines --export-model $M/cost/$n.base.jsonl $o > /dev/null 2> $M/cost/$n.base.err; e=$(date +%s.%N)
  b=$(echo "$e - $s" | bc)
  s=$(date +%s.%N); timeout 600 $NEW classify --lines --export-model $M/cost/$n.new.jsonl $o > /dev/null 2> $M/cost/$n.new.err; rc=$?; e=$(date +%s.%N)
  v=$(echo "$e - $s" | bc)
  printf '%s\t%.2f\t%s\t%.2f\t%s\n' $n $b "$(grep -h 'model export' $M/cost/$n.base.err | tail -1 | cut -c1-80)" $v "rc=$rc $(grep -h 'model export' $M/cost/$n.new.err | tail -1 | cut -c1-200)"
done
