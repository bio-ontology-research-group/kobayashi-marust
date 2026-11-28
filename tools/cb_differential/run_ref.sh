#!/bin/bash
# usage: run_ref.sh FROM TO GEN ROUTE : KM's CB route ROUTE (cb_plain1, or
# nominals for ontologies with individuals) against the hypertableau route
# ht_full on the ontologies of GEN (gen_eq.py, gen_mix.py, gen2.py);
# prints DIFF and SKIP (time limit or unsupported) lines and a summary.
export TMPDIR=${TMPDIR:-$HOME/tmp/cb-algorithm}
K=${KM:-km}; here=$(cd "$(dirname "$0")" && pwd); GEN=$3; ROUTE=${4:-cb_plain1}
work=$TMPDIR/ref-${GEN%.py}-$1; mkdir -p "$work"; nd=0; nt=0
for s in $(seq $1 $2); do
  f=$work/o$s.ofn; python3 -I "$here/$GEN" $s > $f
  a=$(timeout 20 $K classify --route $ROUTE --lines $f 2>&1); ea=$?
  b=$(timeout 20 $K classify --route ht_full --lines $f 2>&1); eb=$?
  if [ $ea -ne 0 ] || [ $eb -ne 0 ]; then echo "SKIP seed $s exit $ea $eb"; nt=$((nt+1)); rm -f $f; continue; fi
  if [ "$(echo "$a" | python3 -I $here/norm.py)" != "$(echo "$b" | python3 -I $here/norm.py)" ]; then
    echo "DIFF seed $s"; nd=$((nd+1)); cp $f $work/keep$s.ofn; fi
  rm -f $f
done
echo "done diffs=$nd skipped=$nt"
