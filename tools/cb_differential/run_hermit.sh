#!/bin/bash
# usage: run_hermit.sh FROM TO GEN : KM's default route against HermiT
# (oracle/Oracle.java compiled into $ORACLE_CP's first entry) on GEN's
# ontologies; prints DIFF/DROP/SKIP lines and a summary.
export TMPDIR=${TMPDIR:-$HOME/tmp/frontend-automata}
K=${KM:-km}; here=$(cd "$(dirname "$0")" && pwd); GEN=$3
J=${JAVA:-/usr/lib/jvm/java-21-openjdk-amd64/bin/java}
work=$TMPDIR/hermit-${GEN%.py}-$1; mkdir -p "$work"; nd=0; nt=0; ndrop=0
for s in $(seq $1 $2); do
  f=$work/o$s.ofn; python3 -I "$here/$GEN" $s > $f
  timeout 60 $K classify --lines $f > $work/k$s 2>&1; ea=$?
  timeout 120 $J -cp "$ORACLE_CP" Oracle $f > $work/h$s 2>/dev/null; eb=$?
  if [ $ea -ne 0 ] || [ $eb -ne 0 ]; then echo "SKIP seed $s exit $ea $eb"; nt=$((nt+1)); rm -f $f; continue; fi
  if grep -q "^DROPPED [1-9]" $work/k$s; then echo "DROP seed $s $(grep DROPPED $work/k$s)"; ndrop=$((ndrop+1)); fi
  v=$(python3 -I $here/vs_hermit.py $work/k$s $work/h$s)
  if [ "$v" != SAME ]; then echo "DIFF seed $s $v"; nd=$((nd+1)); cp $f $work/keep$s.ofn; else rm -f $f; fi
  rm -f $work/k$s $work/h$s
done
echo "done diffs=$nd dropped=$ndrop skipped=$nt"
