#!/bin/bash
# usage: run2.sh FROM TO [GEN]
# For each seed: the default answer of route cb_plain1 against each Succ
# departure switched off, and the KM_CHECK_SUCC_COVER check of the generalised
# Succ condition (lean/ContextCalculus/CBAlg/Basic.lean `SuccCov`) on the
# default run.  Prints DIFF, COVERFAIL and NOCHECK (timeout or no engine run) lines, then a summary.
export TMPDIR=$HOME/tmp/cb-algorithm
KM=${KM:-km}
GEN=${3:-gen2.py}
WRAP=${WRAP:?set WRAP to an engine wrapper: exec km engine "\$@" 2> >(tee -a "\$KM_COVER_LOG" >\&2)}
here=$(cd "$(dirname "$0")" && pwd)
work=$TMPDIR/diff2-${GEN%.py}; mkdir -p "$work"
nobl=0; nfail=0
for s in $(seq $1 $2); do
  f=$work/o$s.ofn
  python3 -I "$here/$GEN" $s > $f
  # the engine runs as a worker whose stderr km swallows; WRAP (an engine
  # worker that copies stderr to $KM_COVER_LOG) makes the check visible
  a=$(KM_COVER_LOG=$work/e$s KM_ENGINE=$WRAP KM_CHECK_SUCC_COVER=1 timeout 20 $KM classify --route cb_plain1 --lines $f 2>/dev/null | python3 -I "$here/norm.py" | md5sum)
  touch $work/e$s
  if grep -q "SUCC_COVER_FAIL" $work/e$s; then echo "COVERFAIL seed $s"; nfail=$((nfail+1)); cp $f $work/keep$s.ofn; cp $work/e$s $work/keep$s.err; fi
  if ! grep -q "SUCC_COVER " $work/e$s; then echo "NOCHECK seed $s"; fi
  o=$(grep -o "obligations=[0-9]*" $work/e$s | head -1 | cut -d= -f2); nobl=$((nobl+${o:-0}))
  for flag in KM_NO_TRIGSKIP=1 KM_NO_CLASS_SUBSUMPTION=1 KM_RSUCC=1 "KM_NO_TRIGSKIP=1 KM_NO_CLASS_SUBSUMPTION=1 KM_RSUCC=1"; do
    b=$(env $flag timeout 20 $KM classify --route cb_plain1 --lines $f 2>/dev/null | python3 -I "$here/norm.py" | md5sum)
    [ "$a" != "$b" ] && { echo "DIFF seed $s flag $flag"; cp $f $work/keep$s.ofn; }
  done
  rm -f $f $work/e$s
done
echo "done obligations=$nobl coverfail_seeds=$nfail"
