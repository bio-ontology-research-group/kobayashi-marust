#!/bin/bash
# probes.sh KM OUT: each probe on the default route and --route elc, one line each
KM=$1; OUT=$2; W=/mnt/data1/leechuck/km-work/wt/el-algorithm
export TMPDIR=$HOME/tmp/el-refine
: > $OUT
for f in $W/docs/el-probes-c10/*.ofn $W/tools/cb_differential/el_probes/a3.ofn $W/tools/cb_differential/el_probes/b6.ofn $W/tools/cb_differential/chain_probes/*.ofn; do
  b=$(basename $f)
  r=$(timeout 60 taskset -c 12-23 $KM classify $f 2>/dev/null | python3 -c 'import sys,json
t=sys.stdin.read()
try:
  d=json.loads(t); print(json.dumps({k:d.get(k) for k in ("consistent","subsumptions","unsatisfiable","dropped")}))
except Exception: print(t.strip()[:200])')
  echo "$b [default] $r" >> $OUT
  r=$(timeout 60 taskset -c 12-23 $KM classify --route elc $f 2>&1 >/dev/null | tail -1 | cut -c1-200)
  o=$(timeout 60 taskset -c 12-23 $KM classify --route elc $f 2>/dev/null | python3 -c 'import sys,json
t=sys.stdin.read()
try:
  d=json.loads(t); print(json.dumps({k:d.get(k) for k in ("consistent","subsumptions","unsatisfiable","dropped")}))
except Exception: print("")')
  echo "$b [--route elc] ${o:-$r}" >> $OUT
done
