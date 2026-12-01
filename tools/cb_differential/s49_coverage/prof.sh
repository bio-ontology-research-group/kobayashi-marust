#!/bin/bash
# usage: prof.sh JSONLIST OUT : km profile for each ontology, route and matched rules
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
K=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
export TMPDIR=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s49/ptmp; mkdir -p $TMPDIR
for o in $(python3 -c "import json,sys;print(' '.join(json.load(open(sys.argv[1]))))" $1); do
  r=$(systemd-run --user --scope -q -p MemoryMax=16G timeout 300 $K profile $F/$o.owl 2>/dev/null | python3 -c "import json,sys
try:
  d=json.load(sys.stdin); print(d.get('selected_route'), ','.join(d.get('matched_rules',[])))
except Exception as e: print('FAIL')")
  echo "$o $r"
done > $2
echo PROF_DONE >> $2
