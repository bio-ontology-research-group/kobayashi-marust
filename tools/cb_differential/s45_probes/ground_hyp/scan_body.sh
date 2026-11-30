#!/bin/bash
# forty-fifth session: single-thread dumps of every merge input with the new `== sig` line,
# then the model port on the body-free clauses (NOBODY=1, KM's real order, owner-major ids)
T=/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/s45_probes/ground_hyp
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s45
I=/mnt/data1/leechuck/km-work/cb-algorithm-scratch
cd $S; mkdir -p scan ptmp; cp $T/wrapS.sh $S/wrapS.sh
for f in $I/s42/rnd/g*.ofn $I/s42/rnd2/g*.ofn $I/s43/sk/*.ofn $I/s43/mp/*.ofn; do
  b=$(echo $f | sed 's#.*/\([^/]*\)/\([^/]*\)\.ofn#\1_\2#')
  $T/dumpS.sh /mnt/data1/leechuck/km-work/km-s45 $f scan/$b > /dev/null 2>&1
  e=$(ls scan/$b/eng.*.err 2>/dev/null | head -1)
  if [ -n "$e" ]; then NOBODY=1 OWNER=1 timeout 300 python3 $T/gmodel2.py $e | grep "^==\|FALSE\|NONREP\|OTHER-REP"; else echo "== $b no-dump $(tail -1 scan/$b/out)"; fi
done
echo SCAN_DONE
