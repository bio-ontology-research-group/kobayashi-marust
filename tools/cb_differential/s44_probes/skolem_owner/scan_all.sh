#!/bin/bash
# new-engine single-thread dumps of every merge input, then the model port (owner-major)
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s44
cd $S; mkdir -p scan
for f in ../s42/rnd/g*.ofn ../s42/rnd2/g*.ofn ../s43/sk/*.ofn ../s43/mp/*.ofn; do
  b=$(echo $f | sed 's#.*/\([^/]*\)/\([^/]*\)\.ofn#\1_\2#')
  ./dumpS.sh /mnt/data1/leechuck/km-work/km-s44 $f scan/$b > /dev/null 2>&1
  e=$(ls scan/$b/eng.*.err 2>/dev/null | head -1)
  if [ -n "$e" ]; then OWNER=1 timeout 300 python3 gmodel.py $e | grep "^==\|FALSE\|NONREP"; else echo "== $b no-dump $(tail -1 scan/$b/out)"; fi
done
echo SCAN_DONE
