#!/bin/bash
cd /mnt/data1/leechuck/km-work/cb-algorithm-scratch/s43
for f in sk/u_g*.ofn; do b=$(basename $f .ofn); [ -f sk/d_$b.err.out ] && continue; bash dump12.sh $f sk/d_$b.err; done
python3 -I ufscan.py sk/d_u_g*.err > skscan_u.txt
echo SKRUN_DONE $(ls sk/d_u_g*.err.out | wc -l)
