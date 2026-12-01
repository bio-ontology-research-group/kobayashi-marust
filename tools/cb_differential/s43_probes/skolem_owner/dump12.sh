#!/bin/bash
# usage: dump.sh file.ofn out.err  -- forced nominals route, KM_DUMP_WO on
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s43
export TMPDIR=$S/ptmp
K=/mnt/data1/leechuck/km-work/km-s41
export KMWRAP_BIN=$K
rm -f $TMPDIR/wlog*
KM_DUMP_WO=1 KM_WLOG=$TMPDIR/wlog KM_DIAG_FILE=$2 KM_ENGINE=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s41/wrapE.sh timeout 12 $K classify --route nominals --lines $1 > $2.out 2>>$2
echo "exit=$?" >> $2.out
