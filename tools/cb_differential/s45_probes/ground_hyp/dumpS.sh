#!/bin/bash
# usage: dumpS.sh km-binary file.ofn outdir
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s45
export TMPDIR=$S/ptmp
export KMWRAP_BIN=$1
mkdir -p $3; rm -f $3/eng.*
KM_THREADS=1 RAYON_NUM_THREADS=1 KM_SEP_DIR=$3 KM_DUMP_WO=1 KM_ENGINE=$S/wrapS.sh timeout 60 $1 classify --route nominals --lines $2 > $3/out 2>$3/classify.err
echo "exit=$?" >> $3/out
