#!/bin/bash
# Frontend half on the corpus: keep the CB worker input with the frontend's
# DL source (KM_CBALG_FRONT), then run the certified worker gate, which
# writes front.json and runs the checker on snapshot, answer and source.
# The bottom prepass is off, as under `km classify --cbalg-checker`.
# usage: front_all.sh KM_BINARY CHECKER OUTDIR [LIST]
KM=$1; E=$2; OUT=$3; LIST=${4:-$(dirname $0)/corpus.txt}
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
mkdir -p $OUT
for o in $(cat $LIST); do
  d=$OUT/${o%.owl}; mkdir -p $d
  if [ ! -f $d/keep/clauses.json ]; then
    KM_NO_BOTTOM_PREPASS=1 KM_CBALG_FRONT=1 KM_KEEP_CLAUSES=$d/keep timeout 300 $KM classify $C/$o > $d/classify.json 2> $d/classify.err
  fi
  [ -f $d/keep/clauses.json ] || { echo "${o%.owl} no CB worker input"; continue; }
  rm -rf $d/gate; mkdir -p $d/gate
  /usr/bin/time -f "%e %M" -o $d/gate.time env KM_CB_CBALG_CHECKER=$E KM_CB_CBALG_KEEP=1 KM_CB_CBALG_DIR=$d/gate \
    timeout ${GATE_TIMEOUT:-1200} $KM engine < $d/keep/clauses.json > $d/gate.json 2> $d/gate.err
  echo "${o%.owl} exit=$? t=$(cut -d' ' -f1 $d/gate.time)s $(grep -h 'CB CBAlg certification' $d/gate.err | head -1 | cut -c1-400)"
done
