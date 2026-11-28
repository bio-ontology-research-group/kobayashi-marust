#!/bin/bash
# usage: certrun2.sh FILE OUTDIR -> TSV: name km_rc check_rc first_reason
f=$1; out=$2; b=$(basename $f .ofn); d=$out/$b; rm -rf $d; mkdir -p $d
KM=${KM:-km}
CHK=${CHK:-km-ht-model-cert-check}
EXP=""; [ -n "$WITH_EXPORT" ] && EXP="--export-model $d/ex.jsonl"
KM_HT_CERT_DIR=$d timeout ${KMT:-30} $KM classify --route ht_bridge --iris full $EXP $f > $d/cl.json 2> $d/km.err
krc=$?
if [ $krc -ne 0 ]; then echo -e "$b\tkm$krc\t-\t-"; exit; fi
[ -f $d/ex.jsonl ] || echo '{"kind":"model","format":"km-model-v1","status":"none"}' > $d/ex.jsonl
nf=$(ls $d | grep -c '^fix-')
timeout 300 $CHK $f $d/ex.jsonl $d/cl.json $d/fix-*.jsonl > $d/chk 2>&1
crc=$?
echo -e "$b\tfix$nf\t$crc\t$(head -1 $d/chk | cut -c1-80)\t$(grep -v 'is not a model' $d/chk | sed -n 2p | cut -c1-150)"
