#!/bin/bash
# recheck.sh CORPUSDIR OUTDIR NAME
f=$1/$3.ofn; d=$2/$3
CHK=${CHK:-km-ht-model-cert-check}
ls $d/fix-*.jsonl >/dev/null 2>&1 || { echo -e "$3\tnofix\t-\t$(grep -o '"consistent": [a-z]*' $d/cl.json)"; exit; }
timeout 300 $CHK $f $d/ex.jsonl $d/cl.json $d/fix-*.jsonl > $d/chk 2>&1
echo -e "$3\tfix\t$?\t$(head -1 $d/chk | grep -o '([0-9]* of [0-9]*')\t$(grep -v 'is not a model' $d/chk | sed -n 2p | cut -c1-120)"
