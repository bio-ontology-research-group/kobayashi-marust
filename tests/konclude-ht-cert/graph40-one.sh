#!/bin/bash
# one.sh ONT.owl -> one TSV line: ont km_rc km_s files kb chk_rc chk_s graphs_line first_reasons
D=/mnt/data1/leechuck/km-work/konclude-refine-g40
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
KM=${KM:-$D/km}
CHK=${CHK:-$D/chk}
o=$1; b=${o%.owl}; W=$D/w/$b; rm -rf $W; mkdir -p $W/cert
s=$(date +%s.%N)
KM_HT_NO_SATURATION=1 KM_HT_CERT_GRAPH=1 KM_HT_CERT_DIR=$W/cert systemd-run --user --scope -q -p MemoryMax=30G taskset -c 36-47 timeout 120 $KM classify --route ht_bridge --iris full $C/$o > $W/cert.json 2>$W/km.err
krc=$?; e=$(date +%s.%N); ks=$(echo "$e - $s" | bc)
nf=$(ls $W/cert | wc -l); kb=$(du -sk $W/cert | cut -f1)
echo '{"kind":"model","format":"km-model-v1","status":"none"}' > $W/none.jsonl
crc=-; cs=-
if [ $krc -eq 0 ] && [ $nf -gt 0 ]; then
  s=$(date +%s.%N)
  find $W/cert -name 'fix-*.jsonl' -o -name 'gfix-*.jsonl' | sort > $W/files.txt
  systemd-run --user --scope -q -p MemoryMax=30G taskset -c 36-47 timeout 300 $CHK $C/$o $W/none.jsonl $W/cert.json $(cat $W/files.txt) > $W/chk.out 2>&1
  crc=$?; e=$(date +%s.%N); cs=$(echo "$e - $s" | bc)
fi
head1=$(head -1 $W/chk.out 2>/dev/null | cut -c1-120)
why=$(grep -v 'certificate' $W/chk.out 2>/dev/null | sed 's/^ *//' | sort | uniq -c | sort -rn | head -3 | sed 's/^ *//' | cut -c1-140 | tr '\n' '|')
echo -e "$b\t$krc\t$ks\t$nf\t$kb\t$crc\t$cs\t$head1\t$why"
