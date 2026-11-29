#!/bin/bash
# cert1.sh ONT.owl -> ont plain_s plain_rc certified_s certified_rc mode_line
D=/mnt/data1/leechuck/km-work/konclude-refine-g40
C=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
o=$1; b=${o%.owl}
s=$(date +%s.%N); taskset -c 36-47 timeout 120 ${KM:-$D/km14} classify --route ht_bridge --iris full $C/$o > $D/cw/$b.plain.json 2>/dev/null; prc=$?; ps=$(echo "$(date +%s.%N) - $s" | bc)
s=$(date +%s.%N)
KM_CERT_WORK_DIR=$D/cw/$b KM_REF_THREADS=${RT:-3} KM_CERT_NEG_CHECKER=${CHK:-$D/chk13} KM_CERT_POS_CHECKER=${POS:-$D/pos14} taskset -c 36-47 timeout 600 ${KM:-$D/km14} classify --certified $C/$o > $D/cw/$b.cert.json 2> $D/cw/$b.cert.err; crc=$?
cs=$(echo "$(date +%s.%N) - $s" | bc)
same=$(cmp -s $D/cw/$b.plain.json $D/cw/$b.cert.json && echo same || echo diff)
echo -e "$b\t$prc\t$ps\t$crc\t$cs\t$same\t$(grep CERTIFIED-MODE $D/cw/$b.cert.err | cut -c1-200)"
pkill -f "$D/cw/$b/km-cert-" ; rm -rf $D/cw/$b
