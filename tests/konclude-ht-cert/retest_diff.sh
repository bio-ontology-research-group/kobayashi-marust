#!/bin/bash
f=$1; b=$(basename $f .ofn); K=${KM:-km}
a=$(KM_THREADS=1 timeout 30 $K classify --lines --route ht_bridge $f 2>/dev/null | sort | md5sum | cut -c1-8; echo ${PIPESTATUS[0]})
c=$(KM_HT_BLOCK_RETEST_ALWAYS=1 KM_THREADS=1 timeout 30 $K classify --lines --route ht_bridge $f 2>/dev/null | sort | md5sum | cut -c1-8; echo ${PIPESTATUS[0]})
a=$(echo $a | tr '\n' ' '); c=$(echo $c | tr '\n' ' ')
[ "$a" = "$c" ] && echo -e "$b\tsame\t$a" || echo -e "$b\tDIFF\t$a\t$c"
