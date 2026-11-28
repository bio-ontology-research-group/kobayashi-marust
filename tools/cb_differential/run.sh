#!/bin/bash
# differential: default cb_plain1 vs optimisations switched off
export TMPDIR=$HOME/tmp/cb-algorithm
KM=${KM:-km}
for s in $(seq $1 $2); do
  python3 -I gen.py $s > o$s.ofn
  a=$(timeout 20 $KM classify --route cb_plain1 --lines o$s.ofn 2>/dev/null | python3 -I norm.py | md5sum)
  for flag in KM_NO_TRIGSKIP=1 KM_NO_CLASS_SUBSUMPTION=1 KM_RSUCC=1 "KM_NO_TRIGSKIP=1 KM_NO_CLASS_SUBSUMPTION=1 KM_RSUCC=1 KM_NO_SHARE=1"; do
    b=$(env $flag timeout 20 $KM classify --route cb_plain1 --lines o$s.ofn 2>/dev/null | python3 -I norm.py | md5sum)
    [ "$a" != "$b" ] && echo "DIFF seed $s flag $flag"
  done
  rm -f o$s.ofn
done
echo done
