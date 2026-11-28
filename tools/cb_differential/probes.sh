#!/bin/bash
# usage: probes.sh FILE... : default route, cb_plain1 and ht_full on each
# probe; prints the default answer, whether cb_plain1 agrees with ht_full
# (norm.py), and any refusal.
export TMPDIR=${TMPDIR:-$HOME/tmp/frontend-automata}
K=${KM:-km}; here=$(cd "$(dirname "$0")" && pwd)
for f in "$@"; do
  d=$(timeout 60 $K classify --lines "$f" 2>&1 | tr '\n' ' ' | cut -c1-200)
  a=$(timeout 60 $K classify --route cb_plain1 --lines "$f" 2>&1); ea=$?
  b=$(timeout 60 $K classify --route ht_full --lines "$f" 2>&1); eb=$?
  if [ $ea -ne 0 ] || [ $eb -ne 0 ]; then v="REFUSED($ea,$eb) $(echo "$a" | head -1 | cut -c1-120)"
  elif [ "$(echo "$a" | python3 -I $here/norm.py)" == "$(echo "$b" | python3 -I $here/norm.py)" ]; then v=AGREE
  else v=DIFF; fi
  echo "$(basename $f) | $v | default: $d"
done
