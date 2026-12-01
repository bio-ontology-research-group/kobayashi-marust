#!/bin/bash
# usage: lb.sh MODULE LOG -- compile one module with lean directly (see gen_setup.py)
cd /mnt/data1/leechuck/km-work/wt/konclude-refine/lean
B=/mnt/data1/leechuck/km-work/wt/konclude-refine/lean/.lake/build
m=$1; f=${m//.//}.lean; s=${f%.lean}
L=$HOME/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
mkdir -p $(dirname $B/lib/lean/$s) $(dirname $B/ir/$s)
python3 $HOME/tmp/konclude-refine/gen_setup.py $m $B/ir/$s.setup.json || exit 1
systemd-run --user --scope -q -p MemoryMax=30G taskset -c 36-47 $L -j2 -s65536 $f -o $B/lib/lean/$s.olean -i $B/lib/lean/$s.ilean -c $B/ir/$s.c --setup $B/ir/$s.setup.json > "$2" 2>&1; rc=$?
if grep -q 'cannot allocate memory\|failed to create thread' "$2"; then
  echo "$(date) $m: systemd-run failed (overcommit); plain taskset" >> $HOME/tmp/konclude-refine/memnote.txt
  LEAN_NUM_THREADS=2 taskset -c 36-47 $L -j2 -s65536 $f -o $B/lib/lean/$s.olean -i $B/lib/lean/$s.ilean -c $B/ir/$s.c --setup $B/ir/$s.setup.json > "$2" 2>&1; rc=$?
fi
echo "rc=$rc"
grep -v 'linter\|omit\|consider\|^Note\|^  h\|^$' "$2" | grep -A14 'error' | head -${3:-80}
