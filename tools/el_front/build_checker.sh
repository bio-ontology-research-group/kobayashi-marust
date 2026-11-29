#!/bin/bash
# Build lean/.lake/build/bin/el-front-check without lake (lake may try to
# re-clone packages in the shared cache). Compiles the two checker modules and
# the proof module with the main project's oleans, then links the checker
# against the already compiled Basic and CheckerTerm objects.
# Env: PKGS (package cache), PLAUSIBLE (a built plausible checkout), LSC.
set -euo pipefail
W=$(cd "$(dirname "$0")/../../lean" && pwd)
PKGS=${PKGS:-/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages}
PLAUSIBLE=${PLAUSIBLE:-/mnt/data1/leechuck/km-work/plausible-build}
LSC=${LSC:-/mnt/data1/leechuck/km-work/lsc-build}
T=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.30.0-rc2}
B=$W/.lake/build
LP=$B/lib/lean
for p in mathlib aesop batteries Qq importGraph proofwidgets Cli; do LP=$LP:$PKGS/$p/.lake/build/lib/lean; done
export LEAN_PATH=$LP:$PLAUSIBLE/.lake/build/lib/lean:$LSC/.lake/build/lib/lean
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cd "$W"
for M in ContextCalculus/ELFrontCheckDefs ELFrontCheckMain ContextCalculus/ELFrontCheck; do
  mkdir -p "$(dirname "$B/lib/lean/$M")" "$(dirname "$B/ir/$M")"
  "$T/bin/lean" -R "$W" -o "$B/lib/lean/$M.olean" -i "$B/lib/lean/$M.ilean" -c "$B/ir/$M.c" "$M.lean"
done
O=$B/ir/el-front-obj; mkdir -p "$O" "$B/bin"
for M in ContextCalculus/ELFrontCheckDefs ELFrontCheckMain; do
  "$T/bin/leanc" -c -O3 -DNDEBUG -o "$O/$(basename $M).o" "$B/ir/$M.c"
done
"$T/bin/leanc" -o "$B/bin/el-front-check" "$O/ELFrontCheckMain.o" "$O/ELFrontCheckDefs.o" \
  "$B/ir/ContextCalculus/CheckerTerm.c.o.export" "$B/ir/ContextCalculus/Basic.c.o.export"
echo "built $B/bin/el-front-check"
