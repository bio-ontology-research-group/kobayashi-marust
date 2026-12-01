# source me: sets LEAN_PATH for compiling cb-refine modules with lean directly
W=/mnt/data1/leechuck/km-work/wt/cb-refine/lean
P=/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages
LP=$W/.lake/build/lib/lean:/mnt/data1/leechuck/km-work/plausible-build/.lake/build/lib/lean
for d in $P/*; do [ "$(basename $d)" = plausible ] && continue; LP=$LP:$d/.lake/build/lib/lean; done
export LEAN_PATH=$LP
export LEAN_NUM_THREADS=2
export LEAN=$(elan which lean 2>/dev/null || echo ~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean)
# lc MODULE.Path : compile module to olean/ilean (and .c)
lc() { local m=$1; local f=${m//./\/}; mkdir -p $W/.lake/build/lib/lean/$(dirname $f) $W/.lake/build/ir/$(dirname $f);
  (cd $W && $LEAN $f.lean -R . -o .lake/build/lib/lean/$f.olean -i .lake/build/lib/lean/$f.ilean -c .lake/build/ir/$f.c); }
