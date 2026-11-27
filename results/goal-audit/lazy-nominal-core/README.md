# Lazy nominal core-check evidence

Run `python3 verify.py --current` to verify source closure hashes, three capstone
axiom audits, ordinary/loop-free regression output and the bounded native run.
The source commit is unset pending the coordinated source commit.

`replay.py` compiles the four new modules and included native driver on CPU3,
using the existing matching reference-checker dependency cache and linker
response file. It invokes no Lake build and writes only an isolated cache and
native executable under `.work/lazy-core-replay`. Run that executable with
`LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536 MALLOC_ARENA_MAX=2`, a 3 GiB
address-space cap and 30-second deadline. The existing complete production
build/cache is a prerequisite, not reproduced by this small receipt.

The exact-equality theorems cover both Boolean outcomes and preserve the old
fallback outside the checked domain. They do not by themselves establish that
all production queries complete within the resource cap. Pruned-type search,
small-bound search and production native validation are coordinated separately.
See `docs/LAZY-NOMINAL-CORE.md`.
