# Finite DFA exact cardinality receipt

The manifest binds all local imports of four new modules. The three logs contain
13 standard-axiom audits: cycle characterization and length bound, exact finite
and infinite counting, finite excluded-word subtraction, weighted implementation,
and kernel regression controls. Run `python3 verify.py --current`.

Compile the modules in the order listed in the manifest, from `lean`, with the
recorded toolchain, `-j1 -s65536`, `LEAN_NUM_THREADS=1`, `MALLOC_ARENA_MAX=2`,
matching dependency caches in `LEAN_PATH`, and private output files. A command is:

```
taskset -c 6 lean +leanprover/lean4:v4.30.0-rc2 -j1 -s65536 \
  -o PRIVATE/ContextCalculus/OWL/Datatypes/FiniteDFACardinality.olean \
  ContextCalculus/OWL/Datatypes/FiniteDFACardinality.lean
```

No production Oracle/Cells source was changed, no native binary is included,
and neither XML Schema regex parsing nor an algorithm for arbitrary `pat` is
claimed. See `docs/FINITE-DFA-CARDINALITY.md` for the concrete API and limits.
