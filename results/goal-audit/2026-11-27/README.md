# Lean milestones verified on 2026-11-27

Three local changes advance the original certification/completeness goal:

1. Finite nominal-cover model reduction, commit `58c295b8`.
2. Ordinary rule and object-key query certification, commit `16c50019`.
3. A proved obstruction to finite raw-stack role exploration, commit `31c49554`.

The final combined source at `31c49554` passes a targeted Lake build of the
three new proof modules and `km-owl-reference` (7,311 jobs, including reused
dependencies). All 20 newly audited theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The new native checker accepts all 17
valid regression cases and refuses false, forged, and unsupported requests;
row-file binding and mixed batch ordering also pass. The prior available
checker reproduces the missing ordinary rule-row behavior.

`milestone-validation.json` binds the complete Lean source tree, implementation
commit, executable hash, theorem audits and results. `rule-row-proof-audit.json`
additionally records individual source and fixed-fixture hashes. The
`head_at_validation` field records the earlier HEAD while those same source
files were still uncommitted; `committed_source_binding` identifies their
subsequently checked commit. No source file changed during that binding.

## Reproduce

With the pinned Lean toolchain and dependencies installed:

```sh
cd lean
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build \
  ContextCalculus.OWLFrontend.RuleHintRows \
  ContextCalculus.OWLFrontend.FiniteCoverCompleteness \
  ContextCalculus.SROIQ.AutomatonClosureObstacle km-owl-reference
cd ..
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 python3 \
  lean/testdata/rule-hint-rows/check.py lean/.lake/build/bin/km-owl-reference
```

The observed build used a dedicated project build cache and mounted the
existing dependency packages read-only with `bwrap`. The dependency manifest
matches the release baseline. Batteries has a pre-existing README-only local
change; no Lean source/configuration changes were present in that dependency.
Local memory commitment pressure required one Lake worker and two allocator
arenas; it was not a theorem failure.

`lean-final-build.log` is the successful final run. Earlier logs are retained
to distinguish the allocation failure (`lean-rule-and-cover-build.log`) and
the subsequently fixed CLI proof-argument layout error
(`lean-rule-and-cover-build-retry.log`) from the final result. The standalone
automaton log predates the final exact-source build. Candidate model generation
is untrusted; `rule-query-tests.log` records acceptance by the native Lean
checker against the frozen hints.

## Scope still open

This is targeted milestone validation, not a full production release gate.
The five production release gates were not run, and neither of the remaining
certification/completeness releases was published. Full nominal completeness,
total role handling, remaining datatype forms, executable finite-cover
refinement and all production publication bindings still need work. See
`docs/GOAL-COMPLETION-AUDIT.md` and `docs/ROLE-AUTOMATON-TOTALITY.md`.
