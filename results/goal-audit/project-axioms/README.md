# Whole-project declaration axiom audit

At the source commit in `validation.json`, the complete root library built,
and all 67,950 loaded project-module declarations passed an axiom audit. The
only dependencies found were `propext`, `Classical.choice`, and `Quot.sound`.
This examines every loaded declaration owned by a module whose name begins
with `ContextCalculus`, including private declarations, rather than only the
explicitly printed capstone theorems. Lean follows dependencies transitively.

The retained build uses pinned cached dependencies. Neither this audit nor
the aggregate import proves that every advertised production operation is
covered. Native CLI wrappers are outside this module selection; their source
bindings and refusal paths have separate executable tests. Later source
changes require another audit before release.

Reproduce from `lean/` after building the dependencies:

```sh
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake build ContextCalculus
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j1 -s65536 AuditProjectAxioms.lean
```

The retained run used one CPU and took several minutes. It was launched from
a scratch copy with identical executable content before the explanatory
comment was added to the tracked script. The routing gate now rebuilds the
aggregate and runs this audit explicitly.
