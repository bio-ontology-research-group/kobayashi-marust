# Weighted finite-pattern cardinality evidence

The new executable counter agrees with the reference cardinality for every pattern
accepted by the existing finite-fragment parser. Full Unicode weights, residual
state closure, actual-string cardinality and finite excluded-value deduplication
are proved. Production pattern facets, grouping, repetition, bracket syntax and
Unicode categories remain unfinished.

Run `python3 results/goal-audit/weighted-pattern-cardinality/verify.py --current`
from the repository root to check the receipt. `manifest.json` binds the seven new
modules and their recursive local source imports; `source_commit` is initially
null until the parent commits the coherent snapshot. Historical verification uses
that commit when populated. The first finite parser/reference slice has its own
receipt under `finite-pattern-foundation`.

`build.log` is the successful private native build: 14 new capstones and 10
prerequisite capstones use only `propext`, `Classical.choice`, and `Quot.sound`.
`capstones.txt` lists the new declarations. `FinitePatternWeightedTests` also checks
seven Unicode/parser facts and three generic count-window cases in the kernel.

`after.json` records 12 pattern checks and three generic window checks in 0.261
seconds, with peak child RSS 61,164 KiB, one CPU and a 3 GiB address-space limit.
The 64-character Greek literal took 189 ms. `before.json` preserves the previous
12 successful checks, with that literal taking 16,635 ms; `table-only.json` records
the intermediate 10,658 ms observation. These are observations of these inputs,
not a general asymptotic claim. The old runs remain archived, not reclassified as
failures. The new tests cover duplicate alternatives, overlapping dot branches,
CR/LF/dot semantics, supplementary characters, excluded-value deduplication,
empty strings, literal anchors, syntax refusal, and infinite/empty/zero-weight
machines.

`generated-sharing.c.txt.gz` preserves excerpts from the actual generated C. It shows
one transition-table allocation before lookup closure creation, one count-window
materialization before testing lengths, and one previous-layer result captured by
the next array. Complete generated-C hashes and the observed executable hash are
in the manifest; no executable or large generated files are committed.

For an independent build and run, execute `python3
results/goal-audit/weighted-pattern-cardinality/replay.py` on this workstation with
a matching completed native cache. It rebuilds only the finite-pattern chain in
`.work/weighted-pattern-replay`, compiles missing cached dependency C into that
private directory, and links using the parent's completed link response. It never
runs Lake or writes shared caches. Lean compiler heap is bounded at 6 GiB; the
native test process is bounded to CPU 3, one thread, 3 GiB and 30 seconds. The
result goes to `.work/weighted-pattern-replay/native.json`. A separately recorded
successful replay is `replay-native.json`. Exact executable hashes can differ due
to generated paths; each observation binds its own binary.
