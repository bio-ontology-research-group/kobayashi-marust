# Shared exact data-oracle evaluation

The array counter repair made the production length suite pass all 28 cases and
the refined-string suite pass all 15 cases. A separate legacy TBox probe still
exceeded 30 seconds on `lean/testdata/sriqd/decline-string-facet.ofn`. The two
problems are distinct; neither timeout is treated as a semantic answer.

## Measured remaining cause

An isolated native diagnostic linked against the repaired production objects
completed translation, all 53 cell sizes (each 0–1 milliseconds), selection of
zero split cells, and construction of the single data part. The small-cell
threshold was 1. It stalled during `partAlive`, not in a large-capacity loop.
A stack sample showed repeated `partCard → cellSizeWith → fixedSize →
languageCount` work inside data-star checks. Generated `Procedure.c` also called
`okTypes` inside `initD`'s per-record filter, rebuilding the full valid-type set
for each object record.

`SharedDataProcedure` materializes the exact oracle once for every finite data
value type, computes `okTypes` once, then filters and eliminates records.
`SharedDataABox` materializes the same exact oracle before the knowledge-base
reduction. `makeCardTable_read`, `aliveDShared_correct`, and
`consistentKBDShared_correct` prove equality for every oracle and ontology.
The `csimp` equality theorems activate the replacements during compilation.
No cardinality is truncated, no type is removed, and no arbitrary limit is added.

The table contains 2^q entries for q data atoms; it is an association list,
so each lookup is linear in that table size. This is a finite exact improvement
for the exhaustive procedures, not a polynomial-time claim. The original
procedure already enumerates all data types. A further indexed representation
could reduce lookup cost, but is not needed to fix the observed regression.

## Full-path evidence and integration

The native wrappers are definitionally equal to the original `partAlive` and
`kbdConsistent` expressions; those equalities are checked in the diagnostic
source. With the new compiler replacements, the original TBox fixture finishes
in 0.170 seconds (92 milliseconds within the measured reasoning call), producing
one part containing 390 records. The token maximum-length-three, language
range, and NCName minimum-tail consistency fixtures finish in 0.418, 0.434, and
0.425 seconds, respectively, and all return true. These are single runs on one
CPU with a 6 GiB address-space limit and a 30-second deadline.

Generated C confirms that `makeCardTable` runs before the reader closure, and
`okTypes` runs before the per-record predicate. The actual production call sites
were compiled separately and inspected: `SRIQDReference.partAlive` calls
`aliveDShared`; `KBTransitivity.consistentKBDS` calls `consistentKBDShared`;
`classifyKBDS` also calls `aliveDShared`.

Only two existing imports are changed: `SRIQDReference` imports
`SharedDataProcedure`, and `KBTransitivity` imports `SharedDataABox`. A late
project-root import would not rewrite already compiled callers. Root/gate
registration and full native rebuild are coordinated by the parent. Final
production-binary regression validation remains pending that rebuild.

Hashes, five new capstone audits, six dependent-module audits, original timing
failure, stack sample, generated-code excerpts and four native wrapper results
are under `results/goal-audit/shared-data-runtime/`. No native binary is stored.

## Integrated legacy executable validation

The rebuilt production legacy probe now passes the exact original maximum-length-three fixture in **0.269 seconds** wall time (93 milliseconds reported reasoning), under the unchanged 3 GiB address-space limit and 30-second timeout. Its output is the expected `row http://ex/A http://ex/A`. This confirms the replacement in the actual legacy executable, in addition to the isolated definitionally equal wrappers above. The earlier array-only 30-second failure remains in the receipt; it was not overwritten.

The parent-run record is copied as `legacy-probe-integrated.json` in the shared-data receipt, with the executable hash and exact fixture hash. It is a focused runtime validation, not a claim that unrelated nominal/rule runtime failures or all production gates are resolved.
