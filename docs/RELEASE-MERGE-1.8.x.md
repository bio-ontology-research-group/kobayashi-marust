# Merging the proof branches into the 1.8.0 release (branch `goal/release-merge`)

Base: `development/v1.8.0` at `18051ae1` (the 1.8.0 release commit, not
pushed). Merged in this order, each with `git merge --no-ff`:

| branch | head | conflicts |
|---|---|---|
| `goal/frontend-automata` | `6148d591` | none |
| `goal/el-algorithm` | `2bfbcefa` | none |
| `goal/cb-algorithm` | `ed0e1969` | none |
| `goal/cb-refine` | `772e09e4` | `engine/src/bin/km.rs`, `lean/ContextCalculus.lean` |
| `goal/konclude-refine` | `29cfe0cb` | `lean/ContextCalculus.lean`, `lean/lakefile.toml` |

`goal/konclude-refine` contains `goal/konclude-ht-algorithm` (`7d4ad63f`) and
`goal/konclude-port-fixes` (`140b8f4e`); both are ancestors of the merge
result. `engine/src/frontend/preprocess.rs`, which the EL and CB branches
both changed, is identical on every branch after `goal/frontend-automata`, so
it merged without a conflict.

## Resolutions

- `engine/src/bin/km.rs`: `goal/el-algorithm` added `--el-front-checker`
  (certified EL classification, route `elc` only) and `goal/cb-refine` added
  `--cbalg-checker` (certified CB classification, routes `cb_plain*` only),
  at the same places. Both are kept: both option variables, both setup
  blocks, both gates after classification (`el_front_gate`, then
  `cbalg_gate`), and the CB publication audit. Since the two flags demand
  disjoint routes, giving both is refused (exit 2) before either sets
  anything.
- `lean/ContextCalculus.lean`: both sides only appended imports. The result
  is the union, each branch's imports in its own order; no import appears
  twice.
- `lean/lakefile.toml`: both sides appended `[[lean_exe]]` targets
  (`cbalg-cert-check`; `km-ht-model-cert-check`, `km-ht-ref-cert-check`).
  All three are kept.

## Branches looked at and not merged

- `goal/proved-route` (`4eaa3789`, the plan `docs/PROVED-ROUTE-PLAN.md`) is
  an ancestor of every merged branch, so it is already in.
- `goal/ht-usage-test` (`cd87b34a`): `KM_ENGINE_TRACE` instrumentation and the
  measurement in `results/benchmarks/2026-11-28-ht-engine-usage/`. The release
  does not need it; its finding is summarised in `OWN-HT-OFF.md`.
- `goal/lean-completeness` and `goal/finite-enumeration` are already
  contained in `development/v1.8.0` (0 commits ahead).

## Semantic conflicts found after the merge

- Lean: `goal/cb-refine` (`c112baeb`) let `ClosedE.succ` be met by a
  covering clause (`CoversE`). `goal/cb-algorithm`'s `EqForest.facts_childF`
  (a copy of `facts_child`) and `NVGroundEqY` used the old field; both now
  take both cases, as `facts_child` does (`e2e03c8f`).
- Rust: `goal/konclude-refine` read `KM_HT_CERT_NO_SATCACHE_BLOCKING` inline
  in the completion hot path (`completion_hot_path_env` failed); it is now a
  cached completion flag. Its `e5c41ad0` (full `≤1` restrictions critical for
  the satisfiable expander cache) also recovers the fixtures of the negative
  controls in `bridge_satcache` and `cb_nn1811`; the controls now switch it
  off too (`KM_HT_DIAG_SATEXP_KONCLUDE_CARD=1`).

## After the merge

KM's own hypertableau is switched off (`OWN-HT-OFF.md`), and
`certified_card_proxy_abox` runs the Konclude port in place of its card arm.

## Checks (on `dab62ace`, 2026-12-01, lc office workstation)

- Lean: `lake build` of the default targets passes. One traversal over all
  104,008 constants of the 1,127 project modules (`ContextCalculus`,
  `Validation`) reaches only the axioms `propext`, `Classical.choice`,
  `Quot.sound` (no `sorryAx`).
- Rust, CI recipe (`--lib` without the 22 checker-bound tests, then every
  integration target but `cb_live_state`, `elc_certificate`,
  `ht_taxonomy_certificate`): 3,912 passed, 0 failed, 13 ignored. The
  skipped tests run inside the Lean gates below.
- Lean gates (`lean/run-*-certification-gate.sh`, set up as for 1.8.0):
  rules 40 of 40 (same tests and outcomes as the 1.8.0 rules gate on
  `18051ae1`), ht 254 of 254, cb 44 of 44, elc 9 of 9, as in 1.8.0. The
  routing gate first failed on three checks that ran the switched-off
  `ht_general`/raw tableau worker; they now use the Konclude port
  (`strict_worker_boundary.py`, `general-publication/rendering.py`). On
  `656c94fa` the rules gate passes again (40 of 40) and the routing gate
  passes with 357 Rust tests (1.8.0: 356) and 669 script checks (1.8.0: 669).
  Later commits change only tests and documents.
- Answers on the 592-ontology ORE corpus, `km classify --lines`, 1.8.0
  (`18051ae1`) against this branch (120 s, 9 GB, 4 CPUs each): 584 the same
  (including 35 inputs rejected as invalid, 3-4 time-outs and 2 memory-cap
  kills on both). Seven differ only by dropped `SUB` rows whose subject is
  an unsatisfiable class (11315, 12414, 1325, 2497, 4755, 7868, 8068; the
  `UNSAT` rows are unchanged). `ore_ont_7499` timed out with the first
  switched-off build (its 1.8.0 answer came from the own-HT card arm); with
  the Konclude port on `certified_card_proxy_abox` it gives the 1.8.0 answer
  byte for byte in 29 s.

## Java suite and Ibex pool gate (on `9aba0eb5`, 2026-12-01)

Details: `results/benchmarks/2026-12-01-release-merge-checks/README.md`.

- Java (`mvn verify`, Protégé 5 and 6 profiles): 263 tests, 35 skipped,
  **2 errors** in `ReductionsTest` on both profiles; 1.8.0's binary passes all
  263 on the same tests. Both are refusals: under `--unknown-datatypes=free`
  km now reports one dropped clause (the guard rule of `2703625f`), so the
  plugin declines; the rows are the same as 1.8.0's. Not fixed here: either
  the tests accept the refusal or the CB route learns to keep that clause.
- Paired pool gate on Ibex, 1.8.0 against this branch (1,708 inputs, 240 s,
  one core): 1,696 solved by both, none lost or gained. 23 answers differ,
  none wrong: 21 only drop `SUB` rows of unsatisfiable subjects,
  `ore_ont_15753` now reports 31 dropped rule clauses (same rows),
  `ore_ont_15803` publishes 2.4 million edges instead of 0.4 million with the
  same closure. 15 time and 14 memory flags (total time +11 %).

## Follow-up (2026-12-01 evening)

Details: the follow-up section of
`results/benchmarks/2026-12-01-release-merge-checks/README.md`.

- Java: the two `ReductionsTest` checks now expect the refusal (it is the
  correct behaviour after `2703625f`); 263 tests, 0 failures, 0 errors on
  Protégé 5 and 6.
- 14 of the flagged inputs came from one cause: `km classify` built the
  certified-CB publication audit (cb-refine) on every run. Now only under
  `--cbalg-checker` (`08cbdcbe`); those inputs are back to 1.8.0.
- Kept, because removing them would undo a correctness fix: `ore_ont_15803`
  (C6, sparse-Horn reader declines unions with mixed definitions; 3 s ->
  about 115 s), `ore_ont_205` and `ore_ont_7499` (own hypertableau off; about
  13 s -> 40 s), `ore_ont_714` and `ore_ont_7203` (CB completeness fixes
  `e28acd53`, `7fe94169`; 0.2 s -> 6.5 s, 11 s -> 17 s).
- Pool gate rerun: 1,696 solved by both, none lost; total time +6 %
  (was +11 %); 5 time flags and 1 memory flag (was 15 and 14).
- Rust (CI recipe): 3,913 passed, 0 failed, 13 ignored. Rules gate 40 of 40.
