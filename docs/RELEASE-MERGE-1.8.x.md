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

## After the merge

KM's own hypertableau is switched off (`OWN-HT-OFF.md`).
