# Konclude-port fixes: probe root under the NN step, restricted new-nominal step

Branch `goal/konclude-port-fixes` (from `02287e2a`), 2026-11-28. Inputs
and harness: `tests/konclude-ht-nn/` (see
`docs/KONCLUDE-HT-ALGORITHM-PROOF.md` sections 6 and 7).

## 1. Wrong answers 1 and 2: one root cause

**Inputs.** `found/wrong-1738-min-noinv.ofn` (km missed `A ⊑ B`; with
`X ≡ A ⊓ ¬B` it called `X` satisfiable) and `found/wrong-nn-3-1157-min.ofn`
(km missed `B ⊑ A`, `E ⊑ A`).

**Cause.** The general arm of the port's NN step (`ht_apply_nn_rule`,
`completion/u08.rs`) excluded the class-test root ("the constructed node is
never merged away, so Konclude never turns it into a new nominal") from
both the test that fixes the NN state and the choice of candidates. In a
class test the root is a blockable node; in both inputs it is an
`R`-neighbour of the nominal `o` carrying the qualifier of `o`'s `≤n R.C`.
So the root stayed blockable next to `o`:

* input 1 (graph dump of the test of `X`): the root `1001` had `A`, an
  `s`-edge to `o` and three distinct `s`-successors; two of them (`1003`,
  `1004`) were directly blocked (by the root) before getting their own
  `s`-edge to `o`. The finished graph has `o` with two `s⁻.A`-neighbours, but
  its unravelling copies the root below every blocked node, each copy one
  more `s⁻`-neighbour of `o` in `A`: no model, yet reported satisfiable.
* input 2: once the NN state is fixed, the at-most rule at `o` uses the NN
  decisions instead of the pairwise merge (`pair_scan = 0`), so a candidate
  outside the NN decisions (the root) is never counted against `≤1 t⁻.B`.
  With the NN step off the pairwise merge counts the root, hence the right
  answer there.

**Konclude.** The comment was wrong about the C++: `getMergedIndividualNodes`
keeps the constructed node as merge target (cpp 21003-21006), but the
new-nominal arm moves a candidate with `getIntoEmptyMergedIndividualNode`
(cpp 15448, 21047-21063), which calls `mergeIndividualNodeInto` directly, so
Konclude converts the constructed node like any blockable candidate. The
bridge already reads the probe answer from the root's merge target
(`native_completion_merge_target`).

**Fix.** Commit `cc40a15f`: drop the exclusion. Regression test
`engine/tests/bridge_probe_root_nn.rs` (fixtures
`engine/tests/fixtures/bridge_probe_root_nn/`: both inputs plus the
`X ≡ A ⊓ ¬B` variant, HermiT answers), auto route and forced bridge. The
original, non-minimised inputs (`wrong-1738.ofn`, `wrong-1738-min.ofn`,
`wrong-nn-3-1157.ofn`) also agree with HermiT after the fix, on the default
route too.

## 2. Strategy change: the restricted new-nominal step

First attempt (not kept): HS priorities (`≤` at nominals above `∃`/`≥`) and
"one NN state per (nominal, `≤`)" carried across nominal merges. That made
`nn-budget-0320-min` about three times faster but, as the proof agent
showed (`NStrat.lean`, commit `6accaa77`), a literal once-per-(nominal,
`≤`) cap loses completeness; both parts were reverted.

Kept (commit `8e9dfba5`), following Lean `RStep.ni`:

* At a nominal `x` with `≤n r.c`, a *side candidate* is a qualified
  blockable `r`-neighbour `y` that `x` did not create (link creator ≠ `x`;
  the probe root is one). For the first one the step branches over
  (a) merging `y` into each mergeable nominal `r`-neighbour `z` of `x` with
  `c` of level ≤ `level x + 1`, and (b) turning `y` into a new nominal of
  level `level x + 1` (`getIntoEmptyMergedIndividualNode`), made unequal to
  every such `z` under the alternative's dependency. Order: merges first,
  new nominal last (`KM_HT_NN_DISTINCT_FIRST` reverses, as before).
* The step applies whatever the count, so while a side candidate is left the
  pairwise at-most merge does not run: a `≤` merge at a nominal never takes
  a side candidate. Nominal neighbours and `x`'s own blockable successors go
  to the pairwise merge, whose nominal pairs keep the lower level
  (`ht_orient_nominal_merge_pair`, unchanged), so a nominal is merged only
  into one of no higher level.
* `n + 1` new nominals at `(x, ≤)` are pairwise unequal and qualified, so
  the at-most rule clashes: no slot budget is needed. Konclude's fixed
  distinct set with `n` slots is gone; the per-(x, `≤`) record
  (`nn_atmost_states`, journaled) only lists the new nominals, giving the
  index `i` of the canonical position `(x, ≤, i)` (printed by
  `KM_HT_NN_TRACE`, with levels).
* Functional arm (`≤1 r`): the merge target is a nominal successor of level
  ≤ `level x + 1`, else a fresh nominal successor (level `level x + 1`).
* Not changed: rule priorities (the proof does not need NN before the
  generating rules).

Deviation from Konclude, recorded in the code as comments at the step.

## 3. Results

Binaries: before = release build of `02287e2a`; after = release build of
`8e9dfba5` (both LTO). Runs: `km classify --lines --route ht_bridge`, one
thread, 60 s, 12 GB virtual memory (the bridge thread reserves a 4 GB
stack, so the runner's old 4 GB default makes every run defer); HermiT
1.4.6 via `oracle/Oracle.java`. Data: `tests/konclude-ht-nn/results-2026-11-28/`.

**Search corpus, 5500 inputs** (batches 1-3 of `gen.py`, seeds 1-3; the
4740 of the proof doc plus the rest of batch 3). Batches ran 8-12 in
parallel; every input that did not agree in either run was rerun with 4
in parallel (137 inputs; under the heavier load a few runs had died of
memory or HermiT had failed), and the counts use the rerun.

| outcome | before | after |
|---|---|---|
| agree with HermiT | 5345 | 5355 |
| wrong answer (differs from HermiT) | 2 | 0 |
| no answer within km's budgets (HermiT answered) | 27 + 1 time-out | 22 + 1 time-out |
| no answer, HermiT failed or timed out too | 16 | 11 |
| km answered, HermiT failed or timed out | 46 | 49 |
| bridge does not take the input (encoder) | 60 | 60 |
| km out of memory (12 GB) | 3 | 2 |

The two wrong answers are `1738` and `1157` (section 1). No input that
agreed before differs after. Over the 5384 inputs both binaries answered,
km's wall time summed to 553 s before and 510 s after. The NN trace counts
about four times as many new nominals after (no slot cap: every side
candidate is decided).

**Found inputs** (120 s, one thread):

| input | before | after |
|---|---|---|
| `nn-budget-0320-min` (6 axioms) | right, 38 s | right, 42 s |
| `nn-budget-0320` (25 axioms) | no answer, 30 s phase budget | no answer, 30 s phase budget |
| `budget-1473-min` (3 axioms, not NN-related) | no answer, 120 s, 10.9 GB | no answer, 120 s, 8.0 GB |
| `budget-1473` | no answer, 30 s budget | no answer, 30 s budget |

`nn-budget-0320-min` is not a non-terminating run: it finishes after about
40 s on both binaries (the earlier "27 254 conversions after 30 s" was the
30 s limit). Its NN trace shows nominal levels at most 2, so the time goes
into backtracking over the NN and merge alternatives, not into nesting.
Raising `KM_BRIDGE_PROBE_BUDGET_S` does not lift the 30 s phase budget on
`nn-budget-0320`.

**Tests.** `cargo test --release --lib -- konclude_ht`: 1541 passed, 0
failed, 7 ignored. `cargo test --release --test 'bridge_*'`: 21 test files,
59 passed, 0 failed (includes `bridge_nn_rule` with its negative control,
`bridge_nn_term`, the new `bridge_probe_root_nn`); also `cb_nn1811`: 10
passed. (Run with LTO off for build speed; the counts do not depend on it.)

**ORE timing.** 42 of the 126 ontologies of the 592-ontology ORE subset
whose published answer came from the bridge
(`results/benchmarks/2026-11-28-ht-engine-usage/default-592.tsv` on
`goal/ht-usage-test`, every third by time), default `km classify --lines`,
4 CPUs, 120 s. All 42 answered with byte-identical output before and after.
Two runs each, CPU sets swapped between the runs; the sum of the faster of
the two runs: 92.5 s before, 92.2 s after. Per-ontology differences
(up to ±40 %) followed the CPU set, not the binary. No timing change.

## 4. What remains

* The bound on created nominals for the restricted step (Lean `LInv`,
  section 6 of the proof doc) is not proved; the port now follows the
  relation it is to be proved for.
* Refinement points the proof should check against the port: "side
  candidate" is read as "link not created by `x`" (as in Konclude's
  `isCandidateBlockableAndCreator` family); the level of a new nominal is
  its creator's plus one (`getIntoEmptyMergedIndividualNode`); the
  functional arm creates a fresh nominal successor and merges every
  successor into the target instead of branching (the omitted alternative,
  a new nominal unequal to the target, clashes at once under `≤1`).
* The 22 inputs on which km gives up within its budgets while HermiT
  answers (including `nn-budget-0320`) and `budget-1473` (not NN-related)
  remain; they defer in production, so they cost answers, not correctness.
* Not checked: the full 592-ontology ORE corpus (only the 42-ontology
  sample), and the default (non-bridge) route beyond the fixtures.
