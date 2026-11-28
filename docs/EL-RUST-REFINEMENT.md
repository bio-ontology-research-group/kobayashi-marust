# Rust refinement of the ELC (EL++) route

Goal: a machine-checked proof that the Rust code that runs on KM's pure EL
route computes what the Lean model computes, so that the soundness,
completeness and termination theorems of `docs/EL-ALGORITHM-PROOF.md` apply to
the actual Rust output.

Status (2026-11-28, first session): method chosen, rule loop factored into a
translatable module that the engine now runs, Charon and Aeneas installed,
translation produced; proof in progress (section 4).

## 1. Method and why

Candidates, judged on the code in `engine/src/elcomplete.rs`:

| method | proof is about | why (not) |
|---|---|---|
| (a) Charon + Aeneas | the Rust source, translated to Lean | Chosen, with the stores behind traits (below). Aeneas has no model of `HashSet`/`HashMap`, closures over iterators or `std::env`, so `run_inner` as written does not translate; the rule logic does once the stores are abstracted. |
| (b) Verus / Creusot / Kani | Rust, in the tool's logic | Verus and Creusot need the code rewritten in their dialect and their own collection models; the result is not linked to the existing Lean theorems except by argument. Kani runs the real code but only to a bound, and `hashbrown` with symbolic keys is out of its reach beyond toy sizes. |
| (c) run code compiled from Lean | the Lean code | The proved worklist works on lists (quadratic per step); an efficient Lean version plus FFI glue would replace the engine rather than certify it, and leaves `to_nf` and the readout as unproved glue anyway. |

The chosen shape:

* `engine/src/elcore.rs` holds the serial rule loop of the pure route
  (`core_saturate`, the two arms `core_process_sub` / `core_process_edge`,
  and one small function per rule block: `core_sub_nf1`, `core_fire_nf2`,
  `core_sub_nf5`, `core_sub_nf3`, `core_sub_bottom_back`, `core_sub_nf4`
  with `core_role_run_end` and `core_sub_nf4_group`, `core_edge_nf4`,
  `core_edge_bottom`, `core_edge_nf7_out`, `core_edge_nf7_in` with
  `core_chain_preds`, `core_edge_lift`, `core_fire_nf7`, `core_add_edge`) in
  the subset Aeneas translates: `while` loops over slices, `Vec`, no
  closures, no standard collections. The rule order and the facts added are
  those of the former `run_inner` body (now `run_legacy`). One function per
  block keeps Aeneas from duplicating the continuation of an `if` (it did,
  for the `d == ⊥` block) and gives one Lean lemma per block.
* The stores are three traits, `CoreRules` (the index `Idx`), `CoreLabels`
  (`sub_super` plus the worklist) and `CoreLinks` (edges, backward links,
  propagations). Each method has a one-line contract in the trait's doc
  comment. `elcomplete.rs` implements them on `Idx` and on two disjoint
  borrows of `State` (`CoreLabelsView`, `CoreLinksView`).
* `run_inner` calls `run_core` (that is, `elcore::core_saturate`) unless the
  fresh-witness allocator is on (certificate modes), `KM_ELC_PAR_NF4` (frontier
  batch), `KM_ELC_PROFILE` (per-rule counters) or `KM_ELC_LEGACY_LOOP` is set.
  The old loop stays for those modes.
* `verify/elcore-charon/` is a stand-alone crate that includes the same file
  by path; `charon cargo --preset=aeneas` turns it into `elcore.llbc`, and
  `aeneas -backend lean` into Lean (`lean-aeneas/ELCore/`).
* The Lean proof lives in a separate Lake project `lean-aeneas/` on the
  Aeneas library's toolchain (Lean 4.36.0, Mathlib 4.36.0), because the main
  project is on Lean 4.30.0-rc2. The calculus files it needs
  (`ELCompletion.lean`, `ELCompletionRefinement.lean`,
  `ELCompletionRelativeRefinement.lean`) import nothing else, so the new
  project compiles the same source files (not copies) under the newer Lean.
  The exactness theorems `entails_iff_materialized_on` and
  `unsat_iff_materialized_on` then apply to the translated code directly.

## 2. What is trusted

* Charon and Aeneas (the translation from Rust MIR to Lean), and rustc.
* The Aeneas Lean library's models of the primitives used (`u32`/`usize`
  arithmetic, slices, `Vec::new`, `Vec::push`, `Vec::len`, indexing).
* The trait implementations in `elcomplete.rs` (about 150 lines of thin
  wrappers over `HashSet`, `ContextRoleMap` and the worklist) meet the
  contracts on the traits. This is the hash-set layer that no current Rust
  verifier models; it is reviewed, and the differential tests compare the
  two loops.
* `build_idx` meets the `CoreRules` contract (rule lists per trigger, NF2
  candidates sorted by partner, `role_supers(r)` between the direct NF6
  super-roles and the reflexive-transitive closure). Not yet proved.
* Lean 4.36.0 checks the same calculus files as Lean 4.30.0-rc2.

## 3. Refinement gaps of `docs/EL-ALGORITHM-PROOF.md` section 6

1. Precomputed role closure: handled by the `role_supers` contract (it needs
   to contain only the direct super-roles; the queue does the rest), see
   section 5 on `build_idx`.
2. Conclusions applied immediately: the proof is about the translated code,
   which applies them immediately; no snapshot semantics is assumed.
3. Unseeded `⊥` context: the proof's closure statement is over the seeded
   contexts; `⊥` needs no seed unless it is an NF3 filler (C4).
4. Frontier batch, context-parallel engine, fresh witnesses: outside the
   proved loop (they run the old loop or the parallel engine).
5. Hash sets versus lists: the trait contracts are the abstraction function.

## 4. Proof status

Lean files (`lean-aeneas/ELCore/`):

| file | content | status |
|---|---|---|
| `Gen/Elcore.lean` | Aeneas output for `elcore.rs` (generated, do not edit) | generated, 76 definitions |
| `Abstract.lean` | abstract store `St`, `Good`, `ClosedMod`, `Inv`, `Fires`, `Grow`; `step_inv` (a step that keeps the store good, only extends it and fires the popped item's rules keeps the invariant); `final_exact` (invariant + empty queue + seeding ⇒ exact subsumers and inconsistency flag, via `entails_iff_materialized_on`) | compiles, no sorry |
| `Spec.lean` | the trait contracts `RulesOK`, `LabelsOK`, `LinksOK` (one Lean clause per Rust doc-comment contract); `loop_dspec` (partial-correctness rule for Aeneas `loop`); `saturate_loop_inv`: the translated `core_saturate` keeps `Inv` and returns with an empty queue, given `ArmsOK` | written, compiling |
| `Ops.lean` | `add_sub_ok`, `add_edge_ok` (about the translated `core_add_edge`), `push_prop_ok`; `foreach_spec`, the generic index-loop rule | written, compiling |
| `Arms.lean` | one lemma per rule block: NF1 (`addAll_loop_ok`, `sub_nf1_ok`), NF5, ⊥ over an edge, edge-side NF4 so far | in progress |

The main loop is proved for partial correctness (`dspec`: if it returns, the
result is right, and it does not panic); every inner loop and arm is proved
for total correctness (`spec`). Termination of the main loop is not claimed
here; it is the finite-fact-space argument of `ELWorklist.saturate_queue_nil`
and needs only that every id is below the symbol count.

## 5. What remains

1. Arms: NF2 (scan side, and the label-side binary search, which needs the
   sortedness clause of `RulesOK.nf2`), NF3, ⊥ back-propagation, NF4
   registration and sub-side join (`core_role_run_end`,
   `core_sub_nf4_group`), NF7 both positions, role lift; then `ArmsOK`.
2. The end-to-end statement for the Rust entry point: `init_state` and
   `seed_reflexive_edges` build an all-queued good store
   (`inv_of_all_queued`), and the readout of `classify_inner_mode_dense`.
3. `build_idx` against `RulesOK` (pool layout, role closure), `to_nf`,
   `flat_nf1.rs`, frontend clausification: not started.
4. `chain_consumer_automaton_clauses` refuse condition: not started.

## 6. Counterexamples

None so far.

## 7. Reproducing

```
# tools (under $HOME/opt): Charon at the commit in aeneas/charon-pin,
# nightly-2026-11-25, OCaml 5.3.0 via opam, Lean 4.36.0 via elan.
cd verify/elcore-charon && charon cargo --preset=aeneas --dest-file elcore.llbc
aeneas -backend lean -dest ../../lean-aeneas/ELCore elcore.llbc
cd ../../lean-aeneas && lake build
```
