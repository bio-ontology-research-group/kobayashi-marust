# Rust refinement of the ELC (EL++) route

Goal: a machine-checked proof that the Rust code that runs on KM's pure EL
route computes what the Lean model computes, so that the soundness,
completeness and termination theorems of `docs/EL-ALGORITHM-PROOF.md` apply to
the actual Rust output.

Status (2026-11-28, first session): **the serial rule loop that runs on the
pure EL route is proved.** `ELCore.core_saturate_exact`
(`lean-aeneas/ELCore/Main.lean`) is a Lean theorem about the Aeneas
translation of `engine/src/elcore.rs::core_saturate`: for trait instances
meeting the contracts, from a good, all-queued start store seeded on a
context set `U` that contains every NF3 filler, if the loop returns then it
did not panic, and for every `a ∈ U` and every `b`, `b` or `⊥` is in the
returned label of `a` exactly when the normal forms entail `a ⊑ b` (OWL-style
model semantics of `ELCompletion`), and `⊥ ∈ L(⊤)` exactly when they are
inconsistent. No `sorry`, no new axiom, no `native_decide`; `#print axioms`
(`ELCore/Axioms.lean`) lists only `propext`, `Classical.choice`,
`Quot.sound` for every theorem. What is trusted is in section 2; what is
left in section 5.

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
  `core_edge_bottom`, `core_edge_nf7_out`, `core_edge_nf7_in`,
  `core_edge_lift`, `core_fire_nf7`, `core_add_edge`) in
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
  contracts on the traits, including that they return without panicking on
  the ids the loop passes (all ids are interned symbols below the table
  width). This is the hash-set layer that no current Rust verifier models;
  it is reviewed, and the differential test compares the two loops.
* The Aeneas library axioms are not used: `#print axioms` shows none.
* One edit to the local Aeneas checkout: `AeneasMeta/Async.lean` no longer
  imports the test module `AeneasMeta.Async.Test` (it needs about 200
  threads, more than the strict overcommit limit on this machine allowed);
  a test file, no definitions used by the proof.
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

Lean files (`lean-aeneas/ELCore/`), all compiled with Lean 4.36.0 against
the Aeneas library at commit b434e6e8:

| file | content |
|---|---|
| `Gen/Elcore.lean` | Aeneas output for `elcore.rs` (generated; regenerate, do not edit) |
| `Abstract.lean` | abstract store `St`; `Good` (sound facts and propagations, queue ⊆ store), `ClosedMod` (closure modulo the queue, as `ELWorklist`), `Inv`, `Fires` (what one processed item must conclude), `Grow` (extension, new facts queued); `step_inv`; `inv_of_all_queued`; `final_exact` (invariant + empty queue + seeding ⇒ `entails_iff_materialized_on`, `unsat_iff_materialized_on`) |
| `Spec.lean` | trait contracts `RulesOK`, `LabelsOK`, `LinksOK`; `loop_dspec` (partial-correctness rule for Aeneas `loop`, by `loop.fixpoint_induct`); `saturate_loop_inv` (the translated main loop keeps `Inv` and monotonicity and returns with an empty queue, given `ArmsOK`) |
| `Ops.lean` | `add_sub_ok`, `add_edge_ok` (the translated `core_add_edge`), `push_prop_ok`; loop rules `foreach_spec`, `foreach_from_spec`, `foreach_jump_spec`; `incr_spec` |
| `Arms.lean` | one lemma per rule block: `sub_nf1_ok`, `fire_nf2_ok` (scan side `nf2_scan_ok`; label side `nf2_label_ok` with the binary search `nf2_search_ok` and run scan `nf2_fwd_ok`, using the sortedness clause), `sub_nf5_ok`, `sub_nf3_ok`, `sub_bottom_back_ok`, `sub_nf4_ok` (registration, `role_run_end_ok`, `nf4_group_ok`), `edge_nf4_ok`, `edge_bottom_ok`, `fire_nf7_ok`, `edge_nf7_out_ok`, `edge_lift_ok` |
| `SubArm.lean`, `EdgeArm.lean` | `sub_arm_ok`, `edge_nf7_in_ok`, `edge_arm_ok`, `armsOK`: each arm fires every rule instance of its item (`Fires`) |
| `Main.lean` | `core_saturate_exact` |
| `Axioms.lean` | `#print axioms` for every theorem above |

Rust functions covered by machine-checked proofs (of their Aeneas
translation): every function of `elcore.rs` (`core_saturate`,
`core_process_sub`, `core_process_edge`, `core_sub_nf1`, `core_fire_nf2`,
`core_sub_nf5`, `core_sub_nf3`, `core_sub_bottom_back`, `core_sub_nf4`,
`core_role_run_end`, `core_sub_nf4_group`, `core_edge_nf4`,
`core_edge_bottom`, `core_edge_nf7_out`, `core_edge_nf7_in`,
`core_edge_lift`, `core_fire_nf7`, `core_add_edge`). Partial correctness
for the main loop (it may run forever; it never returns a wrong store and
never panics), total correctness for everything inside one item.

Refinement gaps of `EL-ALGORITHM-PROOF.md` section 6, now: (1) role
closure: only the `role_supers` contract is used (direct NF6 super-roles,
chain conclusions contain themselves, everything is above `r`); (2)
immediate application: proved directly on the translated code; (3) the `⊥`
context: the theorem is for contexts in `U`, and needs every NF3 filler in
`U` (with `U` = concept names without `⊥`, this is C4's condition); (5)
hash sets: replaced by the contracts.

Rust change made for the proof (same rule instances, same fixpoint): the
NF7 second-position block copies the in-roles of `c` and, per composable
role, its parents (`in_roles_vec`, `parents_vec`) instead of collecting all
`(parent, role)` pairs into one vector first; the old form needed a bound on
the vector's length that the contracts cannot give. Differential unit test
`translated_core_loop_matches_the_legacy_loop_on_random_terminologies`
compares labels, edges and item counts with the old loop under both
worklist disciplines. The translated loop does not keep the per-rule scan
counters of `Prof` (only item and activation counts), so the seven unit
tests that assert scan counters (NF2 label-side join taken, frontier-batch
statistics, context-parallel counter parity) now run `run_legacy`, the
loop that still keeps them. Speed of the new loop on large ontologies has
not been measured yet; `KM_ELC_LEGACY_LOOP=1` selects the old loop for a
comparison.

## 5. What remains

1. The start store and the readout. `init_state` (`C ⊑ C`, `C ⊑ ⊤` for
   every concept but `⊥`) and `seed_reflexive_edges` build what
   `core_saturate_exact` assumes (good, every fact queued, seeded on `U`);
   argued, not proved. The row readout of `classify_inner_mode_dense`
   (`sub_super[c] \ {c, ⊤}`, flag `⊥ ∈ sub_super[⊤]`) is the reading whose
   exactness `ELWorklist.readSub_iff` proves from the same two facts; the
   Rust readout code itself is not translated.
2. `build_idx` against `RulesOK` (pool layout, NF2/NF4 sorting, role
   closure) and the trait impls against their contracts: trusted (section 2).
   Next candidate for translation: `build_idx` reads `Nfs` vectors only, but
   uses `HashMap` for `nf7_by_pair` and the role closure.
3. Termination of the main loop (a finite-fact measure as in
   `ELWorklist.saturate_queue_nil`; needs every id below the symbol count in
   the contracts).
4. `to_nf`, `flat_nf1.rs` fast paths, frontend EL clausification: not
   started (they work on strings, JSON and hash maps; the same pattern, a
   translatable core behind contracts, applies).
5. `chain_consumer_automaton_clauses` refuse condition: not started.
6. The proof lives on Lean 4.36.0; the main project is on 4.30.0-rc2. The
   shared calculus files are compiled by both; moving the main project to
   the newer toolchain would put everything in one build.

## 6. Counterexamples

None: the translated loop meets the model everywhere. One observation about
`build_idx` (not an answer change): its role-closure loop copies
`role_sub[sup]` only when `sup` is newly inserted into `role_sub[r]`, so with
`a ⊑ b`, `b ⊑ c` and `a` visited before `b`, `role_sub[a] = {a, b}` misses
`c`. The answers do not change, because the lifted `b`-edge is itself
queued and lifted to `c`, and the proof needs only the direct super-roles
(the `RulesOK.roles` contract). The doc comment "computed once ... closure"
overstates what the index holds.

## 7. Reproducing

```
# tools (under $HOME/opt): Aeneas b434e6e8, Charon d8d7ce8d (aeneas/charon-pin),
# rustup nightly-2026-11-25 for Charon, OCaml 5.3.0 via opam (gmp built
# under $HOME/opt/gmp), Lean 4.36.0 via elan; lean-aeneas/aeneas-lib is a
# symlink to $HOME/opt/aeneas/backends/lean.
cd verify/elcore-charon && CARGO_HOME=$HOME/opt/cargo-home charon cargo --preset=aeneas --dest-file elcore.llbc
cd ../.. && $HOME/opt/aeneas/bin/aeneas -backend lean -dest lean-aeneas/ELCore/Gen verify/elcore-charon/elcore.llbc
cd lean-aeneas && lake build ELCore.Main ELCore.Axioms
```
After any change to `elcore.rs`, regenerate `Gen/Elcore.lean` and rebuild:
the proofs refer to the generated definitions by name.
