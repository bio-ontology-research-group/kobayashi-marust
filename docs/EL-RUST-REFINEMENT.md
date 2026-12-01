# Rust refinement of the ELC (EL++) route

Goal: a machine-checked proof that the Rust code that runs on KM's pure EL
route computes what the Lean model computes, so that the soundness,
completeness and termination theorems of `docs/EL-ALGORITHM-PROOF.md` apply to
the actual Rust output.

Status (2026-11-30, eleventh session: **a per-run, Lean-proved,
fail-closed frontend check** (`km classify --el-front-checker`): a published
EL answer is proved exact against the parsed OWL source, not only against
the worker clauses (`ELFrontCheck.front_exact`, section 17); tenth session: the width and the context list are
computed by proved code (`setupcore::sc_setup`, `Join.setup_spec`), so
**`Join.route_setup_exact` states the bare EL route from the interned clause
rows to the published rows with no seeding or width hypothesis**, and the
index is built from `nf_all`'s vectors directly (no `Nfs` round trip),
section 16; ninth session: `build_idx`'s NF7 map, role closure
and reflexive list proved (`ix7_build`, `rolecore`), and **the bare EL
route from the interned clause rows to the published rows is one Lean
theorem, `Join.route_exact`** (section 15); eighth session: `to_nf`'s clause loop proved
(`NfCore.nf_all_exact`), the readout proved (`nf_row`, `nf_flag`), and the
end-to-end statement with its trusted list written, section 14; seventh session: `to_nf`'s shapes proved against the recogniser copy (`NfCore.classify_spec`) and the normal forms' exactness (`items_exact`), section 13; sixth session: `sh_type` total, recogniser copy in `lean-aeneas`, `build_idx`'s rule lists proved (`IdxCore`), section 12; earlier: third session; `goal/frontend-automata` merged at d74bca5c, see EL-ALGORITHM-PROOF.md for the role-automaton change): **the serial rule loop of the pure EL
route, and its start store, are proved with total correctness**, and since
the third session **the graph search behind every published row of the
flat fast paths** (`flat_nf1.rs`, `acyclic_nf1_taxonomy`) and the flat
direct route's disjointness screen are proved too (`engine/src/flatcore.rs`,
`lean-aeneas/FlatCore/`, section 9), and since the fourth session **the
sparse-Horn reader's rule rounds** (`engine/src/sparsecore.rs`,
`lean-aeneas/FlatCore/Sparse*.lean`, section 10), stated and proved against
the model `ELSparseHorn` itself: the flat-route models now compile inside
`lean-aeneas`, so the join to the algorithm-level theorems is a Lean theorem
(`sparse_rows_exact`, `row_iff_reached`), not a shared set description.
Since the fifth session (section 11) **the bare EL route runs the proved
serial loop by default** (the context-parallel engine is opt-in,
`KM_ELC_PAR_AUTO=1`; on the panel it was tuned on, serial loses no answer
and is 1.2% slower in total, section 8), and **the sparse-Horn reader's
union rounds and ABox typing loop are proved too** (`union_rows_exact`,
`type_spec`, `sparse_abox_exact`).

`ELCore.core_init_exact` (`lean-aeneas/ELCore/Init.lean`) is a Lean theorem
about the Aeneas translation of three functions of `engine/src/elcore.rs`, run
in sequence on an empty store: `core_seed_labels` (`C ⊑ C`, `C ⊑ ⊤`),
`core_seed_reflexive` (self-edges of the reflexive roles) and
`core_saturate` (the rule loop). For trait instances meeting the contracts,
the three return (the loop terminates), never panic, and for every seeded
context `a ≠ ⊥` and every `b`, `b` or `⊥` is in the returned label of `a`
exactly when the normal forms entail `a ⊑ b` (OWL-style model semantics of
`ELCompletion`); `⊥ ∈ L(⊤)` exactly when they are inconsistent.
`ELCore.core_saturate_exact` (`Main.lean`) is the same statement for the loop
alone from any good, all-queued start store. No `sorry`, no new axiom, no
`native_decide`; `#print axioms` (`ELCore/Axioms.lean`, 25 theorems) lists
only `propext`, `Classical.choice`, `Quot.sound`. What is trusted is in
section 2; what is left in section 5.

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
  The old loop stays for those modes. The context-parallel engine runs only
  on request (`KM_ELC_PAR_CTX=<n>`, or `KM_ELC_PAR_AUTO=1` for the former
  profile-tuned schedule; `orchestrate::elc_context_parallel_setting`).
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
* The trait implementations in `elcomplete.rs` (`CoreLabelsView`,
  `CoreLinksView`, about 110 lines of thin wrappers over `HashSet`,
  `ContextRoleMap` and the worklist) meet the contracts `LabelsOK W`,
  `LinksOK W` of `Spec.lean`. Since this session the contracts are required
  only for context ids below the table width `W` (the Rust vectors have
  length `W` and panic beyond it); the proof shows that the loop never passes
  a larger id (`Good.bnd`). Not proved: this is the hash-set layer that no
  current Rust verifier models. It is reviewed, and the differential test
  compares the translated loop with the old one.
* Since the ninth session every field of `RulesOK` and the reflexive-list
  hypotheses of `core_init_exact` are proved for the index
  (`Join.rulesOK`, `Join.refl_ok`, section 15), up to the slice conversions
  and the one-line delegations of the `CoreRules` impl (mirrored by the Lean
  instance `Join.IR`). Since the tenth session the context list's seeding
  conditions and the width (all of `RouteHyp`) are proved for what the Rust
  builds (`setupcore::sc_setup`, `Join.routeHyp_of`, section 16).
* Sparse-Horn rounds (section 10): the `SparseGraph` impl `SparseAdjacency`
  in `flat_nf1.rs` meets `SGOK`/`CommitOK` (`incoming` is the reversal of
  `outgoing`, `commit` pushes each pair to both), the conversion of the
  reader's `HashSet` of transitive roles to a `Vec`, and the reader's
  publication of `outgoing` (read by `flat_reach_row` through the
  `Vec<Vec<u32>>` impl of `FlatGraph`, as in section 9).
* Union rounds and ABox typing (section 11): the reader's start graph is
  the model's `baseGraph` (named edges and `Ai ⊑ D`), the conversion of
  each union to the conjunctive rule `(alternatives, Some(defined))`, the
  swapped `SparseAdjacency` (same twelve-line impl, fields exchanged), the
  per-individual driver (grouping the assertions, filling the stack with
  the individual's classes), and the reader's ABox guards (C5/C7 declines,
  hypotheses `hexs`, `hmix` of `sparse_abox_exact`).
* `to_nf` (sections 13, 14): since the eighth session the whole clause
  loop is proved (`NfCore.nf_all_exact`: shapes, emission, chains, pairing,
  vector-length bounds). Trusted: the interning and atom rows (`nf_atoms`),
  the `NfAux` impl `NfNames` (contract `AuxOK`: `nf_sort` permutes,
  `nf_aux` an injective function of the operand list with values at least
  2), and the hypothesis
  that no source concept is interned as `⊤`/`⊥` or collides with an
  auxiliary name (`Named`). (The wrapper's conversion of the vectors to
  `Nfs` is off the proved path since the tenth session: the index reads
  `nf_all`'s vectors, section 16.)
* Readout (section 14): the row filter and the inconsistency flag are
  proved (`nf_row`, `nf_flag`); trusted: copying each label's hash set into
  a slice, the id-to-name map (`it.name`, `⊥` printed as `owl:Nothing`),
  the keep test for empty rows (`is_internal_concept`), and the sort of the
  compact rows by name.
* The Aeneas library axioms are not used: `#print axioms` shows none.
* One edit to the local Aeneas checkout: `AeneasMeta/Async.lean` no longer
  imports the test module `AeneasMeta.Async.Test` (it needs about 200
  threads, more than the strict overcommit limit on this machine allowed);
  a test file, no definitions used by the proof.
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
   proved loop (they run the old loop or the parallel engine). Since the
   fifth session the context-parallel engine is off by default.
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
| `Measure.lean` | the termination measure `meas W σ` (unstored facts with ids below `W`, plus queue length); `meas_pop` (a pop lowers it by one), `meas_grow` (an arm keeps it) |
| `Main.lean` | `core_saturate_exact` (total) |
| `Init.lean` | `seed_labels_ok`, `seed_reflexive_ok`, `good_empty`, `core_init_exact` (empty store → seeding → loop → exact labels) |
| `Axioms.lean` | `#print axioms` for every theorem above |

Rust functions covered by machine-checked proofs (of their Aeneas
translation): every function of `elcore.rs` (`core_saturate`,
`core_process_sub`, `core_process_edge`, `core_sub_nf1`, `core_fire_nf2`,
`core_sub_nf5`, `core_sub_nf3`, `core_sub_bottom_back`, `core_sub_nf4`,
`core_role_run_end`, `core_sub_nf4_group`, `core_edge_nf4`,
`core_edge_bottom`, `core_edge_nf7_out`, `core_edge_nf7_in`,
`core_edge_lift`, `core_fire_nf7`, `core_add_edge`, and since the second
session `core_seed_labels`, `core_seed_reflexive`). Total correctness
throughout: the main loop terminates (`saturate_loop_inv` by
`loop.spec_decr_nat` on `meas W`; `Good` carries the bound that every stored
id is below `W`, `der_lt` shows derivations from contexts below `W` stay
below `W`, and `Grow.acct` says the queue grows by exactly the new facts).
`elcomplete::init_state` and `seed_reflexive_edges` now call the two
translated seeding functions (same order of insertions as before).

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

1. The row readout: since the eighth session the row filter and the flag
   are proved (`nf_row`, `nf_flag`, section 14); the label-to-slice copy and
   the id-to-name map stay trusted.
2. `build_idx`, `to_nf` against `RulesOK` and the input hypotheses: since
   the ninth session every `RulesOK` field and the reflexive list are proved
   (`Join.rulesOK`, `Join.refl_ok`, section 15), and since the tenth the
   seeding conditions and the width (`Join.routeHyp_of`, section 16).
3. The trait impls (`CoreLabelsView`, `CoreLinksView`) against `LabelsOK W`
   and `LinksOK W`: trusted (hash sets).
4. `to_nf` against `ELCommonSourceRecognizer`: proved since the eighth
   session (`NfCore.nf_all_exact`, section 14) against the recogniser copy;
   the copy's agreement with the original on which sources are accepted is a
   text check (section 12).
5. `flat_nf1.rs` fast paths: since the third session their graph searches
   are proved (section 9): every published row of a reachability graph
   (flat direct route, sparse-Horn reader), the flat direct route's
   disjointness screen and its small-graph rows, and the rows of
   `acyclic_nf1_taxonomy`. Since the fourth session the sparse-Horn rule
   rounds are proved too (section 10). Not proved: the OWL line readers
   that build the graph and the rule lists (string parsing, interning of
   IRIs to ids), the empty-taxonomy screens (`pure_leaf_source_screen`,
   `positive_abox_empty_taxonomy_screen`: pure line grammar over strings,
   which Aeneas does not model; the model `ELEmptyTaxonomy.screenAxiom` is
   over parsed axioms, so a proof needs a verified line parser first), the
   sparse-Horn reader's nominal check (model `ELSparseHornNominal`), the
   per-individual driver of the ABox typing (grouping the assertions by
   individual, filling the stack), the reversal of the graph for the disjointness
   screen (`incoming`, five lines), the per-subject driver loops
   (generation threading, sort, emit). The frontend EL clausification and
   the context-parallel engine (`run_context_parallel`, see section 8)
   remain outside the proof. The parallel engine no longer answers by
   default (fifth session, section 8): it runs only under
   `KM_ELC_PAR_CTX=<n>` or `KM_ELC_PAR_AUTO=1`. Since the fifth session the
   union rounds and the ABox typing loop are proved (section 11); the
   nominal check (`redundant_nominals`: a string comparison of each
   enumerated individual's explicit types, model `ELSparseHornNominal`)
   is not.
6. The `chain_consumer_automaton_clauses` refuse condition: moved to the
   frontend-automata work (another branch).
7. The proof lives on Lean 4.36.0; the main project is on 4.30.0-rc2. The
   shared calculus files are compiled by both: since the fourth session
   also `ELFlatDirect`, `ELSparseHorn`, `ELSparseHornUnion`,
   `ELSparseHornABox`, `ELEmptyTaxonomy` and their import closure
   (`ELCompletion`, `ELTaxonomyEdgeElision`, `ELFlatNF1`, `ELAcyclicNF1`,
   `OWL.Fragment`, `OWL.Semantics`; none imports Mathlib), all unchanged,
   with the same `#print axioms` under both toolchains. The ELCore link to
   `ELCompletion` was already a theorem; the flat-route link is one now
   (section 10). Still a link by description: the main project's
   recognizer `ELCommonSourceRecognizer` and the OWL-level
   `kmClassify` chain (their import closure reaches `KMCommonRoutingSource`,
   not tried under 4.36), so `to_nf`'s output and the OWL source are joined
   to `ELCompletion` by the hand comparison of item 4. Fifth session: tried.
   With the recognizer added to the `lean-aeneas` library (and
   `globs := #[.andSubmodules ContextCalculus]`), its import closure (207
   files, 80 000 lines) mostly compiles under 4.36, but at least 11 shared
   files fail: `ELNormalization`, `Hypertableau`, `CBALCEncoding` (3 `simpa`
   closings that 4.36 no longer accepts by unfolding; one-line fixes, `exact`
   or `simp only …; exact`), then `HypertableauConceptRenaming`,
   `ELRawNormalization`, `HypertableauSkolemDefinerProjection`,
   `HypertableauEqualityModel`, `HypertableauRefutationCertificate`,
   `CBEqEncoding`, `HypertableauBlockingCertificate`,
   `HypertableauPreprocessing` (unsolved goals and `simpa` mismatches; two
   of these runs also hit memory limits). Fixing them means editing shared
   main-project sources and rechecking them under 4.30; not done (the probe
   edits were reverted). Failed list:
   `$HOME/tmp/el-refine/logs/probe5-failed.txt`.

## 6. Counterexamples

1. **`A ⊑ ∃R.⊥` left `A` satisfiable** (fixed). `to_nf` turned the two
   skolem halves `A(x) → R(x, f(x))`, `A(x) → ⊥(f(x))` into the NF3 clause
   `A ⊑ ∃R.⊥`. The `⊥` context is never seeded (`init_state` skips it), so
   `⊥ ∉ L(⊥)` and the ⊥-edge rule never fired for the edge `(A, R, ⊥)`; `A`
   and every subclass stayed satisfiable, under the new and the old loop.
   The Lean model (`ELCompletion`) derives `A ⊑ ⊥` (`Sub.refl ⊥` then
   `bottomEdge`), and the proof's hypothesis "every NF3 filler is a seeded
   context other than `⊥`" exposed the gap. Input: the elc worker JSON
   `{"clauses":[{"body":[A(x)],"head":[r(x,f_A(x))]},{"body":[A(x)],"head":[⊥(f_A(x))]},{"body":[B(x)],"head":[A(x)]}]}`
   (concept name `"⊥"`, i.e. `\u22a5`). The OWL frontend does not emit it
   (it names `⊥` through a fresh `Q ⊑ ⊥`), so `km classify` on
   `SubClassOf(:A ObjectSomeValuesFrom(:r owl:Nothing))` was already right;
   direct worker input was wrong. Fix: `to_nf` reads an existential with
   filler `⊥` as `A ⊑ ⊥` (NF5). Test:
   `existential_with_bottom_filler_makes_the_subject_unsatisfiable`.
2. Observation, not an answer change: `build_idx`'s role-closure loop copies
   `role_sub[sup]` only when `sup` is newly inserted into `role_sub[r]`, so
   with `a ⊑ b`, `b ⊑ c` and `a` visited before `b`, `role_sub[a] = {a, b}`
   misses `c`. The answers do not change, because the lifted `b`-edge is
   itself queued and lifted to `c`, and the proof needs only the direct
   super-roles (the `RulesOK.roles` contract). The doc comment "computed
   once ... closure" overstates what the index holds.
3. Third session (flat searches): no answer-changing mismatch. The five
   former searches computed the same sets as the proved one; the old
   disjointness screen allocated two `n`-length tables per disjoint pair
   (quadratic on many pairs), the new one reuses two tables with
   generations.

4. Fourth session (sparse-Horn rounds): no answer-changing mismatch. The
   proved rounds compute the same per-round edge sets as the former loop
   (differential test, 400 random rule sets; byte-identical output on the
   25 corpus files that take the route).

5. Seventh session (`to_nf`): **a Skolem function shared by two
   existentials lost consequences** (fixed by declining). The former
   pairing per (subject, function), last half wins, read
   `A(x) → R(x,f(x))`, `A(x) → B(f(x))`, `C(x) → S(x,f(x))` as
   `A ⊑ ∃R.B`, `C ⊑ ∃S.⊤`; the source (one function `f`) also entails
   `E ⊑ D` from `E ⊑ A`, `E ⊑ C`, `S(x,y) ∧ B(y) → D(x)`. Direct worker
   input only (the frontend gives each existential its own function; no
   corpus output changed). Test
   `a_skolem_function_shared_by_two_subjects_declines`; section 13.

## 8. Speed

Measured 2026-11-28 with a release `km classify` (built from commit
`af8b5a13`, same loop as now), serial completion (`KM_ELC_PAR_CTX=0`),
120 s limit, cores 12-23 of the workstation, comparing the `KM_ELC_TIMING`
`saturate` lap with and without `KM_ELC_LEGACY_LOOP=1`, best of two runs per
arm, interleaved. Script: `tools/bench.py` (scans the largest corpus files,
keeps the first 20 whose route is `elc`). Of the 122 largest files of
`v150-corpus/files` scanned, only 22 route to `elc`; most large EL files take
the `flat_nf1` fast path, which does not run this loop.

| | translated loop | legacy loop |
|---|---|---|
| 20 files, saturation total | 16.9 s | 18.0 s (new is 6% faster) |
| largest (ore_ont_12898) | 11.8 s | 12.3 s |
| next (ore_ont_12351, 2486) | 1.95 s, 0.58 s | 2.08 s, 0.99 s |

Per-file ratios range from 0.55 to 1.33, the high end only on runs under
0.25 s (timer noise). The output file is byte-identical between the two
loops on all 20. No optimisation was needed. On the bare EL route with at
least 20 000 classes the default schedule is the context-parallel engine,
which this comparison (and the proof) does not cover.

Speed of the flat searches (2026-11-28, third session): release `km
classify`, old binary built from `af8b5a13` against new from `f94560a9`,
full wall time, best of two interleaved runs per arm, 120 s limit, cores
12-23, `tools/bench_flat.py`. Files: the 51 files among the 122 largest of
`v150-corpus/files` that route to `flat_nf1`, plus the 22 that route to
`elc` (where `acyclic_nf1_taxonomy` may answer).

| | old | new |
|---|---|---|
| 51 flat files, total | 358.3 s | 359.5 s (+0.3%) |
| 22 elc files, total | 165.2 s | 163.6 s (-1.0%) |
| largest (ore_ont_12898, elc) | 55.5 s | 54.3 s |
| worst single file (ore_ont_14459) | 19.3 s, rerun 20.2 s | 21.3 s, rerun 21.0 s (+4% on rerun) |

Output byte-identical (md5) on all 73 files. ore_ont_16008 showed +10.7%
in the first pass and -1.1% on rerun (run-to-run noise of about 2 s).

Context-parallel engine versus the proved serial loop (2026-11-28, third
session; release `km` from d74bca5c; `tools/bench_flat.py` with the arms
`KM_ELC_PAR_CTX=0` and the default): on the 22 `elc`-routed files above
and the three further corpus files of the right shape for the parallel gate
(8-12 object properties, at least 20 000 existentials, under 64 MB:
ore_ont_11460, 762, 4604), the default schedule and forced serial differ by
-5% to +1.3% per file, total 0.998, outputs byte-identical. The gate
(`routing::elc_context_parallel_workers`: 100 000-400 000 logical axioms,
20 000 classes and existentials, 8-12 object properties, at most 32 chain
axioms) says in its comment that it admits no member of the 592-profile
corpus outside the measured panel, and none of these files showed a gain.
**Corrected in the fourth session:** that reading of the gate is wrong.
The narrow bounds quoted above are those of the `v153` routing policy; the
default policy is `General` (`routing::routing_policy`, unless
`KM_ROUTING_POLICY=v153`), under which `elc_context_parallel_workers` arms
the context-parallel engine for every source-EL terminology without ABox
with at least 20 000 classes when at least four cores are available.
Instrumented (`KM_ELC_TIMING` now prints `engine=serial` or
`engine=context_parallel workers=N` before saturation;
`$HOME/tmp/el-refine/engine_check.py`) on the 33 corpus files of at least
32 MB that route to `elc`, plus ore_ont_11460 and ore_ont_4604, under cores
12-23: 15 run the context-parallel engine with 8 workers (ore_ont_15976,
16596, 7908, 12387, 3274, 12087, 7370, 8671, 7340, 2082, 11899, 11315,
5566, 9413, 8982), 16 the proved serial loop, 4 print no engine line (they
answer before the completion: ore_ont_16586, 12567, 11460, 4604). So the
default corpus answers of those 15 files come from the unproved parallel
engine (the earlier comparison found its outputs byte-identical to forced
serial). Forcing the serial loop on them (`tools/bench_flat.py`, release
`km` from 7855b677, arms `KM_ELC_PAR_CTX=0` and the default, best of two
interleaved runs, cores 12-23):

| | forced serial (proved loop) | default (context-parallel, 8 workers) |
|---|---|---|
| 15 files, total | 62.7 s | 62.4 s |
| per file | 3.1-4.9 s | ratio 0.96-1.07 |

Outputs byte-identical on all 15. On this corpus the parallel engine buys
nothing (0.5% in total), so routing these files through the proved serial
loop would make every `elc` answer of the corpus come from proved code at
no measurable cost. Not changed in the fourth session: the gate is
another branch's policy, tuned on a panel that is not in this corpus.

**Decided in the fifth session: the proved serial loop is the default.**
The gate's evidence is `results/benchmarks/2026-09-03-v14-elc-context-parallel.md`
and `…-elc-context-parallel-routing/` (IBEX, Xeon Gold 6248, 480 s: 18
ontologies, serial against 2, 4, 8 workers; geometric-mean wall ratio 0.858
at 8 workers, four "strict recoveries" against the external targets) plus
`…-elc-wide-role-routing/` (ore_ont_7567). Those 19 files are all in
`v150-corpus/files`. Rerun here (release `km` from 7855b677, cores 12-23,
120 s limit, `tools/bench_flat.py`, arms `KM_ELC_PAR_CTX=0` and the
default; two interleaved runs per arm, the 11 files where the default armed
the parallel engine rerun twice more): every run of both arms answered
(exit 0, at most 5.1 s), outputs byte-identical (md5) on all 19. Under the
current default policy only 11 of the 19 still run the parallel engine (2
run the serial loop, 6 answer before the completion: the flat routes now
take them).

| | forced serial (proved) | former default |
|---|---|---|
| 19 panel files, sum of best walls | 56.7 s | 56.0 s (serial +1.2%) |
| sum of median walls | 58.8 s | 58.1 s (+1.3%) |
| the 11 files that ran the parallel engine | 40.8 s | 40.6 s (+0.5%) |
| per file (best of runs) | ratio serial/default 0.97-1.09 | |

The largest per-file ratios (1.09) are on files that never reach the
completion (both arms run the same code: noise of this size). The gate's
8-worker gain of 14% on IBEX was in whole-process wall at 1.5-4.2 s; here
the completion is a small share of the wall and the gain does not show.
Serial loses no answer within 120 s and costs 1.2% in total (below the 10%
bound set for the decision), so the bare EL route now runs the proved loop
unless `KM_ELC_PAR_AUTO=1` (the former schedule) or `KM_ELC_PAR_CTX=<n>` is
set (section 11). Raw runs: `$HOME/tmp/el-refine/bench-panel.jsonl`,
`bench-panel2.jsonl`; engine per file: `logs/panel-engine.txt`.

Sparse-Horn rounds (2026-11-28, fourth session): release `km classify`,
old binary built from d74bca5c, new from 6007c592 (first version) and
7855b677 (first operand searched straight into the common table), 120 s
limit, cores 12-23, `tools/bench_flat.py` (two interleaved runs per arm,
best of two). Files: the 25 corpus files that take the route
`sparse_horn_taxonomy` (found by `KM_TIMING` on all 156 corpus files of at
least 32 MB; two 550-580 MB files gave no route within 40 s and were not
checked further). None has a union definition, so all 25 run the proved
rounds; only ore_ont_762 (31 204 conjunctions, 831 existential-left rules)
and ore_ont_3377 (71, 2) have many rules, most have none.

| | old | new |
|---|---|---|
| 25 files, total (6007c592) | 225.5 s | 227.3 s (+0.8%) |
| 25 files, total (7855b677, final) | 224.8 s | 227.2 s (+1.1%) |
| ore_ont_762, output to `/dev/null`, three runs each (7855b677) | 11.1-11.4 s | 11.6-11.9 s (+4%) |
| ore_ont_3377, same (7855b677) | 4.20-4.28 s | 4.04-4.22 s (-3%) |

Output byte-identical (md5) on all 25, for both versions. Single-file
ratios in the bench with output to a file ranged 0.91-1.10 (first version)
and 0.94-1.13 (final); the 1.13 is ore_ont_11739, which has no rules (the
rounds do no work there) and whose repeated runs of the same binary took
3.3 s to 11.1 s (file-system noise); ore_ont_762 and 3377 came out at 1.07
in that run and at +4% and -3% in the repeated runs to `/dev/null`.

## 7. Reproducing

```
# tools (under $HOME/opt): Aeneas b434e6e8, Charon d8d7ce8d (aeneas/charon-pin),
# rustup nightly-2026-11-25 for Charon, OCaml 5.3.0 via opam (gmp built
# under $HOME/opt/gmp), Lean 4.36.0 via elan; lean-aeneas/aeneas-lib is a
# symlink to $HOME/opt/aeneas/backends/lean.
cd verify/elcore-charon && PATH=$HOME/opt/aeneas/charon/bin:$PATH CARGO_HOME=$HOME/opt/cargo-home charon cargo --preset=aeneas --dest-file elcore.llbc
cd ../.. && $HOME/opt/aeneas/bin/aeneas -backend lean -dest lean-aeneas/ELCore/Gen verify/elcore-charon/elcore.llbc
cd lean-aeneas && lake build ELCore.Init ELCore.Axioms
# the flat searches
cd ../verify/flatcore-charon && PATH=$HOME/opt/aeneas/charon/bin:$PATH CARGO_HOME=$HOME/opt/cargo-home charon cargo --preset=aeneas --dest-file flatcore.llbc
cd ../.. && $HOME/opt/aeneas/bin/aeneas -backend lean -dest lean-aeneas/FlatCore/Gen verify/flatcore-charon/flatcore.llbc
cd lean-aeneas && lake build FlatCore.Axioms
# (the same Charon crate now also includes engine/src/sparsecore.rs; the
# sparse-Horn proofs are FlatCore/Sparse*.lean and FlatCore/Link.lean, and
# lake builds ContextCalculus.ELSparseHorn etc. from ../lean)
```
After any change to `elcore.rs`, regenerate `Gen/Elcore.lean` and rebuild:
the proofs refer to the generated definitions by name.

## 9. The flat route's searches (`flatcore.rs`, third session)

Every published row of the flat fast paths is one graph search: the classes
strictly reachable from the subject in the subclass graph, minus the
subject. That search was written out four times (the streamed serializer
`GroupedJsonTaxonomy::try_for_each_pair`, the `TaxonomyRows` conversion in
`orchestrate/mod.rs`, the small-graph rows of `flat_nf1::classify_reader`,
and, as a reverse-topological union, `elcomplete::acyclic_nf1_taxonomy`);
the disjointness screen of `classify_reader` was a fifth. All five now call
`engine/src/flatcore.rs`, which is in the Aeneas subset (a reused stack and
output buffer with explicit depth instead of `Vec::pop`, generation marks):

* `flat_reach_row(g, source, seen, gen, stack, out) -> (gen', k)`;
* `flat_common_reach(g, a, b, seen_a, gen_a, seen_b, gen_b, stack, out)
  -> (gen_a', gen_b', common)`, run on the reversed graph;
* helpers `flat_buf_put`, `flat_next_gen` (clears the marks when the
  counter would wrap), `flat_push_succ`, `flat_search`.

The graph is behind a one-method trait `FlatGraph` (`succ(v)`); its impl on
`Vec<Vec<u32>>` is `&self[v as usize]`. Charon crate
`verify/flatcore-charon/`, generated Lean `lean-aeneas/FlatCore/Gen/`,
proofs `lean-aeneas/FlatCore/` (lib `FlatCore`, same Lean 4.36.0 project).

| theorem (`FlatCore.`) | plain statement |
|---|---|
| `buf_put_spec`, `push_succ_loop_spec`, `push_succ_spec` | a buffer write at depth `i` and a push of a successor list do what the list view `take depth` says |
| `search_loop_spec` | the search loop keeps `SInv`: marks only below `gen`, the source marked, everything on the stack and in the output strictly reachable, the output exactly the marked non-source classes and duplicate-free, every marked class's successors marked or on the stack, and the budget `sp + Σ unmarked (deg + 1) ≤ edges + n`; it terminates (measure: stack depth plus that sum) |
| `search_spec` | from a table without the mark: afterwards the marked classes are exactly the source and the classes reachable from it, and `out[..k]` lists exactly the classes `x ≠ source` strictly reachable from it, each once |
| `next_gen_spec` | the new generation is above every mark (also across the wrap) |
| `reach_row_spec` | **`flat_reach_row`**: under "every mark ≤ gen", returns, keeps that invariant for the new generation, and `out[..k]` is exactly `{x ≠ source : source →⁺ x}`, duplicate-free |
| `common_reach_spec` | **`flat_common_reach`**: returns `true` exactly when some `x` has `a →* x` and `b →* x` |

Hypotheses: the `FlatGraph` contract (`GraphOK`: for `v < n`, `succ(v)` is
the list `S v`, all below `n`), the mark tables of length `n`, the source
ids below `n`, and `edges + n ≤ usize::MAX` (stack depth cannot overflow).
Total correctness, no `sorry`, `#print axioms` (`FlatCore/Axioms.lean`, 8
theorems): `propext`, `Classical.choice`, `Quot.sound`.

How this joins the Lean models: `ELFlatDirect.flatDirect_exact`,
`ELSparseHorn*.…_exact` and `ELAcyclicNF1.acyclicNF1_exact` are stated
about a row that is "the classes strictly reachable from the subject, minus
the subject" (`mem_reached_iff`, `mem_closure_iff`). `reach_row_spec` proves
the Rust row is exactly that set. Since the fourth session this is one Lean
theorem: `FlatCore.row_iff_reached` (`FlatCore/Link.lean`) proves, inside
`lean-aeneas` where `ELFlatDirect.lean` is now compiled, that the row of
`reach_row_spec` (`x ≠ a ∧ a →⁺ x` on successor lists `S` of an edge list
`E` on `0..n`) is membership in the model's `ELFlatDirect.reached E a`.
Outside: the interning of IRIs to ids (`flatDirect` is stated over IRIs). Likewise the disjointness screen's decline
condition "a common descendant" is `common_reach_spec` on the reversed
graph. Trusted on this path: the `Vec<Vec<u32>>` impl of `FlatGraph`, the
reversal building `incoming`, the driver loops (thread the generation,
sort `out[..k]`, emit), and Charon/Aeneas/rustc as in section 2.

Change in behaviour: none intended. `acyclic_nf1_taxonomy` keeps its Kahn
cycle screen (a cycle still declines), but its rows now come from the
search instead of the reverse-topological union; the search is exact on any
graph, so the rows no longer depend on the topological order (the model
row `closure` is `Plus x t`; on the acyclic graphs the screen admits, that
equals the search's `t ≠ x ∧ Plus x t`, and on any graph the reading
`d = c ∨ d ∈ row c` is the same for both). Differential
unit tests: `flatcore_tests::flat_reach_row_matches_naive_reachability_across_generation_wrap`
and `flat_common_reach_matches_naive_common_descendant` (random graphs,
generation wrap, dirty reused buffers).

## 10. The sparse-Horn rounds (`sparsecore.rs`, fourth session)

`classify_sparse_horn_reader` (route `sparse_horn_taxonomy`) saturates a
named Horn layer on the class graph in rounds: conjunctive rules
`B1 ⊓ … ⊓ Bn ⊑ H` (and headless ones from disjointness, which decline),
existential-left rules `∃r.F ⊑ H` (through chains of existential edges for a
transitive `r`), mixed definitions `H ≡ N1 ⊓ … ⊓ ∃r1.F1 ⊓ …`. Those rounds
are now `engine/src/sparsecore.rs::sh_saturate`, in the Aeneas subset (bool
tables of length `n` filled per search instead of a fresh `vec![false; n]`
per search; one depth-first closure `sh_close` for every downward search,
seeded from a stack; the round's new edges collected in one `Vec`), and the
reader calls it whenever no union definition is present. The graph is
behind the trait `SparseGraph` (`pred(v)`, `commit(adds)`); its impl
`SparseAdjacency` in `flat_nf1.rs` (twelve lines: `incoming[v]`; sort,
dedup, push to both tables, clear) is trusted. Charon crate: the same
`verify/flatcore-charon/` (it now also includes `sparsecore.rs`, so
`FlatCore/Gen/Flatcore.lean` holds both modules; the flatcore definitions
came out unchanged).

| theorem (`FlatCore.`) | plain statement |
|---|---|
| `fill_spec`, `and_spec`, `mem_spec`, `any_spec` | the table helpers do what their names say |
| `close_spec` | from a table closed under the graph, `sh_close` marks exactly the old marks and everything reachable from the start stack; the result is closed (total: measure `2·sp + 2·Σ unmarked (deg + 1)`) |
| `reach_to_spec` | `sh_reach_to` marks exactly the classes reachable from the target (on the reversed graph: those reaching it) |
| `seed_spec`, `emit_spec` | the seed stack is exactly the subjects of the matching existential edges; `sh_emit` appends exactly the pairs `(x, head)` with `common[x]`, not `reach[x]` |
| `has_target_spec` | `sh_has_target` marks exactly the `x < n` with the model's `ELSparseHorn.hasTarget sh E role filler x` (the transitive case: the seed-and-close loop terminates, measure `2·unmarked + more`, and its fixpoint is the chain-graph reachability of the model) |
| `reach_all_spec` | `common[x]` iff `x` reaches every class of the body |
| `round_horn_loop_spec`, `round_exr_loop_spec`, `mixed_ex_loop_spec`, `round_mixed_loop_spec` | per rule kind, the appended pairs are exactly that kind's part of the model's `additions`; no headless rule fires when the horn loop answers |
| `round_spec` | **one round**: from an empty `adds`, either a clash, or `clash sh E = false` and `adds` lists exactly the members of `ELSparseHorn.additions sh E` (`mem_additions_shOf`, `clash_shOf`) |
| `saturate_spec` | **`sh_saturate`** (partial correctness): if it returns `true`, the final graph's edge list `E` contains the start edges, every edge is sound in every model of the rule set (`additions_sound`), and `additions sh E = []`, `clash sh E = false` |
| `sparse_rows_exact` | on such a graph, with successor lists `S` of `E`, `a = b ∨ (b ≠ a ∧ a →⁺ b)` (the reading of the row `reach_row_spec` proves `flat_reach_row` lists) is exactly `ELSparseHorn.Entails sh a b` (`canon_sat` of the model) |
| `sparse_consistent` | then the rule set has a model with every class non-empty |
| `row_iff_reached` | the row of `reach_row_spec` is exactly the model row `ELFlatDirect.reached E a` |

`sh = shOf n E0 ex trans horn exr mixed` is the model rule set read off the
Rust slices (`V = 0..n`, `E0` the start graph). Hypotheses: the
`SparseGraph` contracts `SGOK` (for `v < n`, `pred(v)` returns a list whose
members are exactly the `u` with `(u, v) ∈ E`, all ids below `n`, and the
lists' total length plus `n` plus the number of existential edges fits a
`usize`) and `CommitOK` (`commit` makes the edge set `E ∪ adds` and returns
`adds` empty); `SRulesOK` (every id below `n`, `n ≤ 2^32`, `(#rules)·n` fits
a `usize`: each round appends at most `n` pairs per rule); the model's
`WF` (conjunctive bodies non-empty: the parser gives at least two operands,
`debug_assert` in the reader; mixed rules with an operand: the reader
declines otherwise). No `sorry`, no new axiom; `#print axioms`
(`FlatCore/Axioms.lean`): `propext`, `Classical.choice`, `Quot.sound`.

Termination of the round loop: `saturate_total_spec` (`SparseTotal.lean`,
total correctness, measure: pairs of classes below `n` not connected in the
graph; every round that goes on adds an unconnected pair, so at most `n²`
rounds). Not covered: the line reader that builds the rule lists and the
graph; the interning; the union rounds, ABox typing and nominal check that
follow.

Change in behaviour: none intended. The rule instances and the per-round
edge sets are those of the former loop (now `sparse_rounds_legacy`, still
used for unions). Differential unit test
`sparsecore_rounds_match_the_legacy_rounds_on_random_rule_sets` (400 random
rule sets with transitive roles, headless rules and mixed rules; same clash
verdict and the same final graph); the existing sparse-Horn unit tests pass.

## 11. Fifth session: proved serial default, union rounds, ABox typing

**Serial loop by default.** Published bare-EL answers now come from the
proved loop: without a request `orchestrate::elc_context_parallel_setting`
returns `None` (serial), `KM_ELC_PAR_AUTO=1` restores the profile-tuned
schedule, and an explicit `KM_ELC_PAR_CTX=<n>` still wins. Unit test
`the_bare_el_route_runs_the_proved_serial_loop_by_default`; numbers in
section 8 (panel of the gate).

**Union rounds** (`flat_nf1::sparse_union_rounds`). With a union definition
the reader has no conjunctive, mixed or existential-left rule (it declines
otherwise), and a round adds `D ⊑ X` for every `X` that every alternative
reaches and `D` does not. On the reversed graph that is the conjunctive rule
`A1 ⊓ … ⊓ An ⊑ D` (`X` reaches every `Ai` there, not `D`). So the reader now
calls the proved `sh_saturate` on the swapped adjacency (`pred` = the
forward lists) with one conjunctive rule per union and nothing else; no
new Rust core code. `FlatCore.union_rows_exact` (`FlatCore/SparseUnion.lean`):
if that call answers, the forward graph (swap of the final edge list) has
rows whose reading `a = b ∨ (b ≠ a ∧ a →⁺ b)` is exactly
`ELSparseHornUnion.Entails`. Soundness by the complement model (`¬ M.c X x`
turns every union model into a model of the reversed conjunctive rules, the
start edges reversed); completeness by the model's own `counter_sat`. The
former loop (`sparse_rounds_legacy`) is now test-only, the reference of
`union_rounds_on_the_reversed_graph_match_the_legacy_union_rounds` (400
random graphs with unions: same final graph).

**ABox typing** (`sparsecore::sh_type`, with `sh_all_marked`,
`sh_type_push`, `sh_type_horn`, `sh_type_mixed`, `sh_type_heads`,
`sh_type_clash`; one function per rule kind because Aeneas could not join
the borrow contexts of the inline form). From a table without marks and the
asserted classes on the stack: close under the forward graph (`sh_close` on
the `Vec<Vec<u32>>` `FlatGraph`), push the heads of fired conjunctive rules
and existential-free mixed rules, repeat while something was pushed, then
check the headless rules. `FlatCore/SparseType.lean`:

| theorem (`FlatCore.`) | plain statement |
|---|---|
| `all_marked_spec` | `sh_all_marked` is "every class of the list is marked" |
| `type_heads_spec` | the scan pushes heads below `n`; if it pushes nothing, every conjunctive rule with a head and every existential-free mixed rule is satisfied by the marks |
| `type_clash_spec` | `false` only when no headless rule has its body marked |
| `type_spec` | **`sh_type`** (total correctness, sixth session): it returns, and if it returns `true`, the marks contain the asserted classes, are closed under the graph and the rules, and no headless rule fires (`TypePost`) |
| `type_tyClosed` | such a table is the model's `TyClosed` type without clash (on successor lists of the final graph `E`) |
| `sparse_abox_exact` | after the proved rounds (`SatPost`), with a `TypePost` table for every individual with a class assertion: the rule set with the ABox has the model `aboxModel` of `ELSparseHornABox` (so `consistent: true` is right), and the published reading of the rows is exactly `EntailsA` |

Hypotheses as in section 10, plus: rule classes below `n` (`TRulesOK`) and
`sp + #rules + edges + n < usize::MAX`. Differential test
`sh_type_matches_the_legacy_abox_typing_loop` (600 random cases, reused
buffers, clash and non-clash). Since the sixth session `type_spec` is total
(`WP.spec`): the scan specs carry `Fresh` (every pushed head is unmarked),
the next closure marks them, so the number of unmarked classes below `n`
drops each round.

Speed (release `km`, old from 7855b677, new from 95e30e8e, 120 s limit,
cores 12-23, `tools/bench_flat.py`, best of two interleaved runs): on the
25 corpus files of the route `sparse_horn_taxonomy`, 225.7 s old, 227.9 s
new (+1.0%, single files 0.985-1.057; the 1.057 is ore_ont_1559, which has
neither assertions nor unions, so it runs no changed code); output
byte-identical (md5) on all 25. The six that run the ABox typing
(ore_ont_3377, 3560, 5519, 6477, 6948, 9809; up to 214 804 class
assertions): 22.3 s old, 22.5 s new. No corpus file of this route has a
union definition, so the union path has no corpus measurement (a synthetic
35 MB file with 30 unions did not reach this route; its work per round is
the same searches as before). With the new default, `engine_check.py`
shows `engine=serial` on all 13 panel files that reach the completion.

Full engine suite (`cargo test --release --no-fail-fast`, at 14b69be3):
3 898 passed, 21 failed, 12 ignored. The 21 are 18 in
`tableau::hypertableau::tests`, 2 in `tableau::tests`, 1 in
`cli::cb_derivation_candidate_tests`; every one panics because a real Lean
checker is not configured in this environment ("requires
KM_HT_LEAN_…_CHECKER", "requires the real Lean checker"), in files this
session did not change (the diff since db7b7445 touches only
`sparsecore.rs`, `orchestrate/flat_nf1.rs`, `orchestrate/mod.rs`). Not rerun
at the base commit. List: `$HOME/tmp/el-refine/logs/s5-failed.txt`.

No `sorry`, no new axiom, no `native_decide`; `#print axioms`
(`FlatCore/Axioms.lean`, now 34 theorems): `propext`, `Classical.choice`,
`Quot.sound`.


## 12. Sixth session: `sh_type` total, the recogniser copy

**`sh_type` total.** `FlatCore.type_spec` is now a total-correctness
theorem (`WP.spec`, `loop.spec_decr_nat`): the scan specs
(`type_push_spec`, `type_horn_spec`, `type_mixed_spec`, `type_heads_spec`)
also return `Fresh` (every head pushed onto the stack was unmarked when it
was pushed); the next `sh_close` marks every stack entry, so the number of
unmarked classes below `n` (`unmT`) drops on every turn of the outer loop.
The round loop `sh_saturate` was already total (`saturate_total_spec`,
fourth session). So every proved function of `flatcore.rs` and
`sparsecore.rs` now has a total-correctness theorem. No Rust change.

**The recogniser in `lean-aeneas` (item 5 of the task list).** The main
project's recogniser of the common clause source,
`ELCommonSourceRecognizer` (`recognizeEL`, with `recognizeEL_entails_iff`
and `recognizeEL_unsat_iff`), imports `KMCommonRoutingSource`, whose closure
does not compile under 4.36 (section 5, item 7). The recogniser itself needs
only `Basic`, `CheckerTerm` (both compile unchanged under 4.36),
`ELCompletion` and the two definitions `Entails`, `Unsatisfiable` of
`KMCommonRoutingSource`. So, without editing any shared file:

* `lean/ContextCalculus/ELCommonSourceRecognizerCopy.lean` (new) is the
  original after its module header, with the namespace
  `ContextCalculus.ELCommonSourceRecognizerCopy`, the two source
  definitions copied into `…Copy.Source`, and two `@[csimp]` proofs
  (`collectRoleHalves = collectRoleHalvesTR`, the filler twin) rewritten
  because 4.36's `simp` no longer closes them (`-- 4.36:`; the new form
  also checks under 4.30). `tools/check_recognizer_copy.py` regenerates
  the copy from the original and the stored header
  (`tools/recognizer_copy_header.lean.txt`) and checks that the file is
  exactly that (`--write` to regenerate after the original changes).
* `lean-aeneas` compiles it (root added to the `ContextCalculus` lib);
  `recognizeEL_entails_iff` and `recognizeEL_unsat_iff` of the copy check
  under 4.36 with `propext`, `Classical.choice`, `Quot.sound`.
* `lean/ContextCalculus/ELCommonSourceRecognizerCopyLink.lean` (new, main
  project, 4.30; built with `lake build
  ContextCalculus.ELCommonSourceRecognizerCopyLink` from the cached
  closure): `entails_eq`, `unsatisfiable_eq` (the copied semantics are the
  originals, `rfl`); the helpers over shared types equal the originals
  (`literalConcepts`, `sourceConcepts`, `halfLe`, `conceptVarLits` by
  `rfl`; the recursive `maxNatList`, `mergeHalvesFuel`, `mergeHalves`,
  `mergePairs`, `mergeAllRuns`, `sortHalves`, `validSortedHalves`,
  `zipSortedHalves`, `buildNF3Clauses`, `lookupHalf`, `compileConjChain`
  by induction, since `rfl` does not unfold structural recursion of two
  distinct constants); and `copy_recognizeEL_entails_iff`,
  `copy_recognizeEL_unsat_iff`: the copy's exactness theorems stated with
  `KMCommonRoutingSource.Entails` and the source models of the original.

What this gives and what it does not: a Rust-level result proved in
`lean-aeneas` against the copy's `recognizeEL` (for example a future proof
that `to_nf` computes the copy's reading) ends, through
`copy_recognizeEL_entails_iff`, at the main project's source semantics,
with nothing trusted about the copy. Not proved: that the copy's
`recognizeEL` accepts exactly the sources the original accepts. The two
work on distinct (isomorphic) types `ParsedItem`, `RecognizedEL`, so that
statement needs a translation of the types and a commuting lemma per
function (`classifyClause` is an 18-way match); it is held by the text check
of `check_recognizer_copy.py` only. This matters for which sources the
route accepts, not for the correctness of what it answers.

**`build_idx`'s rule lists in the Aeneas subset.** `engine/src/idxcore.rs`
(new; Charon crate `verify/idxcore-charon/`, generated Lean
`lean-aeneas/IdxCore/Gen/`, proofs `lean-aeneas/IdxCore/`, lib `IdxCore`)
builds the per-trigger NF1-NF5 lists of `build_idx` by stable counting sorts
instead of the pool with headers and per-record `sort_unstable`: items
`[key, sort, a, b]` (NF2 under both operands with key `3·trigger`, NF3
`3·sub + 1`, NF4 `3·filler + 2`, so one table holds a trigger's three pair
lists next to each other), one pass keyed by the sort column (partner,
role), one keyed by the key; NF1 keyed by the subclass; NF5 a bool table.
`build_idx` now calls `ix_build`, `rules_of` and the `CoreRules` impl call
the accessors `ix_nf1_sups` … `ix_nf5`. The former pool is built only in
tests, as the reference (`build_pool`, `pooled_rules_of`).

| theorem (`IdxCore.`) | plain statement |
|---|---|
| `offsets_spec` | `ix_offsets` returns `W + 1` offsets, entry `k` = number of items with key below `k` |
| `fill_spec` | `ix_fill` (generic over the `IxOut` contract `OutOK`) places a permutation `σ` of the items: segment `cntLt k ≤ p < cntLt (k + 1)` holds exactly the items with key `k`, in input order |
| `out1_ok`, `out2_ok`, `out4_ok` | the three `IxOut` instances meet `OutOK` |
| `items_spec`, `items1_spec`, `zeros4_spec`, `zeros2_spec` | the item tables hold exactly the items of the axioms (both NF2 orientations); the zero buffers have the requested length |
| `build_spec` | **`ix_build`** returns an `IxOK` index: offsets monotone and in range; for every `d < W` the segment `3d` holds exactly the NF2 candidates of `d` (either operand position) sorted by partner, `3d + 1` its NF3 edges, `3d + 2` the NF4 axioms with filler `d`, the NF1 segment its NF1 conclusions; the bool table is NF5; `has_nf4` iff NF4 is non-empty |
| `nf1_sups_spec`, `nf2_cands_spec`, `nf3_edges_spec`, `nf4_axioms_spec`, `nf5_spec`, `has_nf4_spec` | **the accessors**, for every `d : u32`, in the shape of the `RulesOK` fields `nf1`, `nf2` (with the sortedness clause), `nf3`, `nf4`, `nf5`, `has_nf4` (`ELCore.Lists`, `Lists2`), for the axioms read off the slices |

Hypotheses (`BuildHyp`): every id below `W`, `3W + 3 ≤ u32::MAX`, the entry
counts within `u32` (asserted in `build_idx`). All total; no `sorry`, no
new axiom; `#print axioms` (`IdxCore/Axioms.lean`, 17 theorems): `propext`,
`Classical.choice`, `Quot.sound`. Trusted on this path: the conversion of
`Nfs` to the four slices (`map(|a| [a.sub, a.sup])` and so on, four lines),
the width computation (maximum id + 1), and the one-line delegations of
`Idx`'s `CoreRules` methods `nf1_sups` … `nf5`, `has_nf4` to the accessors.
Still trusted in `RulesOK`: `nf7_sups`/`has_nf7` (`HashMap`) and
`role_supers` (the role closure over hash sets).

Change in behaviour: NF2 and NF4 lists are now sorted by their first
component only (ties in axiom order) instead of lexicographically; the
proof needs only the first; same lists as multisets
(`assert_pool_matches_direct` compares the new lists with the pool and a
direct construction on 36 random terminologies). The table width now also
covers role and conclusion ids. Speed (release `km`, old from 99244651 =
`km-s5`, new from ea114c0b, 120 s, cores 12-23, `tools/bench_flat.py`, best of
two interleaved runs, the 33 corpus files of at least 32 MB that route to
`elc`): 220.8 s old, 212.9 s new (-3.6%), per file 0.86-1.07, largest
(ore_ont_12898) 60.2 s to 54.2 s; output byte-identical (md5) on all 33. The
later commits guard the accessors by the width and fill the zero buffers by
pushes (so no `Clone` of arrays is needed in the proof); the final binary
(from 912828e9) re-checked on four of the files (ore_ont_12898, 12351, 5566,
16596; best of two interleaved runs): 77.9 s old, 79.9 s new (+2.5%), per
file 0.95-1.10 (the 1.10 on ore_ont_12351, 9.6 s to 10.6 s; run-to-run
spread on these files is several percent: ore_ont_12898 old took 57.8-68.9 s
over the runs), outputs byte-identical. Raw:
`$HOME/tmp/el-refine/bench-s6-idx.jsonl`, `bench-s6c.jsonl`. Unit tests
(release): the 133 `elcomplete` tests and the index tests
(`pooled_rule_index_*`, `build_idx_meets_the_elcore_contracts_*`,
`translated_core_loop_matches_the_legacy_loop_*`) pass.

**Reproducing the sixth session.** `cd verify/idxcore-charon && charon
cargo --preset=aeneas --dest-file idxcore.llbc`, then `aeneas -backend lean
-dest lean-aeneas/IdxCore/Gen verify/idxcore-charon/idxcore.llbc`, then
`lake build IdxCore.Axioms FlatCore.Axioms
ContextCalculus.ELCommonSourceRecognizerCopy` in `lean-aeneas`, and `lake
build ContextCalculus.ELCommonSourceRecognizerCopyLink` in `lean` (4.30);
`python3 tools/check_recognizer_copy.py`.

**Not done this session (task items 2-4).** `to_nf` against the copy's
`recognizeEL` (needs `to_nf` in the subset over an interned clause
representation; the copy now makes the statement expressible in
`lean-aeneas`); the readout of `classify_inner_mode_dense` (labels to
published rows: string mapping); the NF7 map and the role closure of
`build_idx`; the verified line parser for the flat path, the
empty-taxonomy screens and the nominal check (item 3); the frontend EL
clausification against `ELKMClausify` (item 4). No counterexample (no
answer-changing mismatch) was found this session.

## 13. Seventh session: `to_nf` in the Aeneas subset, its shapes proved

**What changed in Rust.** `elcomplete::to_nf` is now a thin string layer
over `engine/src/nfcore.rs` (Charon crate `verify/nfcore-charon/`, generated
Lean `lean-aeneas/NfCore/Gen/`, proofs `lean-aeneas/NfCore/`, lib `NfCore`):

* `nf_atoms` (trusted, string layer) interns every concept, role and
  function name of the clause set in atom order and writes each atom as a
  row `[kind, pred, s_kind, s_a, s_b, t_kind, t_a, t_b]`, each clause as
  `[b0, b1, h1]` (variables numbered per clause, individuals and nested
  functions as "other" terms, equality atoms as "other" atoms);
* `nf_classify` (proved) reads one clause as one shape of the recogniser
  copy or as residual; `nf_emit` appends its normal forms; `nf_chain` the
  NF2 chain of a conjunction (operands ordered and auxiliary concepts named
  through the trait `NfAux`, whose impl `NfNames` sorts by name and interns
  `conjunction_aux_name`, as before); `nf_pair` joins the existential halves;
  `nf_all` runs them over the clause set;
* the wrapper turns the lists into `Nfs` (residual clauses by index, the
  signature sets, `skolem_target` from the joined existentials).

The former scan is `to_nf_legacy` (test only). Differential test
`proved_to_nf_matches_the_legacy_to_nf_on_random_clause_sets` (1500 random
clause sets with the recogniser's shapes and their near misses: wrong
variables, function terms, individuals, equality, extra atoms): same normal
forms, residual clauses, signatures, conjunction origins and Skolem targets
by name, except where a Skolem function is reused (below).

**Change in behaviour (counterexample 5, section 6).** The former pairing of
the existential halves was keyed by (subject, function) and kept the last
half of each kind. With a function shared by two subjects
(`A(x) → R(x, f(x))`, `A(x) → B(f(x))`, `C(x) → S(x, f(x))`,
`S(x, y) ∧ B(y) → D(x)`, `E ⊑ A`, `E ⊑ C`) the one witness `f(x)` of an
`x` in `E` is an `R`- and `S`-successor in `B`, so the source entails
`E ⊑ D`; the former reading `C ⊑ ∃S.⊤` missed it. With two role halves of
one function the first was dropped (`A ⊑ ∃R1.B` lost). Now `nf_pair`
declines (the route answers nothing) when a function has two different role
halves, two different filler halves, halves with different subjects, or a
filler half without a role half. The OWL frontend gives every existential
its own function; on the 33 corpus files below no output changed. Test
`a_skolem_function_shared_by_two_subjects_declines`; the fixture of
`context_parallel_classification_is_byte_identical_across_worker_counts`
reused one function for twelve existentials and now uses one per
existential.

**What is proved** (`#print axioms`, `NfCore/Axioms.lean`: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`):

| theorem (`NfCore.`) | plain statement |
|---|---|
| `nf_cv_spec`, `nf_rvv_spec`, `all_cv_spec` | the atom tests and the body scan do what their names say |
| `classify_spec` | **`nf_classify`**: for in-range bounds it returns (no panic), and the code is 0 (residual) or names an item `codeItem` that is exactly `classifyClause (readC atoms b0 b1 h1)` of the recogniser copy (16 accepted shapes, both body orders of NF4 and NF7, conjunctions of any length via `extractConceptVarLits`) |
| `sem_models` | an EL model (`⊤ = 0`, `⊥ = 1`) of the normal forms `ont` gives a source model of the items (Skolem functions chosen) |
| `sem_interp` | a source model of the items gives an EL model of `ont` (`interpOf`: auxiliary concepts read as their conjunctions) |
| `items_exact` | if every source clause has its recogniser item and every item comes from a clause, the items emit their `Emit` lists and the pairing satisfies `PairOK`, then `ont` has exactly the source's entailments between named concepts (`Source.Entails`, the main project's `KMCommonRoutingSource.Entails` by `ELCommonSourceRecognizerCopyLink`) and is inconsistent exactly when the source is |

`readC` (`NfCore/Read.lean`) is the boundary: the common-source clause an
atom row stands for. Hypotheses of `items_exact`: `NfAux` contract (the
auxiliary concept is an injective function `A` of the operand list with
values at least 2), every item concept `Named` (at least 2, i.e. no source
concept is interned as `⊤` or `⊥`, and no source name collides with an
auxiliary name).

**Not proved yet (the gap of this step).** The Aeneas-level specs of
`nf_emit`, `nf_chain`, `nf_pair` and the clause loop of `nf_all`, i.e. that
the Rust lists are the `Emit` lists of the classified items and that
`nf_pair` answering means `PairOK`. The statements are fixed by
`items_exact` (`Emit`, `PairOK`, `Ab`); the proofs need, besides the list
bookkeeping, length bounds on every pushed vector (Aeneas' `Vec::push` fails
at `usize::MAX`). Until then this step is covered by `classify_spec` (the
shapes, where the earlier wiring bugs were) plus the differential test for
the emission and pairing.

**Trusted on this path:** `nf_atoms` (interning and atom rows, about 60
lines), `NfNames` (sort by name, auxiliary naming; contract above), the
wrapper's conversion of the lists to `Nfs` (residual by index, sets from the
id lists), and, until proved, `nf_emit`/`nf_chain`/`nf_pair`/`nf_all`.

**Speed** (release `km`, old `km-s6c` = 3ec646e5, new from 1fa78286, 120 s,
cores 12-23, `tools/bench_flat.py`, best of two interleaved runs, the same
33 corpus files of at least 32 MB that route to `elc` as in section 12):
205.8 s old, 206.0 s new (+0.1%), per file 0.94-1.11 (the 1.11 on
ore_ont_1579, 2.4 s to 2.7 s); output byte-identical (md5) on all 33. Raw:
`$HOME/tmp/el-refine/bench-s7-nf.jsonl`.

**Full engine suite** (`cargo test --release --no-fail-fast`): at 422a0994
3 900 passed, 21 failed, 12 ignored; at the base 3ec646e5 (a clean export
under `/mnt/data1/leechuck/km-work/base-s7`) 3 898 passed, the same 21
failed, 12 ignored. The two extra passes are the new tests; the 21 are the
`tableau`/`cli` tests that need a real Lean checker (section 11). Lists:
`$HOME/tmp/el-refine/logs/s7-new-failed.txt`, `s7-base-failed.txt`.

**Lean build note.** `lean_lib NfCore` sets `Elab.async = false`: with other
builds running, the strict overcommit limit refused Lean's elaboration
threads ("failed to create thread").

**Reproducing.** `cd verify/nfcore-charon && charon cargo --preset=aeneas
--dest-file nfcore.llbc`, `aeneas -backend lean -dest lean-aeneas/NfCore/Gen
verify/nfcore-charon/nfcore.llbc`, `lake build NfCore.Axioms` in
`lean-aeneas` (`classify_spec` takes about 3 minutes).

**Not reached this session** (task items 2-5): the readout from labels to
rows; the NF7 map, role closure and reflexive-role list of `build_idx`; the
verified line parser, the empty-taxonomy screens and the nominal check; the
frontend EL clausification. The end-to-end statement (to_nf through the
readout) is therefore not written yet.

## 14. Eighth session: `to_nf` closed, the readout, the end-to-end statement

**`to_nf`'s clause loop proved** (`lean-aeneas/NfCore/Out.lean`,
`Pair.lean`, `All.lean`; `#print axioms` in `NfCore/Axioms.lean`, 19
theorems: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no
`native_decide`). All total (the Rust returns, no panic), with explicit
vector-length bounds.

| theorem (`NfCore.`) | plain statement |
|---|---|
| `chain_spec` | `nf_chain` appends to `nf2` exactly `chain A p t` for a permutation `p` of the body's concepts (the `NfAux` contract `AuxOK`: `nf_sort` permutes, `nf_aux` returns `A prefix`), and touches only `nf2` and `cn` |
| `emit_spec` | `nf_emit` on a classified clause appends exactly the `Emit` lists of the recogniser's item (all 13 tags, both chain targets), on a residual clause records its index; `nf3` and `sk` untouched; at most `4·(body length) + 4` new entries |
| `roles_spec`, `fills_spec` | the two table passes of `nf_pair`: when they answer `true`, every role half `(f, a, r)` has `f < width` and the tables hold its unique `(a, r)`; every filler half has a role half with the same subject and its unique filler (`RInv`, `FInv`) |
| `pemit_spec`, `pairok_of`, `pair_spec` | the emission pass appends `a ⊑ ∃r.b` (or `a ⊑ ⊥` when `b = ⊥`, `b = ⊤` when no filler half) once per function; **`nf_pair` answering `true` establishes `PairOK`** for the appended NF3/NF5 lists |
| `all_loop_spec` | the clause loop keeps: the output is `Ab.sum` of `Emit` lists of the items of the clauses so far, every item comes from a clause, and while no clause was residual every clause has its item |
| **`nf_all_exact`** | for a string layer meeting `AuxOK` (`A` injective, values at least 2), clause rows in range, `cls.len · (4·atoms.len + 9) ≤ usize::MAX`, every recognised item's concepts `Named`, and an empty start output: `nf_all` returns, and when it answers `true` with no residual clause, the EL ontology of the returned vectors (`ontO`) has exactly the entailments between named concepts of the source clauses `srcOf atoms cls` (`Source.Entails`, = `KMCommonRoutingSource.Entails` by `ELCommonSourceRecognizerCopyLink`), and is inconsistent exactly when the source is |
| `row_spec`, `row_mem`, `flag_spec` | **the readout**: `nf_row sups c` appends exactly the members of the label other than `c` and `⊤`, in label order; `nf_flag l` is `true` exactly when `⊥ ∈ l` |

Rust changes: `nfcore.rs` gains `nf_row` and `nf_flag`, and
`classify_inner_mode_dense` computes every published row (compact and
string form) and the inconsistency flag through them (each label's hash
set is first copied into a slice). `to_nf` asserts the size bound of
`nf_all_exact` (`checked_mul`; it holds for any input below about 2^30
atoms and clauses on a 64-bit target).

### The end-to-end statement (what is covered, from where to where)

Input boundary: the clause set `clauses: Vec<JClause>` as the ELC worker
receives it (after the JSON parse), certificate mode off, on the bare EL
route `classify_inner_mode_dense` (serial completion, the default since the
fifth session). Output: the published rows (subject, superclasses; compact
id rows or the string map) and the inconsistency flag.

Chain of Rust functions, with what covers each link:

| step | Rust | covered by |
|---|---|---|
| 1. interning | `nf_atoms` (string names to ids, atom rows) | **trusted** (about 60 lines); `readC` states what the rows mean |
| 2. normal forms | `nfcore::nf_all` (`nf_classify`, `nf_emit`, `nf_chain`, `nf_pair*`) | **proved**: `nf_all_exact` (source clauses to `ontO`) |
| 3. lists to `Nfs` | the wrapper of `to_nf` (vectors to `Nfs`, sets of names) | trusted (field copies) |
| 4. early answer | `acyclic_nf1_taxonomy` (only NF1 rules) | its search proved (section 9); its applicability test and output conversion trusted |
| 5. rule index | `build_idx`: NF1-NF5 lists by `idxcore::ix_build` | **proved** (`IdxCore.build_spec` and the accessor specs, the `RulesOK` fields `nf1`-`nf5`, `has_nf4`) |
| 5'. | `build_idx`: NF7 map, role closure `role_supers`, reflexive list | **trusted**, checked in debug builds (`check_core_contracts`) and by a unit test |
| 6. completion | `init_state` (`core_seed_labels`, `core_seed_reflexive`), `core_saturate` and all of `elcore.rs` | **proved**: `ELCore.core_init_exact` (total), for trait impls meeting `LabelsOK`/`LinksOK` (trusted hash-set layer, about 110 lines) |
| 7. readout | `nf_flag` on `L(⊤)`, `nf_row` on every `L(c)` | **proved** (`flag_spec`, `row_mem`); label-to-slice copy, id-to-name map, keep test, name sort trusted |

Composed statement (eighth session: joined by the trusted links above;
**since the ninth session one Lean theorem, `Join.route_exact`, section
15**): for a worker clause set on which the route
answers (no residual clause, `nf_pair` does not decline, every source
concept name interned at id 2 or more and distinct from the auxiliary
names), for every source concept `c` with a published row and every source
concept `d` other than `c`:

* `d` or `owl:Nothing` is in the published row of `c` exactly when the
  source clause set entails `c ⊑ d` (`KMCommonRoutingSource.Entails`);
* the inconsistency flag is set exactly when the source clause set has no
  model.

Proof of the composition: `nf_all_exact` gives `Entails src c d ↔
EntailsSub ontO c d` (and the same for inconsistency); `ontO` is the `O` of
`core_init_exact` once steps 3 and 5' hold (the `Nfs` are the vectors; the
index meets `RulesOK O`, NF1-NF5 by `IdxCore`, the rest trusted) and the
seeding hypotheses hold (checked in debug builds: ids below the width, every
NF3 filler a seeded context other than `⊥` (`nf_pair` writes `a ⊑ ⊥` for a
`⊥` filler), `⊤` seeded, the reflexive list); `core_init_exact` gives
`EntailsSub O c d ↔ ⊥ ∈ L(c) ∨ d ∈ L(c)` for seeded `c ≠ ⊥`; `row_mem`
gives `d ∈ row(c) ↔ d ∈ L(c) ∧ d ≠ c ∧ d ≠ ⊤`. Superclasses that are
auxiliary concepts (internal names) can appear in a row; the statement says
nothing about them (they are not source concepts).

Full trusted list for this statement: Charon, Aeneas, rustc and the Aeneas
library's primitive models; `nf_atoms`; `NfNames` (`AuxOK`); the `Nfs`
conversion; the hypothesis that `⊤`/`⊥` are not source names (the worker
reads a concept named `⊤`/`⊥` as the top/bottom concept, the source
semantics as an ordinary name: such inputs are outside the statement); the
`build_idx` slice conversion, width computation and one-line accessor
delegations; the NF7 map, role closure and reflexive list (`RulesOK.nf7`,
`has_nf7`, `roles`, `hrefl`/`hrs`); the store trait impls (`LabelsOK`,
`LinksOK`); the label-to-slice copy, id-to-name map, keep test and sort of
the readout; the JSON parse before and the serialisation after; the
recogniser copy's agreement with the original on *which* sources are
accepted (section 12; text check only). Not covered: certificate modes,
residual clauses, the context-parallel engine (opt-in), the flat routes
(sections 9-11 cover their searches and rounds separately).

### Speed and outputs

Release `km`, old `km-s7` (built from 1fa78286, the Rust state before this
session), new from ecd94f10 (`km-s8`: readout through `nf_row`/`nf_flag`,
size assert), 120 s limit, cores 12-23, `tools/bench_flat.py`, best of two
interleaved runs, the same 33 corpus files of at least 32 MB that route to
`elc` as in sections 12 and 13: 220.6 s old, 220.4 s new (-0.1%), per file
new/old 0.93-1.08 (the 1.08 on ore_ont_3274, 4.8 s to 5.2 s; the 0.93 on
ore_ont_15976); output byte-identical (md5) on all 33, every run exit 0.
Raw: `$HOME/tmp/el-refine/bench-s8.jsonl`. The proofs of `nf_emit`,
`nf_chain`, `nf_pair` and `nf_all` needed no Rust change. No
answer-changing mismatch was found this session (no new counterexample).
Unit tests (release, filter `elcomplete nfcore`): 135 passed, 0 failed
(including the differential `proved_to_nf_matches_the_legacy_to_nf_*`).
The full engine suite was not rerun this session.

### Not reached this session

The NF7 map, role closure and reflexive list of `build_idx` (task item 3),
the verified line parser, the empty-taxonomy screens and the nominal check,
and the frontend EL clausification (item 5). A route for item 3: compute
`role_supers(r)` as `{r}` plus the NF6 reachability of `r` with the proved
search of `flatcore.rs` (`flat_reach_row`, section 9) over a CSR of the NF6
axioms, and the NF7 map as an `idxcore`-style counting sort keyed by the
role pair; both then meet the `RulesOK` fields by the existing theorems.

**Reproducing.** As in section 13 (`charon`, `aeneas` for `nfcore`), then
`lake build NfCore.Axioms` in `lean-aeneas` (about 9 minutes from a clean
`NfCore`; `classify_spec` and `emit_spec` dominate).

## 15. Ninth session: the rest of `build_idx`, the route as one theorem

**What changed in Rust.** `build_idx` now builds the NF7 map, the role
closure and the reflexive-role list with code in the Aeneas subset:

* `engine/src/idxcore.rs`: `ix7_build` (the chains `[r1, r2, t]` as items
  `[r1, r2, t, r2]`, the two counting-sort passes of `ix_build`, by `r2` then
  stably by `r1`, then `ix7_split` into the columns `sups`, `keys`) and
  `ix7_sups(r1, r2)` (in the segment of `r1`, skip the keys below `r2`, take
  the keys equal to `r2`); `has_nf7` is `ix7.any`.
* `engine/src/rolecore.rs` (new; compiled by Charon in
  `verify/flatcore-charon/`, so that it calls the proved search of section
  9): `rc_graph` (the NF6 graph as `Vec<Vec<u32>>`), `rc_build` (for every id
  `r` below the width: `r`, then the row `flat_reach_row` of `r`, stored one
  after the other with offsets), `rc_supers` (the segment of `r`),
  `rc_reflexive` (the segments of the reflexive roles, concatenated).

The `CoreRules` impl of `Idx` delegates `nf7_sups`, `has_nf7`,
`role_supers` (and `has_nf4`, now `ix.has_nf4`) to these, and the seeding
reads the list of `rc_reflexive`. The hash forms `nf7_by_pair`, `role_sub`,
`reflexive_closed` stay for the unproved paths (legacy loop, parallel
engine, frontier batch) and are now built from the proved tables. The table
width also covers NF6, NF7 and reflexive ids. `build_idx` asserts the bounds
the proofs need (`width ≤ u32::MAX`, `width² < usize::MAX`, `|refl|·width`,
`|NF6| + width` in range).

**What is proved** (`#print axioms` in `lean-aeneas/Join/Axioms.lean`:
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no
`native_decide`; all total):

| theorem | plain statement |
|---|---|
| `FlatCore.graph_spec` | **`rc_graph`**: entry `v` lists the `b` of the NF6 axioms `[v, b]`, in axiom order |
| `FlatCore.vv_graphOK` | the `Vec<Vec<u32>>` impl of `FlatGraph` meets `GraphOK` (so this impl is no longer trusted where the table is built by `rc_graph`) |
| `FlatCore.rc_build_spec` | **`rc_build`**: for every `r` below the width the segment holds exactly `r` and the ids strictly reachable from `r` (at most `width` entries) |
| `FlatCore.rc_supers_spec`, `rc_reflexive_spec` | **`rc_supers`** returns that segment (empty beyond the width); **`rc_reflexive`** lists exactly the ids reachable in zero or more steps from a listed id |
| `IdxCore.build7_spec`, `sups7_spec` | **`ix7_build`**: the segment of `r1` holds exactly the `(r2, t)` of the chains with first role `r1`, sorted by `r2`; **`ix7_sups r1 r2`** lists exactly the `t` of the chains `r1 ∘ r2 ⊑ t` |
| `Join.rulesOK` | the Lean instance `Join.IR` (the delegations of the Rust impl) on the three tables meets **every** field of `ELCore.RulesOK` for `NfCore.ontO o`, the ontology of `nf_all`'s vectors |
| `Join.refl_ok` | the list of `rc_reflexive` meets the hypotheses `hrs`, `hrefl` of `core_init_exact` |
| `Join.rest_exact` | the route after `to_nf` (`rest`: `ix_build`, `ix7_build`, `rc_graph`, `rc_build`, `rc_reflexive`, `core_seed_labels`, `core_seed_reflexive`, `core_saturate`) returns, and its labels are exact for `ontO o` |
| **`Join.route_exact`** | **one theorem from the interned clause rows to the published rows**: `nf_all` returns; when it answers with no residual clause, then for every width and context list meeting `RouteHyp`, and store trait impls meeting `LabelsOK`/`LinksOK`, `rest` returns, and for every source concept `a` among the contexts the row `nf_row` of `a`'s label contains `b` or `⊥` exactly when the source clauses entail `a ⊑ b` (every source concept `b ≠ a`), and `nf_flag` on the label of `⊤` answers exactly when the source clauses have no model |

So the end-to-end statement of section 14 is now a Lean theorem, not a
chain of trusted links. Its hypotheses are what remains trusted on this
path:

* Charon, Aeneas, rustc, the Aeneas library's primitive models;
* `nf_atoms` (interning, atom rows; `readC` states what the rows mean) and
  `NfNames` (`AuxOK`, `A` injective with values at least 2, every source
  concept `Named`);
* the copies between the proved functions that the Lean theorem passes
  directly: `nf_all`'s vectors to `Nfs` and back to the index slices
  (`Join.rest` reads `o.nf1` … `o.refl` where the Rust goes through `Nfs`),
  and each label's hash set to the slice given to `nf_row`/`nf_flag`
  (hypothesis `Lists sl (sub p.1 a)`);
* the `CoreRules` impl's one-line delegations (mirrored by `Join.IR`);
* `RouteHyp`: ids below the width (the Rust width is the largest id plus
  one) and the counts asserted in `build_idx`, and the context list's
  seeding conditions (checked in debug builds, not proved; **proved since
  the tenth session**, section 16);
* the store trait impls (`LabelsOK`, `LinksOK`, hash sets);
* the id-to-name map, the keep test for empty rows and the sort of the
  published rows; the JSON parse before and the serialisation after; the
  recogniser copy's agreement with the original on which sources are
  accepted (section 12).

Not covered, as before: certificate modes, residual clauses, the
context-parallel engine (opt-in), the early answer `acyclic_nf1_taxonomy`
(its search is proved, section 9; its applicability test is not), and the
flat routes (sections 9-11).

**Speed and outputs.** Release `km`, old `km-s8` (built from ecd94f10, the
Rust state before this session), new `km-s9` (from 630ff8b3), 120 s limit,
cores 12-23, `tools/bench_flat.py`, best of two interleaved runs, the same 33
corpus files of at least 32 MB that route to `elc` as in sections 12-14:
235.7 s old, 227.6 s new (-3.4%), per file new/old 0.76-1.10 (the 1.10 on
ore_ont_5769, 2.0 s to 2.2 s; the 0.76 on ore_ont_8671, 6.5 s to 4.9 s);
output byte-identical (md5) on all 33, every run exit 0. Raw:
`$HOME/tmp/el-refine/bench-s9.jsonl`. Unit tests (release): the 137 tests
of `elcomplete nfcore idxcore flatcore` pass, and the new differential test
`proved_role_closure_and_nf7_table_match_naive_forms_on_random_role_graphs`
(200 random role graphs with cycles, duplicate axioms, shared first roles,
ids beyond the table, dirty work buffers).

**Full engine suite** (`cargo test --release --no-fail-fast`): at 50e936fd
3 901 passed, 21 failed, 12 ignored; at the base 37be814f (a clean export
under `/mnt/data1/leechuck/km-work/base-s9`) 3 900 passed, the same 21
failed, 12 ignored. The extra pass is the new differential test; the 21 are
the `tableau`/`cli` tests that need a real Lean checker (as in sections 11
and 13). Lists: `$HOME/tmp/el-refine/logs/s9-new-failed.txt`,
`s9-base-failed.txt`.

**Change in behaviour.** None on the corpus (outputs identical). On inputs
where `to_nf`'s role signature misses a role that occurs in an NF6 axiom or
is declared reflexive, the former hash-set closure gave that role no
super-roles (and a reflexive role outside the signature no self-edges); the
proved closure is computed for every id below the width. `to_nf` puts every
role of an axiom into the signature, so no input is known on which this
differs; no counterexample was constructed.

**Reproducing.** `charon` and `aeneas` for `idxcore` and `flatcore` as in
sections 7 and 12, then `lake build Join.Axioms` in `lean-aeneas` (lib
`Join`, `Elab.async = false`; it builds the import closure of `ELCore`,
`IdxCore`, `FlatCore.Role` and `NfCore.All`).

### Not reached in the ninth session

* Task item 3, the frontend EL clausification against `ELKMClausify`
  (`lean/ContextCalculus/ELKMClausify.lean`, 1 099 lines, and
  `ELKMClausifyTotal.lean`, 605: OWL axioms desugared to `Core`, EL
  expressions flattened with definers, the clause shapes `valid_sub`,
  `valid_conj`, `valid_roleHalf`/`valid_fillerHalf`, `valid_exLeft`,
  `valid_roleSub`, `valid_chain`, `valid_refl`). The Rust side works on
  strings and `HashMap`s; a proof needs, as for `to_nf`, an interned
  representation in the Aeneas subset first. The join point exists: the
  worker clauses are `route_exact`'s input `cls` (through `nf_atoms`).
* Task item 4: the verified line parser for the flat path, the
  empty-taxonomy screens and the nominal check (all string-level; section 5,
  item 5).
* The context list's seeding conditions (`RouteHyp.hcs`, `hfill`, `htop`)
  are hypotheses of `route_exact`; proving them means computing the
  contexts (`Nfs::concept_names`) in the subset from `nf_all`'s vectors
  (done in the tenth session, section 16).

## 16. Tenth session: the seeding hypotheses discharged, the `Nfs` copy off the proved path

**What changed in Rust.**

* `engine/src/setupcore.rs` (new; Charon crate `verify/setupcore-charon/`,
  Lean output `lean-aeneas/Join/Gen/Setupcore.lean`): `sc_setup` computes,
  from the vectors of `nf_all` and the interner length `n`, the table width
  `w` (the largest of `n`, 2 and every id plus one, with every size bound
  of the index checked: `3w + 3 ≤ u32::MAX`, the entry counts, `w² + 1`,
  `|NF6| + w`, `|refl|·w` within `usize`) and the context list `cs` (the
  ids of `cn`, `⊤` and the NF3 fillers, each once, by a mark table of
  width `w`); it answers `false` beyond a bound or at a `⊥` NF3 filler.
  `to_nf` calls it after `nf_all` and declines (`None`) on `false`; it stores
  `cs` and `w` in `Nfs` (`contexts`, `ctx_width`).
* The bare EL route (`classify_inner_mode_dense`) uses `n = max(it.len(),
  ctx_width)` (= `ctx_width`, since nothing is interned between `to_nf` and
  the index on that route) as the width of the index and of the store, and
  both seedings (`core_seed_labels` in `init_state`, `core_seed_reflexive` in
  `seed_reflexive_edges`) run over the proved list `cs` (`seed_contexts`:
  the list when it has exactly the members of `concept_names`, otherwise
  the set as before; on the bare route, once `⊤` is inserted, it always
  has, and the differential test asserts it).
* `to_nf_rows` returns the vectors of `nf_all` (`NfRows`) as well, and the
  bare EL route hands them to `build_idx_with`, which passes them unchanged
  to `ix_build`, `ix7_build`, `rc_graph` and `rc_reflexive` with the width
  `n`. So the index is built from exactly the vectors the Lean `Join.rest`
  reads; the `Nfs` copy (vectors to structs and back) is no longer on the
  proved path. The other callers (`build_idx`) convert `Nfs` as before. The
  reflexive list is now `nf_all`'s list (with repetitions, in emission
  order) rather than the hash set's members; `rc_reflexive`'s theorem is for
  any list, and only the order of the seeded self-edges changes.

**What is proved** (`lean-aeneas/Join/Setup.lean`; `#print axioms` in
`Join/Axioms.lean`: `propext`, `Classical.choice`, `Quot.sound`; no
`sorry`, no `native_decide`; all total):

| theorem (`Join.`) | plain statement |
|---|---|
| `max1_spec`, `max2_spec`, `max3_spec` | `sc_max*` return a value at least the start and every id of the list |
| `width_spec` | when **`sc_width`** answers `true`, its width meets `WidthOK`: every id of the nine lists below it, at least `n` and 2, and every size bound of `RouteHyp` |
| `add_spec`, `add_all_spec`, `add_fillers_spec` | **`sc_add`** keeps `DInv` (the marks record exactly the list, which is duplicate-free and below the width) and adds exactly `x`; **`sc_add_all`** adds exactly the ids of a list; **`sc_add_fillers`**, answering `true`, adds exactly the NF3 fillers and none is `⊥` |
| `setup_spec` | when **`sc_setup`** answers `true`: `WidthOK`, the list holds exactly the ids of `cn`, `⊤` and the NF3 fillers, each once, all below the width, no NF3 filler is `⊥` |
| `routeHyp_of` | that answer meets **every field of `RouteHyp`** (`hH`, `hH7`, `h6`, `hr`, `hW`, `hNN`, `h6c`, `hrc`, `hcs`, `hfill`, `htop`) |
| **`route_setup_exact`** | `nf_all`, then `sc_setup` on its vectors, then `rest` with the returned width and list: for every source concept `a` among the concept names `cn` of `nf_all`, the row of `a` holds `b` or `⊥` exactly when the source clauses entail `a ⊑ b`, and the flag on `⊤`'s label answers exactly when they have no model. **No seeding or width hypothesis is left**; the remaining hypotheses are the string layer (`AuxOK`, `Named`), the clause-row bounds, the trait contracts `LabelsOK`/`LinksOK` and the label slices (`Lists`) |

### The end-to-end statement after the tenth session

Input boundary (unchanged): the worker clause set `clauses: Vec<JClause>`
after the JSON parse, certificate mode off, the bare EL route
(`classify_inner_mode_dense`, serial completion). Output: the published
rows and the inconsistency flag. One Lean theorem, `Join.route_setup_exact`,
now covers the chain

`nf_all` → `sc_setup` → `ix_build`, `ix7_build`, `rc_graph`, `rc_build`,
`rc_reflexive` → `core_seed_labels`, `core_seed_reflexive` →
`core_saturate` → `nf_row` / `nf_flag`,

with the Rust passing each function's output to the next unchanged (the
vectors of `nf_all` to `sc_setup` and to the index, the width and context
list of `sc_setup` to the index, the store and both seedings).

Trusted on this path, all of it (shorter than in section 15: the seeding
hypotheses, the width computation and the `Nfs` round trip are gone):

* Charon, Aeneas, rustc, the Aeneas library's primitive models;
* `nf_atoms` (string interning, atom rows) and `NfNames` (`AuxOK`, every
  source concept `Named`): a `HashMap<String, u32>` layer;
* glue lines between the proved functions: `n = max(it.len(), ctx_width)`
  (equal to `ctx_width` because `sc_setup` was called with `it.len()` and
  nothing is interned in between), `seed_contexts` returning the proved
  list (asserted by the differential test), `seed_reflexive_edges` skipping
  `core_seed_reflexive` when the reflexive list is empty (the call would
  do nothing), and the `CoreRules` impl's one-line delegations (mirrored
  by `Join.IR`);
* the store trait impls (`LabelsOK`, `LinksOK`: hash sets) and the copy of
  each label's hash set into the slice read by `nf_row`/`nf_flag`
  (`Lists`);
* the readout's string layer: the id-to-name map, the keep test for empty
  rows (`is_internal_concept`), the sort by name; the JSON parse before and
  the serialisation after;
* the recogniser copy's agreement with the original on which sources are
  accepted (section 12, text check).

Rows are proved for the concept names `cn` of `nf_all` (the contexts other
than `⊤`); the Rust publishes rows for the ids whose label is non-empty,
which are the seeded contexts.

Not covered, as before: certificate modes, residual clauses, the
context-parallel engine (opt-in), the early answer `acyclic_nf1_taxonomy`,
the flat routes (sections 9-11 cover their searches and rounds), and
everything before the worker clauses (the frontend, below).

**Speed and outputs.** Release `km`, old `km-s9` (built from 630ff8b3, the
Rust state before this session), new `km-s10` (from 39d67920), 120 s
limit, cores 12-23, `tools/bench_flat.py`, best of two interleaved runs,
the same 33 corpus files as in sections 12-15: 254.7 s old, 241.8 s new
(-5.1%; the machine was more loaded than in the ninth session, both arms
alike), per file new/old 0.87-1.02 (the 1.02 on ore_ont_6835, 2.17 s to
2.22 s; the 0.87 on ore_ont_11315, 6.3 s to 5.5 s); output byte-identical
(md5) on all 33, every run exit 0. Raw: `$HOME/tmp/el-refine/bench-s10.jsonl`.
Unit tests (release, filter `elcomplete nfcore idxcore flatcore
setupcore`): 138 passed, 0 failed; the differential test of `to_nf` now
also checks, on 1 000 random clause sets, that the proved context list has
no duplicate and exactly the members of `concept_names ∪ {⊤}`, that the
width is the interner's length, that the index built from `nf_all`'s
vectors meets every `elcore` contract (`check_core_contracts`), and that
`seed_contexts` returns the proved list.

**Full engine suite** (`cargo test --release --no-fail-fast`) at
f4736dcb: 3 901 passed, 21 failed, 12 ignored; the 21 are the same
`tableau`/`cli` tests that need a real Lean checker as at the base of this
session (its Rust is that of 50e936fd, where section 15 records 3 901
passed, the same 21 failed, 12 ignored; the base was not rerun). List:
`$HOME/tmp/el-refine/logs/s10-new-failed.txt`.

**Change in behaviour.** None on the corpus (outputs identical). `to_nf`
now declines (instead of `build_idx` panicking) beyond the index's size
bounds; the entry-count bounds of `sc_width` are a little stricter than the
former asserts (each count below 2^31, instead of the sum within 2^32),
far beyond any input. No answer-changing mismatch was found (no new
counterexample).

**Reproducing.**
```
cd verify/setupcore-charon && PATH=$HOME/opt/aeneas/charon/bin:$PATH CARGO_HOME=$HOME/opt/cargo-home charon cargo --preset=aeneas --dest-file setupcore.llbc
cd ../.. && $HOME/opt/aeneas/bin/aeneas -backend lean -dest lean-aeneas/Join/Gen verify/setupcore-charon/setupcore.llbc
cd lean-aeneas && lake build Join.Axioms
```
(`Join.Setup` alone builds in about two minutes once `Join.Route` is
built.)

### Item 2 of the task: what Aeneas allows

Moved off the trusted list: the `Nfs` round trip (the bare route's index
now reads `nf_all`'s vectors) and the width computation (`sc_width`).
Left, because they are hash-map or string code that Aeneas does not model
(no `HashMap`, `HashSet` or `String` in its library): `nf_atoms`'s
interning, the label copy out of the hash sets, the id-to-name map, the
keep test (a string prefix test) and the sort by name. Shrinking these
further would mean replacing the data structures (for example a sorted
`Vec<(u32, u32)>` store instead of the label hash sets, or interning by a
proved sort of the names), a performance change on the saturation path
that was not attempted.

### Not reached in the tenth session

* **Frontend EL clausification against `ELKMClausify` (task item 3).** The
  Rust side is `frontend/normalise.rs` (2 925 lines, over `Concept`/`Atom`
  trees with `String` names, plus the RBox and absorption passes that the
  model leaves out) and the model `ELKMClausify.lean` imports
  `ELAlgorithmEndToEnd` and Mathlib under Lean 4.30; its import closure
  reaches `KMCommonRoutingSource`, which does not compile under the
  `lean-aeneas` toolchain (section 5, item 7: at least 11 shared files
  fail). A proof therefore needs, in order: (a) the shared files ported so
  that `ELKMClausify` compiles under 4.36 (edits to main-project sources,
  rechecked under 4.30); (b) an interned EL axiom type in the Aeneas subset
  (class expressions as id trees in flat arrays, as `NAtom` rows are for
  clauses) produced from the parsed ontology by a trusted string layer;
  (c) the definer scheme of `kmClausify` written over it in the subset,
  emitting `nf_atoms`-style atom rows directly, so that its output is
  `route_setup_exact`'s input `cls` and the chain reaches from parsed OWL
  axioms to published rows. None of (a)-(c) was started.
* **The verified line parser, the empty-taxonomy screens, the nominal check
  (task item 4).** All string-level (section 5, item 5); not started.

### Next: a per-run frontend check (requested after the tenth session; built in the eleventh, section 17)

Instead of porting `normalise.rs`, a Lean-proved checker run per ontology
(the pattern of the CB branch, `cb-refine` `CBAlg/FrontCheck.lean`): input
the parsed OWL axioms and the worker clauses, accept only if the clauses
are an EL normal form of the source with fresh names, so that
`route_setup_exact` plus the check gives exactness against the OWL source.

Probe (tenth session, `ore_ont_8982`, the smallest of the 33, worker clauses
from `KM_ELC_LEAN_CERT_OUT`, field `source_ontology`, 242 745 clauses):
every clause has one of the `kmClausify` shapes (`Cx → Cx` 196 560;
`r(x,y), C(y) → Q(x)` 15 480; role and filler halves 15 200 each;
conjunctions 295; role inclusions 9; one `⊥` clause). But the set is
**polarity-reduced**: 280 `∃` definers have only the backward clause and no
halves, so it is a subset of `kmClausify`'s clauses under a renaming, not
equal to it. Consequences for the design:

* a syntactic check "every worker clause, renamed by an untrusted map
  (KM name → `kmClausify` index: classes to `U.idxOf (.cls a)`, definers to
  their expression, Skolem functions to their definer, roles to `RU`), is a
  clause of `kmClausify O requested`" is cheap and gives **soundness**
  (worker entailment ⇒ OWL entailment) once an injective-renaming lemma for
  `Entails` is proved (model transport over `FTerm`/`FLit`);
* **completeness** needs more: either the CB-style semantic half (every
  source axiom entailed by facts of the clauses, through a small sound
  validity test for EL, with derived lemmas `Q ⊑ ψ_Q`, `ψ_Q ⊑ Q` bottom-up
  by polarity), or a Lean proof that the polarity-reduced clausification is
  complete for named subsumption.
* plumbing: the checker is a Lean executable in the main project (4.30,
  where `ELKMClausify` compiles); the worker writes the source axioms (as
  `normalise` receives them) and the clause list with names; a fail-closed
  mode publishes only when the checker answers true. Cost to watch: the
  certificate for `ore_ont_8982` (34 MB OWL) is 198 MB of JSON; a compact
  dump of only the source axioms and clauses is needed.

## 17. Eleventh session: the per-run frontend check

**What it gives.** `km classify --el-front-checker PATH` publishes an EL
answer only when the Lean checker `PATH` (`el-front-check`) accepted the run.
An accepted run satisfies, with no hypothesis left beyond the trusted list
below, `ContextCalculus.ELFrontCheck.front_exact` (main project, Lean 4.30):
for the worker clause set `d.Γ` (the rows `nf_all` read) and the source
ontology `d.onto` of the dump `d`,

    check d = true → d.Named k1 → d.Named k2 →
      (Source.Entails d.Γ k1 k2 ↔ OWL.EntailsSub d.onto (d.nm k1) (d.nm k2))

(`Source.Entails` is `ELCommonSourceRecognizerCopy.Source.Entails`, the
notion of `Join.route_setup_exact`), `front_incons` (the clauses have no
model iff the source has none: the notion of the inconsistency flag of
`route_setup_exact`) and `front_covers` (every concept of a clause is a
named class or one of KM's own names, `isInternal`, a mirror of
`calc::is_internal_concept`, which the readout never publishes). Composed
textually with `Join.route_setup_exact` (lean-aeneas, Lean 4.36; the two
projects cannot import each other, the shared definitions `FCL`, `TModel`,
`valid`, `Source.Entails` are the same source files): a published row
`a ⊑ b` of an accepted run holds iff the parsed source entails
`SubClassOf(a b)` under the OWL 2 direct semantics, and the inconsistency
flag is exact against the source. `#print axioms`: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.

**Why not the plan of the task (syntactic membership in `kmClausify`).**
`kmClausify` (`ELKMClausify.lean`) dedups its universe with `List.dedup` and
numbers it with `List.idxOf`: quadratic, it cannot run on 240 000 clauses,
and KM's clause sets are not its output under any renaming once automata
(`__trans__`, `__ria__`, `__chain__` states) and polarity reduction enter.
The check is semantic instead (the CB pattern, `cb-refine`
`CBAlg/FrontCheck.lean`), and it proves both directions directly against
`OWL.EntailsSub`, so neither an injective-renaming lemma nor the
conservativity of `kmClausify` is needed:

* *soundness* (`sndOK_sem`, `MI_valid`): every model `I` of the source is read
  as a model `MI` of the clauses: a concept is the union of its readings
  (untrusted hints: a named class reads as its `cls` node, a definer as its
  expression, an automaton state as a finite union of existentials), a role
  is its name, a Skolem function picks witnesses (`sk`, `Classical.choice`).
  Each clause is checked by a small sound test over the source axioms
  (`impl1`, `backOK`, `chainS`, `rs`: role inclusions in several steps,
  chains with inclusions on each side, transitivity, domains, disjointness);
* *completeness* (`J_model`): every model `M` of the clauses is read as an
  OWL interpretation `J`: a class is its concept, a role is the closure `Cl`
  of its relation under the source role axioms (inclusions, two-role chains,
  transitivity, reflexivity, symmetry), so `J` satisfies the RBox by
  construction. A class axiom holds by `lowerTo` (`J`-extension of a node ⊆
  a concept: through conjunction clauses and existential back clauses) and
  `upperFrom` (a concept ⊆ the node: through the definer's halves). The
  existentials are what polarity reduction and the automata make hard: a
  back clause only covers single edges, while `J`'s role is a closure. A
  propagation table (entries `(s, b, a)`: an `s`-path into `b` ends in `a`)
  closed under every source role axiom is a motive for an induction on `Cl`
  (`cl_mot`); its entries are KM's back clauses, copied down the role
  hierarchy and pruned to the self-justified part (search, untrusted), and
  then checked (`entryOK`).

Hash maps are oracles only: every lookup is re-checked against the arrays,
so the theorems hold for any indices (`ctx_exact`, `ctx_incons` are stated
for every context with the checked indices; `front_exact` is their instance
at `check`). **Non-vacuity**: `exCtx_checked : checkCtx exCtx = true` by
`decide +kernel` (kernel evaluation, no native code) on a five-clause
example (`A ⊑ ∃r.B`, `∃r.B ⊑ C`, KM's clauses) with plain-function indices,
and `ex_exact` is `ctx_exact` on it.

**Files.** `lean/ContextCalculus/ELFrontCheckDefs.lean` (the checker, no
Mathlib, so the executable links against `Basic` and `CheckerTerm` only),
`lean/ContextCalculus/ELFrontCheck.lean` (the proofs),
`lean/ELFrontCheckMain.lean` (parser and `main`; `--profile` prints phase
times), `tools/el_front/build_checker.sh` (builds the checker without lake,
which tries to re-clone `plausible`), `engine/src/frontend/el_front.rs` (the
frontend writes the source as `normalise` receives it, the domain records of
the RBox pass and the definer map, to `KM_ELFRONT_SRC`),
`engine/src/elfront.rs` (the dump: the interner's names, the rows `nf_atoms`
gives on a copy of the interner, so the same ids and `it` unchanged, the
source as a hash-consed EL node table, the readings; the automaton states'
readings are the least sets that make the clauses with them in the head
true, normalised through the source chains), the gate in
`classify_inner_mode_dense` (it skips the unproved early answer
`acyclic_nf1_taxonomy` and logs `ACCEPT` only together with the route's own
answer) and `engine/src/bin/km.rs` (`--el-front-checker`: route `elc` only,
publishes only when the log has an `ACCEPT` and no `REFUSE`; exit 6
otherwise).

**The compact dump.** Text, one record per line: names, atom rows (8
numbers), clause bounds, nodes, axioms, readings, Skolem readings. 20 MB for
ore_ont_8982 (34 MB OWL; the existing certificate was 198 MB of JSON),
119 MB for ore_ont_12567 (1.2 million clauses).

**Trusted, in addition to section 16's list.** The parser (`parse.rs`, the
IRI registry's short names, which the output maps back to IRIs) and the
frontend's rewrites before `normalise` (the record is the ontology as
`normalise` receives it, as in the CB check); the recorder's translation of
`Axiom` into the dump's axioms (`el_front::source`, ten lines) and of
`Concept` into nodes (`Dumper::concept`); the dump writer's rows being the
rows `nf_all` read (the same function on a copy of the interner, checked to
leave the interner's length unchanged); the checker's text parser; the
textual identity of the main project's `srcOf`/`readA` (`ELFrontCheckDefs`)
with `lean-aeneas/NfCore/Read.lean`. Untrusted: the definer map, the
readings, the table, every index.

**Fragment.** Source: `SubClassOf`, `EquivalentClasses`, `DisjointClasses`
over `⊤`, `⊥`, names, `⊓`, `∃r.C` (named `r`); domains; role inclusions,
two-role chains, transitivity, reflexivity, symmetry (a symmetric role must
not reach an existential the check needs). Anything else (an ABox, ranges,
inverses, longer chains, other constructors, dropped source axioms) is
refused before the checker runs.

**Results on the 33 corpus files of sections 12-16** (release `km` of
5bd6810f plus the gate fix, checker of the same commit, cores 12-23, one
plain and one certified run per file, `tools/el_front/bench_front.py`; raw:
`/mnt/data1/leechuck/km-work/el-front/bench3.jsonl`, the earlier two-run pass
`bench2.jsonl` gives the same verdicts; `$HOME/tmp` is on `/mnt/data2`, which
was full during this session):

| verdict | files |
|---|---|
| accepted, answer byte-identical (md5) to the plain route | 25: 12087, 12351, 12387, 12567, 13106, 13591, 15976, 16586, 16596, 1821, 2082, 2486, 3274, 5566, 5769, 6835, 7340, 7370, 7578, 7908, 8671, 8982, 9400, 9413, 9499 |
| refused before the checker: the source has an ABox (class or role assertions, `SameIndividual`, `DifferentIndividuals`) | 8: 10073, 11315, 11899, 12898, 1579, 5295, 5481, 5596 |

The 25 include the GO/RO files whose clauses carry KM's role-chain automata
(`__ria__`, `__chain__`: 12351, 9400, 9499 with `regulates ∘ part_of ⊑
regulates`; 15976, 16586, 16596, 2082, 7908, 8671 with `overlaps`; 12567)
and every transitivity encoding (`__trans__`). Every refused run published
nothing (exit 6, empty output); a checker that answers `REJECT` refuses the
run (tested with a stub checker on 13591).

Overhead on the 25 accepted files: 125.6 s plain, 261.9 s certified in
total (2.09×); per file 0.91-0.98× on the small clause sets (13106, 13591,
1821, 5769, 6835: slightly faster, presumably the forced `elc` route; not
investigated),
1.8-2.8× elsewhere, 22.7 s to 57.6 s on ore_ont_12567 (1.2 million clauses:
checker 27 s, of which building the indices 4 s, the table 9 s, soundness
1.2 s, the source axioms 2.3 s; the rest parsing the 119 MB dump). The dump
and the checker account for 56.5 s of the 20 runs whose worker writes the
timing to the supervisor's stderr; the rest is the JSON source record, the
forced `elc` route and process start-up (not measured separately).

**Counterexamples / KM bugs.** None: no accepted answer differed from the
plain route, and no clause was found unsound against its source once the
readings were right (every rejection on the way was a weakness of the
checker or of the readings, fixed in the checker: role inclusions over
several steps, chains with inclusions on each side, `⊤ ⊑ C` through the
definer of `⊤`, disjointness through the definer of `C ⊓ D`).

**Builds and tests.** `tools/el_front/build_checker.sh` (the two checker
modules and the proofs, about 20 s on two threads once the main project is
built); `#print axioms` of `front_exact`, `front_incons`, `front_covers`:
`propext`, `Classical.choice`, `Quot.sound`. `cargo test --release --lib
el_front`: 1 passed (the source record keeps the EL axioms and flags an
ABox). The full engine suite was not rerun this session.

**What remains.**

* An ABox (8 of the 33): for EL without nominals the classification of a
  consistent ontology is that of its TBox, but the theorem then needs the
  source's consistency, which the route does not certify (a model of the
  ABox, or the positive-ABox certificate of `positive_abox_classify`).
* Ranges, inverse roles, chains of three or more roles, nominals: outside
  the dump's fragment (refused).
* The two theorems are joined by text, not by one Lean statement: the
  checker is in the main project (4.30, where `ELKMClausify`'s `OWL`
  semantics compiles) and `route_setup_exact` in `lean-aeneas` (4.36); the
  join is the shared definitions plus the trusted identity of the dump's rows
  with the rows `nf_all` reads.
* Speed: the table is pruned by re-checking every entry each round; tracking
  which entries a dropped one supports, and writing the source record in a
  compact form instead of JSON, would cut most of the overhead.
