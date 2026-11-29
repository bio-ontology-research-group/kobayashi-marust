# Rust refinement of the CB engine

Goal: tie what KM's consequence-based engine (`engine/src/engine.rs`,
`calc.rs`, `clause.rs`, `reasoner.rs`) publishes to the Lean theorems of
`docs/CB-ALGORITHM-PROOF.md`, so that the soundness and completeness results
apply to the actual Rust output and not only to the Lean model of it.

Status (2026-11-29, second session, branch `goal/cb-refine`, after merging
`goal/cb-algorithm` at `3892d7b5`): **per-run checkers for both halves of a
published CB classification, now with equality (functional roles, number
restrictions) and with the Sequoia literal order, fast enough for the whole
corpus, and a fail-closed certified mode in `km engine`.**  The completeness
half (nothing entailed is missing; "unsatisfiable" and "consistent" are right)
comes from the terminal state (`CertCheck`, `CertCheckE`), the soundness half
(every published superclass and unsatisfiable class is entailed) from the
insertion history (`CertHist`).  Corpus (section 5): the whole published CB
answer is proved exact for **20 of 23** ontologies (13 before), the
completeness half for one more (6246, Sequoia order; positive half see
section 5); no answer error was found.

## 1. Method and why

| method | what success proves | fits this code? |
|---|---|---|
| (a) Charon + Aeneas on a rewritten saturation core (as `docs/EL-RUST-REFINEMENT.md` on `goal/el-algorithm`) | the translated Rust functions compute the model's result for every input | No, not now. The CB loop is `engine.rs` (17,000 lines): per-context clause layers shared through `Arc`, back-subsumption masks, a redundancy trie, hash-map postings, a message queue with high-water marks, a central successor strategy keyed by trigger sets, r-Succ/r-Pred with demand gates. EL's rewrite was a 1,000-line loop with three store traits; here the stores and the scheduling *are* the algorithm, and the fairness argument (section 4.36 of the proof doc) is about them. Aeneas also runs on Lean 4.36, the CBAlg library on 4.30 with Mathlib; moving 33,000 lines of CBAlg is a project of its own. |
| (b) Verus / Creusot / Kani | invariants of the Rust code | No: rewrite in a verifier dialect, and the link to the Lean theorems would be informal. |
| (c) per-run certificate: the engine's terminal state, checked by a Lean-proved checker against the CBAlg closure conditions | *this run's* published answer is exact for the clause set it saturated | Yes. **Chosen.** |

Why (c) fits the CB proof in particular. `docs/CB-ALGORITHM-PROOF.md` already
states its completeness theorem for *any* context structure, not for a run of
the Lean procedure: `completeness` (and `state_*_iff`, section 4.8) takes a
state that is closed modulo subsumption (`ClosedG`) with the shape conditions
(`Shape`). Everything the refinement proof would have had to show about
engine.rs — that rules fire fairly (section 4.36), that subsumption deletion
keeps closure (4.34), that trigger skip, class-hypothesis dropping and unpushed
reachability concepts leave covering clauses (4.8) — is a property of the
*final state*, and a final state is finite and can be checked. The engine's
snapshot is then only a witness: a wrong or forged state is rejected, a
correct one proves the answer, whatever the Rust did to get there.

The existing CB certificate checkers (`lean/CB*Check.lean`,
`docs/CB-CERTIFICATION.md`) check the same snapshot (`KM_CB_LIVE_STATE`)
against a different completeness theory: nested-term clauses
(`CheckerTerm`), a source-level canonical model
(`CBSourceEqualityFreeCompleteness`), Hyper closure over *all* substitutions
including `σ(x) ≠ x`. That theory is stricter than the calculus and rejects
correct runs (defect B2 of `docs/CB-CERTIFICATION.md`: the six closure
checkers reject `D ⊑ ∃r.A`), and it is not connected to the CBAlg theorems.
So the new checker reuses the snapshot format, not the old closure checkers.
Their soundness half (`CBLiveInsertionDerivation`: every retained clause has
a checked derivation) is the natural partner for the positive half of the
answer; see section 6.

Hybrid kept open: if a part of the Rust becomes the bottleneck of checking
(e.g. a certificate too large to write), that part can move to Aeneas later;
nothing in (c) prevents it.

## 2. What is proved

Lean files (main project, Lean 4.30.0-rc2):

| file | content |
|---|---|
| `lean/ContextCalculus/CBAlg/Cert.lean` | `StateOK` (what a checker must establish about one state and one order: strict partial order with interface atoms downward closed, `ClosedG` or (`Closed0G`, `NoOfferShape`, no backward roles), guarded ontology, roots never edge targets, root clauses with empty body and no `y` atom, interface bodies and cores elsewhere); `cert_model` (ranks built from the order, then `completeness`/`completeness0`); `cert_sat`, `cert_consistent`, `cert_not_entails`; `kmOrd` = `rustLt` with every atom over `y` at the bottom and incomparable concepts (calc.rs `pred_lteq_base` since `f09e6252`, default regime) and its properties |
| `lean/ContextCalculus/CBAlg/CertCheck.lean` | (second session: contexts and ontology in arrays; a checked ontology index for Hyper (`idxOK`, `hyperAll_sound`); premise choices by depth-first search that stops once the partial resolvent is subsumed (`dfsOK_sound`); candidate premises from a table grouped by maximal head atom (`mkTab`, `mem_mkTab`); Succ covers decided on lists (`coverLB_sound`); the order takes a concept tie `ct`, `kmOrdT`, so the Sequoia order is a second instance) the decoded snapshot `Snap` (ontology clauses, per context: clause lists, core, successor edges, root flag); KM's order as a Boolean function (`ltB_iff`); Boolean checks for Core, core facts, Hyper (`hyperOK_sound`: enumerates substitutions over the context's terms and premise choices over maximal clauses, skipping clauses whose body symbols are not maximal anywhere), Pred (`predOK_sound`), Succ with covering clauses (decided directly on `SuccCovers`, fast path `covers_of_hyp`), r-Succ, the no-offer shape, guardedness, shape; `check`; **`check_sound`**: `check = true → StateOK O st kmOrd isRoot`; **`check_entails`**, **`check_unsat`**, **`check_consistent`** |
| `lean/ContextCalculus/CBAlg/CertHist.lean` | (second session: the `nothing` concepts come from a checked table, `nthOKB`; Finset inclusion decided by running through the first set, `subF` — the instance found before enumerated the whole atom type and made the history check 200 times slower) the positive half: events (context, clause, justification `core`, `taut` for Succ/r-Succ hypotheses, `hyper k σ prem`, `pred j i prem`, premises are earlier events); `evOK` recomputes `hyperRes`/`predRes` and asks that the recorded clause weaken it, also dropping head atoms of concepts with an ontology clause `B(x) → ⊥` (`weakNB`, `valid_weakN`: KM's `filter_head` drops `nothing` concepts); **`hist_valid`** (every event valid for its context's core, by `hyper_valid`, `pred_valid`), **`state_valid`** (every final clause, through a per-clause event witness), **`hist_entails`**, **`hist_unsat`**, **`hist_inconsistent`** |
| `lean/ContextCalculus/CBAlg/CertCheckE.lean` | the checker **with equality**: the snapshot decoded into the ground clauses of `EqGlobal` (equations between local terms, predicate atoms over one term) and ontology clauses with head equations/inequations (`OClauseE`); `checkE` checks every rule of `EqGlobal.ClosedE` (Hyper with equality heads, Eq into equations, inequations and predicate atoms, Factor, Succ with covering clauses, r-Succ, Pred, core facts) for every premise maximal in the *engine's* order `EqRust.engLt`, the shape `ShapeE`, `GuardedE` and `IneqOK`; since every literal maximal for the rank `rlr B` is maximal for `engLt` (`rlr_ext`), **`closedE_of`** and **`shapeE_of`** give `ClosedE`/`ShapeE` for `rlr B` and every `B` at once, and `completenessE` the readouts **`checkE_entails`**, **`checkE_unsat`**, **`checkE_consistent`**; `eqFree` with **`entailsE_of_eqFree`**, `unsatE_of_eqFree`, `not_consistentE_of_eqFree` (a model with equality is a model of the equality-free clauses: the positive half of a run whose derivations use only those clauses) |
| `lean/ContextCalculus/CBAlg/EqGlobal.lean` (changed) | `ClosedE.succ` admits a covering successor clause instead of the hypothesis (`CoversE`, **`supp_of_cover`**): the engine keeps clauses derived from a Succ hypothesis, not always the hypothesis (3640, 10951); `EqProc`, `NonVacuity` adapted (`Or.inl`) |
| `lean/CBAlgCertCheck.lean` | executable `cbalg-cert-check SNAPSHOT.json [ENGINE_OUT.json]` (lakefile entry); decodes the history when present, maps premise clause ids to events, and, where KM's recorded Pred evidence is missing or does not check, searches a Pred derivation itself (untrusted; `evOK` re-checks it) |

Statement in words. If `check` accepts the decoded snapshot, then for every
root context `q` whose core is `{A(x)}`:

* if the clause set entails `A ⊑ B`, then `q` holds the empty clause or the
  unit `→ B(x)` (`check_entails`);
* if `A` is unsatisfiable, `q` holds the empty clause (`check_unsat`);
* if some root lacks the empty clause, the clause set is consistent
  (`check_consistent`).

With an accepted history (`state_valid`), conversely, every unit
`→ B(x)` in the root of `A` is an entailment (`hist_entails`), the empty
clause there an unsatisfiable class (`hist_unsat`).

The executable then checks the worker's published rows against both: every
unit `→ B(x)` of the root of `A` must be published in the row of `A`, every
published superclass must be such a unit, and `owl:Nothing` must be
published exactly where the root holds the empty clause. An accepted run
therefore publishes exactly the entailed superclasses and exactly the
unsatisfiable classes, and a correct "consistent", for every class that has a
root context.

No `sorry`, no new axiom, no `native_decide`. `#print axioms`: section 7.

## 3. What is trusted

* Lean's kernel and compiler (the checker runs as compiled code).
* The decoder in `CBAlgCertCheck.lean`: the term layout of calc.rs
  (`X = 2^16−1`, `Y = X−1`, neighbour variables `Y−i`, Skolem terms from
  `2^20`), the reading of `source_ontology` as the clause list the engine
  saturated, of `concept_names` as the name table, and of the root's
  `query_concept`. It fixes *what* the theorem is about.
* That `source_ontology` is the engine's input. `Engine::prepare` can add
  clauses (domain singletons, ground equalities) only with individuals, which
  the decoder rejects; the frontend's clausification (OWL → clauses) is the
  subject of the proof doc's frontend theorems (`km_sriq_enc_entails_iff`,
  `km_sriqg_enc_entails_iff`, `FrontPosS`), not of this checker.
* For equality runs: the decoding of `equality`/`inequality` literals
  (head equation → positive part, head inequation → negative part, the
  engine's orientation is *checked*, `ShapeE.eqF`), and of the ontology's
  head (in)equations into `heq`/`hne`.  For the positive half of an
  equality run the decoder builds the equality-free snapshot over
  `eqFree O` (computed by the Lean function) and maps ontology indices to
  it; a derivation that names a clause with equality is refused.
* The concept order regime: read from the snapshot
  (`root_concept_order_mode`, `non_root_concept_order_mode`, must agree;
  `incomparable` or `sequoia` with `concept_internal`).  Picking the wrong
  regime cannot make a wrong answer pass: both are strict partial orders
  (proved), and the readout lemma then applies to whichever was used.
* Untrusted lookup data that the checker verifies before use: the ontology
  index (`idxOK`), the `nothing` concept table (`nthOKB`).
* The comparison of units with the published rows (string match on names);
  the orchestrator's later mapping of the worker's rows to `km classify`
  output (filtering internal names, IRIs).
* **Not trusted**: engine.rs, calc.rs, clause.rs, the snapshot writer, the
  order the engine used, its scheduling, deletion and optimisations. The
  snapshot is a witness; the order is recomputed by the checker.

What is *not* covered: classes without a root context (they are not
in the snapshot's roots and the checker says nothing about them), and inputs
outside the fragment (below).

## 4. Fragment

Accepted: clauses of `CBAlg/Basic.lean` (`OClause.Guarded`): concept and
role atoms between `x` and `y`/`z_j`/`f_i(x)`; and, with `CertCheckE`,
clauses with head equations and inequations between neighbour variables and
Skolem terms (`OClauseE`, `GuardedE`, `IneqOK`: functional roles,
`≤ n R.C`, `≥ n R.C` in KM's normal form).  No individual, no `R(x,x)`, no
ground context: the decoder reports `UNSUPPORTED`.

Orders: the default regime (concepts on one term incomparable) and the
Sequoia regime (`KM_SEQ_ORDER`: internal definers ordered by iri above
named concepts, named concepts incomparable; `Cert.seqB`).  In the Sequoia
regime the completeness readout holds for named concepts `B` only
(`kmOrdT_min` needs `B` below no concept), which are the published ones.
With equality only the default regime is supported (`EqRust.engLt` has
concepts incomparable; the Sequoia rank for `rlr` is not built), so 2678
(equality and Sequoia) is rejected.

## 5. Results on corpus ontologies

### 5.1 Second session (2026-11-29, after the merge of `goal/cb-algorithm`)

Binary `km-merged` = `goal/cb-refine` at `a5b6c7c4` (merge of the CB
reader guard `2703625f`), release build; checker `cbalg-cert-check-4`
(`7538f59e`); both in `/mnt/data1/leechuck/km-work/cb-refine-bin/`.
Driver `tools/cb_refine/run_all.sh KM CHECKER OUTDIR LIST TIMEOUT`: keeps
the worker input (`KM_KEEP_CLAUSES`), runs `km engine` plain and with
`KM_CB_HISTORY=1 KM_CB_LIVE_STATE`, compares the two outputs, runs the
checker on snapshot and output.  Snapshots in
`/mnt/data1/leechuck/km-work/cb-refine-snap2/`, log
`$HOME/tmp/cb-refine/all4.log`.

| result | ontologies |
|---|---|
| whole CB answer proved exact (both halves), default order | 20: 338, 1034, 1618, 1793, 2195=, 2228, 2237, 2333, 2557, 3231=, 3640=, 3931=, 4897, 5404, 7639=, 10951=, 13277, 13759, 15098, 15791 (`=`: with equality) |
| whole CB answer proved exact, Sequoia order | 1: 6246 |
| rejected: equality *and* Sequoia order (not supported, section 4) | 1: 2678 |
| 1272 (30,916 contexts, 773,241 clauses) | checker did not finish (over 10 min CPU with `cbalg-cert-check-7`, over 40 min before the indexes); see below |

With the history on, the worker's output was byte-identical to the plain
run on all 23.  On the six equality runs other than 2678 no context clause
holds an equation (functional and `≤ n` clauses fire only trivially), and
every recorded derivation uses equality-free ontology clauses, so the
positive half goes through `eqFree` (section 2).

Checker time (both halves, compiled Lean, checker `cbalg-cert-check-5` =
`ca052998`; engine time with history in brackets; log
`$HOME/tmp/cb-refine/all5.log`): under 0.4 s on 14 inputs, 2.0 s 5404
(0.6 s), 2.1 s 3640 (0.1 s), 3.0 s 2333 (0.7 s), 3.2 s 4897 (0.8 s),
4.1 s 3931 (0.1 s), 13.5 s 3231 (0.5 s), 13.7 s 10951 (0.6 s), 24 s 6246
(8.3 s; completeness half alone 16 s with `cbalg-cert-check-7`, which adds
a hashed symbol dedup).  Before this session: 733 s on 5404, over 25 min on 2333, 18 s on
1618 (now 0.3 s).  What made the difference (all proved, section 2): the
`decide` on Finset inclusion picked the `Fintype` instance and enumerated
every atom of the signature (history check: 40 s → 0.2 s on 2195); the
Succ check recomputed the successor's clause Finset for every head atom
(5404 completeness: 120 s → 8 s); contexts and ontology in arrays instead
of lists; a checked ontology index for Hyper; premise choices by pruned
depth-first search instead of enumerating every combination (6246: over
300 s → 180 s); candidate premises from a hash table; a subsumption index
(clauses by first head atom, each entry shown to be a clause of the
context: 6246 139 s → 17.5 s for the completeness half); linear (not
quadratic) history decoding.  The equality checker (3231, 10951) still
enumerates premise combinations (`allFns`); the same DFS would apply.

Why 1272 is still slow: three contexts hold 37,463–38,477 clauses and are
the successor of many contexts (61,550 edges in all).  The Pred condition
is per edge and per function-free clause of the successor, so the checker
visits about 6.7·10⁹ (edge, clause, atom) triples, almost all vacuous (a
body atom without a premise in that parent).  Fix (not done): index each
successor's clauses by their first body atom once, and per edge visit only
the buckets of the parent's maximal atoms over `f_i` (pulled down), plus the
clauses with empty body; soundness needs only that a skipped clause has a
body atom without a premise (`down (up i b) = b` for interface atoms).

Certified mode (`KM_CB_CBALG_CHECKER`, section 7): on 338, 1793, 2195,
3640, 5404 the published bytes equal the plain run and the worker exits 0;
with a checker that fails (`/bin/false`) or is missing, the worker prints
nothing and exits 5.

**Counterexamples (answer-changing): none** in this session either.

### 5.2 First session (2026-11-28/29)

Binary: `goal/cb-refine` at `7389f08b` (engine unchanged), release build,
`/mnt/data1/leechuck/km-work/cb-refine-bin/km-base`. For each ontology:
`km classify` with `KM_KEEP_CLAUSES` to keep the worker input, then
`km engine` on it with `KM_CB_LIVE_STATE`, then the checker. Corpus:
`v150-corpus/files/`; list `tools/cb_refine/corpus.txt` (the 13 ontologies
the CB engine publishes by default on the ORE-592 routing run of
`goal/ht-usage-test`, plus 10 that route to CB under the checker modes).
Driver `tools/cb_refine/snapshots.sh`; snapshots in
`/mnt/data1/leechuck/km-work/cb-refine-snap/`.

| result | ontologies |
|---|---|
| whole CB answer proved exact (both halves) | 13: 338, 1034, 1618, 1793, 2228, 2237, 2557, 4897, 5404, 13277, 13759, 15098, 15791 |
| completeness half proved; positive half accepted by the first history checker build (104 s, before the `nothing` weakening and the Pred fallback search), the current build exceeds 25 min (the fallback search is quadratic in the context's events) | 1: 2333 |
| in the fragment, checker did not finish in 15 min | 1: 1272 (30,916 contexts, 773,241 clauses) |
| unsupported: equality (functional roles, number restrictions) | 7: 2195, 2678, 3231, 3640, 3931, 7639, 10951 |
| rejected: Sequoia order regime | 1: 6246 (also 2678) |

The positive half needs the run's insertion history: `KM_CB_HISTORY=1
KM_CB_LIVE_STATE=snap.json km engine < clauses.json` (driver
`tools/cb_refine/check_corpus.sh`). With the history on, KM keeps one engine
without the shared base layer; the worker's output was byte-identical to the
plain run on all 23.

Checker time (Lean, compiled), both halves: under 1 s on 9 inputs, 3 s
(1793), 17 s (4897), 18 s (1618), 733 s (5404; the untrusted Pred search of
the decoder dominates), 2333 over 25 min (see table). Completeness half alone: under 1 s on
11 inputs, 6 s (1618), 10 s (4897), 104 s (2333), 120 s (5404). The engine
takes 0.02–0.4 s. The cost is the list-based data (context lookup by
`List.get`, subsumption by linear scan, every ontology clause tried against
every context); section 6, item 3.

Speed of the engine (`km classify`, best of 3, binary `km-base` =
`7389f08b` against `km-fix` = `d4061326`, which adds the `KM_CB_HISTORY`
switch and the evidence fix below; `tools/cb_refine/speed.sh`, log
`$HOME/tmp/cb-refine/speed.log`): outputs byte-identical on all 23; total
4.54 s against 4.47 s, every input within ±0.03 s except 15791
(0.19 → 0.16 s) and 1272 (2.70 → 2.74 s), i.e. noise. `km engine` with
`KM_CB_LIVE_STATE` (one engine, one thread, snapshot written) against
without: 0.02 → 0.02 s typical, 1.37 → 6.54 s on 1272.

Tampering: dropping one published superclass from a row of 1793's worker
output gives `REJECT … missing 1` (`AbessiveCase ⊑ Abstract entailed (unit)
but not published`); deleting one unit clause from a root of 1793's snapshot
gives `REJECT closure or shape check failed`.

**Counterexamples (answer-changing): none.** On every accepted run the
engine's terminal state is closed under the CBAlg rules with KM's order, and
every unit is published; every published superclass is a unit with a
checked derivation. So on these runs the trigger skip, class-hypothesis
dropping, unpushed reachability concepts, subsumption deletion and the
scheduling of engine.rs (sections 4.8, 4.34, 4.36, 5 of the proof doc) left
the state closed: for these runs the fairness rule of section 4.36 and the
covering-clause conditions are checked, not trusted.

**Departures from the model found (none changes an answer):**

1. *`nothing` concepts* (engine.rs `filter_head`): KM drops a head atom
   `B(t)` when the ontology has `B(x) → ⊥` (seen on 5404: Hyper with
   `Q112(x) → Q111(f(x))` recorded as the empty clause). The Lean model's
   rules keep the atom. Sound: `valid_weakN` (CertHist) accepts exactly this
   weakening, and the completeness half is unaffected (the recorded clause is
   stronger).
2. *Wrong Pred evidence* (engine.rs `find_pred_provider_path`, certificate
   producer only): the evidence reconstruction removed the resolved atom from
   the provider's *body* as well as its head, so a hypothesis `p → p`
   "resolved" `p` away and the recorded provider path was one production
   never took (5404, event 11453: payload `Bag(x) ∧ r1(f(x),x) → C10(f(x))`,
   provider `Bag(x) → Bag(x)`, recorded clause without `Bag(x)`). Production
   Pred (`pred_from_neighbor`) keeps the body. **Fixed** in `d4061326`
   (provider body kept whole); the existing `CBLiveInsertionDerivation`
   checker would have rejected such evidence (fail closed), so no published
   answer was affected. 192 of 15,030 Pred events on 5404 carry no evidence
   at all (the reconstruction finds no path); the decoder searches a
   derivation itself for those.

A Python prototype of the same conditions (`tools/cb_refine/closure_proto.py`,
untrusted) agrees with the Lean checker on all inputs both finished.

## 6. What remains

Done in the second session: equality (item 2 of the first list), checker
speed (item 3, except 1272 and the slow 6246), the Sequoia order (item 4),
the opt-in fail-closed gate (item 7).  Open, in order of value:

1. **1272** (30,916 contexts): see section 5.1; the cost is the Pred check
   over the clauses of three 38,000-clause successor contexts, once per
   incoming edge.  Next step: the body-atom index described there.
2. **Equality with the Sequoia order** (2678): `EqRust.rlr` puts `B` first
   and the other concepts in an arbitrary order; a rank that extends
   `engLt` with the Sequoia tie (internal definers by iri above named
   concepts) and proves `rlr_ordOK`/`rlr_least` for named `B` would let
   `CertCheckE` take the tie as `CertCheck` does.
3. **Positive half for runs with equations in context clauses**: today a
   run whose history uses an ontology clause with equality (or whose
   contexts hold equations) is refused for the positive half (2678 only in
   the corpus).  A `CertHistE` with events for Eq, Factor, Ineq and Hyper
   with equality heads has its validity lemmas ready in `EqProc`
   (`hyperG_valid`, `supP_valid`, `supN_valid`, `fact_valid`, `supR_valid`,
   `predG_valid`).
4. **Record Pred providers at derivation time** (engine.rs, opt-in): not
   done.  The evidence is reconstructed right after each Pred
   (`pred_rule_evidence`, exact-match search over the providers), misses
   1–2 % of events, and the decoder searches those itself; after the speed
   work above this costs well under a second on every corpus input, so it
   is no longer the bottleneck.  Doing it means carrying a provider path
   through `pred_from_neighbor_ordered`, `pred_local_inner` and
   `PredResultBuffer` (whose antichain pruning replaces partials) — about
   200 lines of engine code, byte-identical output to be checked on the
   corpus.
5. **Nominal engine-state conditions as per-run checks** (`PosRunOK`,
   `PredOrig`, the demand gate, H4, delivery supports on the ground
   context): not started.  None of the 23 corpus runs has a ground context
   or an individual (the decoder rejects both), so there is no run to test
   it on here; first step unchanged: decode the ground context and the
   individual terms, then check `PosRunOK`'s closure fields the way `check`
   checks `ClosedG`.
6. **Frontend shapes per run**: not started; `source_ontology` is still
   trusted to be KM's encoding of the OWL input (section 3).  The checker
   does verify per run that the clause set it reasons about is guarded
   (`guardedB`, `guardedEB`) and meets `IneqOK`.  A per-run check would
   decode the typed source (`cb_typed_source`), compute the encoding of
   `FrontSRIQ`/`FrontCard` in Lean and compare it with `source_ontology`.
7. Classes without a root context are still outside every check.

## 7. Building and checking

```bash
cd lean
lake build ContextCalculus.CBAlg.CertCheckE cbalg-cert-check
.lake/build/bin/cbalg-cert-check SNAPSHOT.json ENGINE_OUT.json
```

Snapshots: `KM_CB_HISTORY=1 KM_CB_LIVE_STATE=snap.json km engine <
clauses.json > out.json` (worker input from `KM_KEEP_CLAUSES=dir km
classify …`).  The executable picks the equality checker when the ontology
has an equality or inequality literal, the order from the snapshot's
concept order modes.  Output `ACCEPT …; positive half checked true; problems
0` means both halves hold for every root; `REJECT` names the first failing
part (diagnostic only); `UNSUPPORTED` means outside the fragment.

**Certified mode** (`engine/src/cli.rs`, opt-in):

```bash
KM_CB_CBALG_CHECKER=/path/to/cbalg-cert-check km engine < clauses.json
```

turns the history and the snapshot on (in `KM_CB_CBALG_DIR`, default the
system temporary directory, removed afterwards unless `KM_CB_CBALG_KEEP`),
serialises the answer, runs the checker on both, and publishes the answer
only when the checker accepts with the positive half checked; otherwise it
prints nothing and exits 5 (as the existing `KM_CB_LEAN_REQUIRED` gate does
on rejection).  The `km classify` orchestrator is not changed: it treats
exit 5 like any refusing worker.

Full library build after the `ClosedE.succ` change: `lake build
ContextCalculus`, 9183 jobs, no error (2026-11-29).

Axioms (file `tools/cb_refine/ax.lean`, 2026-11-29): `cert_model`,
`cert_not_entails`, `check_sound`, `check_entails`, `check_unsat`,
`check_consistent`, `hyperOK_sound`, `predOK_sound`, `hist_valid`,
`state_valid`, `hist_entails`, `hist_unsat`, `hist_inconsistent`,
`hyperAll_sound`, `coverLB_sound`, `dfsOK_sound`, `subH_sound`,
`mkSubH_in`, `mem_mkTabH`, `mem_dedupS`,
`kmOrdT_min`, `CheckE.SnapE.closedE_of`, `shapeE_of`, `checkE_entails`,
`checkE_unsat`, `checkE_consistent`, `EqGlobal.completenessE`,
`supp_of_cover`, `EqRust.kmE_entails_iff_eng`: `[propext,
Classical.choice, Quot.sound]`; `valid_weakN`, `nthOKB_sound`,
`seqB_trans`, `entailsE_of_eqFree`, `unsatE_of_eqFree`,
`not_consistentE_of_eqFree`: `[propext, Quot.sound]`.  No `sorry`, no new
axiom, no `native_decide`.
