# Rust refinement of the CB engine

Goal: tie what KM's consequence-based engine (`engine/src/engine.rs`,
`calc.rs`, `clause.rs`, `reasoner.rs`) publishes to the Lean theorems of
`docs/CB-ALGORITHM-PROOF.md`, so that the soundness and completeness results
apply to the actual Rust output and not only to the Lean model of it.

Status (2026-11-30, sixth session, branch `goal/cb-refine`): **all 23
CB-routed corpus ontologies have their whole published answer proved exact
per run for the clause set the engine saturated.**  The **frontend half**
(section 5.0a) now proves the answer exact against the DL source on
**22 of the 23** (17 after the fifth session): this session added
3231 and 4897 (`__ria__` automata over role hierarchies with transitive
roles: `FrontRIAX`, `FrontCheckR`), 7639 (at-most-one restrictions:
`FrontCheckQ`), 1618 (`≥1` as `∃`; the bottom prepass is off under the
certified route), 1272 (inclusions between pruned symmetric roles, the closure set closed under pruned pairs, a linear-time check).  Still refused: 2678 (an ABox in the source,
and KM's sort clauses for data values).  **`km classify --cbalg-checker
CHECKER`** publishes only answers the Lean-proved checker accepted and exits
6 with nothing published otherwise (with `KM_CB_CBALG_FRONT_REQUIRED` also
the frontend half).  No answer error was found.  Section 5.0d.

Seventh session (2026-11-30, section 5.0f): **certified `km classify`
publishes on 22 of 23** (14 before), byte-identical to plain `km classify`
on every published one.  The 8 ontologies with a positive ABox (1034, 2237,
2333, 2557, 3640, 10951, 15098, 15791) are now published against the source
**with its ABox**: `FrontCheckA` proves that a consistent ABox changes no
named subsumption of a nominal-free source (disjoint union of a TBox
countermodel and a model of the knowledge base) and checks consistency per
run with the one-point model of a positive source.  Number restrictions
above one (`≤n`, `≥n`): `FrontCheckN`, synthetic probes only.  Still
refused: 2678 (data-property assertions and KM's sort clauses).

Tenth session (2026-12-01, section 5.0j): a **publication audit** (the
printed answer must equal the rows the checker read; unchecked
`--realize`/`--properties`/`--top` outputs refused), a query-relative
nominal check (`FrontNomQ`) and inverse roles in class expressions.  On
the 718-input sample: 256 published (corpus 114, probes 142; before 206),
all byte-identical to plain.

Eleventh session (2026-12-01, section 5.0k): loops with transitive roles
(`FrontSelfNT`, checker 42), the routes that print rows of unsatisfiable
classes (a decision for the user, not changed), test environment leaks.
Core set: 22 of 23 published, byte-identical.  On the 718-input sample:
259 published (corpus 114, probes 145; before 256), all byte-identical to
plain.

Eighth session (2026-11-30, section 5.0h): **nominals** in both halves
(`FrontNom`): any polarity, with an ABox (kept as nominal axioms),
transitivity and chains, equality-free runs.  On the 718-input sample
certified `km classify` publishes 156 (corpus 114 of 300, probes 42 of 418;
before: 113 and 21), all byte-identical to plain.

Per-run checkers for both halves of a published CB classification: the
completeness half (nothing entailed is missing; "unsatisfiable" and
"consistent" are right) from the terminal state (`CertCheck`, `CertCheckE`),
the soundness half (every published superclass and unsatisfiable class is
entailed) from the insertion history (`CertHist`).  Third session: section
5.0; what remains: section 6.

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
| `lean/ContextCalculus/CBAlg/EqRustT.lean` | (third session) `engLtT fr rid ct`: the engine's order with equality and a concept tie (`engLtT_false`: the tie `false` is `EqRust.engLt`); `rlrT B`: concepts other than `B` ranked by the number of concepts below them (`crk`, `crk_mono`); **`rlrT_ext`** for `B` below no concept (`BMin`), **`rlrT_ordOK`**, **`rlrT_least`**.  `CertCheckE` now takes the tie `ct` throughout; its readouts ask `ct` irreflexive and transitive and, for `checkE_entails`, `B` below no concept |
| `lean/ContextCalculus/CBAlg/FrontCheck.lean` | (fourth session) the **frontend half**.  DL syntax (`GC`, `GAx`: concepts with negation, `⊓`, `⊔`, `∃R.C`, `∀R.C`, roles and inverses; concept and role inclusions) and semantics (`DModel`, `DEntails`, `DUnsat`, `DConsistent`); `ent`: a sound test of validity under global axioms (truth tables over the atoms, `∀R.C` read as `¬∃R.¬C`, monotonicity of `∃` between atom pairs decided recursively, facts with a pure literal dropped; **`ent_sound`**); a clause over `x` and at most one neighbour joined by one role atom as its formula at `x` (`shapeOf`, `form`, **`shape_iff`**); `frontOK`: every clause holds in every source model with definers read by `psi` and Skolem functions as witness functions of their owners (**`model_of_dmodel`**), every source axiom follows from facts of the clauses, derived lemmas and, for inverse bridges the frontend pruned, enlarged roles (**`dmodel_of_model`**, `model_enl`, `lem_valid`); readouts **`front_entails`** (`Entails O A B ↔ DEntails S A B` for names `A`, `B`), **`front_unsat`**, **`front_consistent`** |
| `lean/ContextCalculus/CBAlg/EqNoOffer.lean` | (fifth session) equality **without r-Succ**: `ClosedE0` (`ClosedE` without the r-Succ field), `NoInnE` (no backward ontology atom), `NoOutY` (no context head `R(x,y)`); `addHyp` adds `B(y) → B(y)` for every concept to every non-root context; **`closedE_addHyp`** (the enlarged structure is `ClosedE`: a hypothesis can only be a Hyper premise for `B(z_j)` with `σ(z_j) = y`, whose forward guard `R(x,z_j)` has no premise; Eq cannot rewrite `y`; Pred with a hypothesis is subsumed by its premise), **`shapeE_addHyp`**, **`completenessE0`** (same readout as `completenessE`, root unchanged) |
| `lean/ContextCalculus/CBAlg/CertCheckE.lean` (changed) | `checkE` asks r-Succ closure **or** `noOfferB` (no backward ontology atom, no context head `R(x,y)`); `closedE0_of`, `closedE_of` (with r-Succ), **`complE_of`** (the model either way); readouts unchanged in statement |
| `lean/ContextCalculus/CBAlg/CertHistE.lean` | (fifth session) the **positive half with equality**: events over the clauses with equations (`EvE`, `JustE`: core, taut, Hyper with equality heads `hyperG`, Pred `predG`, Eq into a predicate atom `supR`, an equation `supP`, an inequation `supN`, Factor `fact`); `evOKE` recomputes the conclusion, `weakNBE` drops `nothing` atoms (`valid_weakNE`); **`histE_valid`**, **`stateE_valid`**, **`histE_entails`**, **`histE_unsat`**, **`histE_inconsistent`** (`ValidG`, `ModelE`) |
| `lean/ContextCalculus/CBAlg/FrontCheckE.lean` | (fifth session) frontend half with **functional and inverse-functional roles**: KM's schema `R(x,z_i) ∧ R(x,z_j) → z_i ≈ z_j` (`funSch`), `frontOKE`, `DModelE`; **`front_entailsE`**, `front_unsatE`, `front_consistentE` |
| `lean/ContextCalculus/CBAlg/FrontTransX.lean` | (fifth session) the closure construction of `FrontTrans` for KM's actual lists: `AdmX` (an `AdmC` clause up to atom order over clauses of the list up to order, or a first-step `Γ(x) ∧ T(x,z₀) → Δ(x)`, or a last-step `T(x,z₀) ∧ ⋀C(z₀) → ⋁D(z₀)` clause), **`close_modelX`**, `admB` with **`admB_sound`** |
| `lean/ContextCalculus/CBAlg/FrontCheckT.lean` | (fifth session) frontend half with **transitive roles** (and functional ones): markers `__trans__T__C` read as `∃T.C` (untrusted `psi`), the propagation clause `T(x,z₀) ∧ P(z₀) → P(x)` justified by transitivity (`transB`); completeness through the closure (roles of `Tc` ⊇ the transitive ones, untrusted) of the model with the pruned bridges restored (`dmodelT_of_modelE`; `enl` of the closure is the closure); **`front_entailsT`**, `front_unsatT`, `front_consistentT`; `entails_liftE` etc. for equality-free runs |
| `lean/ContextCalculus/CBAlg/NVCertE.lean` | (fifth session) non-vacuity: a snapshot accepted by `checkE` only through `noOfferB` (`nv_checkE`, `nv_rsucc_fails`, `nv_completenessE0_hyps`, `nv_consistent`); a history with Hyper (equality head) and Eq accepted (`nv_histE`, `nv_histE_entails`, `nv_histE_eq`); `frontOKE` with a functional role (`nv_frontOKE`, `nv_front_entailsE`); `frontOKT` with a transitive role in KM's atom order (`nv_frontOKT`, `nv_admX`, `nv_front_entailsT`) |
| `lean/ContextCalculus/CBAlg/FrontRIAX.lean` | (sixth session) the RBox closure of `FrontRIA` for KM's actual clause lists, chains `(T,T,T)` only: `gen_letters`, `simple_of_out`, `first_edge`, `last_edge`, **`mirror`** (inverse bridges closed under the RBox survive the closure), runs `AccC` of the automaton the clause list defines (states are concepts, `none` is the filler), **`accC_run`**, the decision `goodB` with **`goodB_sound`** (a closed triple set: every word of `R` has a run) |
| `lean/ContextCalculus/CBAlg/FrontCheckR.lean` | (sixth session) frontend half with `__ria__` and `__trans__` markers over role hierarchies with transitive roles: marker readings as disjunctions (`disjs`, `covL_sound`, `moveOK_sound`, told inclusions `upsD_sound`, inverses of transitive roles `tx_trans`), admissibility `admR` (**`admR_clause`**), `frontOKR`; **`modelR_of_dmodelT`**, **`dmodelR_of_modelE`**, readouts **`front_entailsR`**, `front_unsatR`, `front_consistentR` |
| `lean/ContextCalculus/CBAlg/FrontCheckQ.lean` | (sixth session) at-most-one constraints `A ⊑ ≤1 R.C` (`QFunc`, `DModelQ`), KM's schema `Q(x) ∧ R(x,z_i) ∧ R(x,z_j) ∧ P(z_i) ∧ P(z_j) → z_i ≈ z_j` (`qsOK`), `frontOKQ` (`frontOKT` on the other clauses); **`modelQ_of_dmodelQ`**, **`dmodelQ_of_modelE`**, **`front_entailsQ`**, `front_unsatQ`, `front_consistentQ` |
| `lean/ContextCalculus/CBAlg/NVCertR.lean`, `NVCertQ.lean` | (sixth session) non-vacuity: `nv_frontOKR` (the 3231 shape), `nv_frontOKQ` (`A ⊑ ≤1 r.⊤`), both by `decide +kernel`, and their readouts |
| `lean/ContextCalculus/CBAlg/FrontCheck.lean`, `FrontCheckT.lean` (changed) | (sixth session) `bridgeOK` also admits an inclusion between enlarged roles whose partners are included (`incPru`, `rinc_apply`, `model_enl`); `frontOKT` walks the clause list against the `frontOK` list in one pass (`walkB`, **`walkB_sound`**) before falling back to the quadratic check |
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
  the decoder rejects.
* **Frontend half** (fourth session; where it accepts, the clausification
  is *checked*, not trusted): the parser and the source-level rewrites
  before clausification (top-role elision, rule lowering, datatype
  definition inlining, ABox removal; no-ops or absent on the 12 inputs),
  i.e. that `cbalg_source` is the OWL file's content; the decoding of
  `front.json` (`fSource`: n-ary `⊓`/`⊔` folded into binary ones,
  equivalence as two inclusions, disjointness as `C ⊓ D ⊑ ⊥`, the RBox rows
  `subrole`, `inverse`, `domain` as `∃r.⊤ ⊑ A`, `range` as `⊤ ⊑ ∀r.A`);
  matching of source names with the snapshot's `concept_names` and
  `role_names`; KM's datatype clauses (x-only clauses over `__dt__` names,
  e.g. disjointness of distinct value spaces) taken as source axioms (the
  datatype theory).  Fifth session: `functional`/`inverse-functional`
  axioms decoded into the role list `Fs`, `transitive` (axioms and RBox
  rows) into `Ts`, `symmetric` and the RBox row `fenced symmetric-role R`
  into `R ⊑ R⁻`; a `transitive R` for a role outside the clause signature is
  skipped (any other mention of that role is refused, so its transitivity
  constrains nothing).  A source with a dropped axiom, an individual, a
  number restriction inside a concept, a role chain or another `fenced` row
  is refused (`front checked false: unsupported`).  Untrusted (checked):
  the readings `∃T.C` of the `__trans__` markers, the closure role set `Tc`.  The definers table (`psi`), the Skolem owners, the
  pruned-bridge pairs and the hint tables are untrusted.  Rows of definers
  (`Q_…`) are not DL names; the orchestrator drops them (trusted below).
* Sixth session, frontend decoding: `≥1 R.C` (source concepts and
  `at-least` definers with `n = 1`) as `∃R.C`; `A ⊑ ≤1 R.C`, also as a
  conjunct of a right side, as the constraint `(A, R, C)` of `DModelQ`
  (other numbers and other positions are refused); an `inverse` axiom with
  one role outside the clause signature is skipped (that role is read as
  the converse of its partner; a second partner, or that role also
  symmetric, transitive or a chain target, is refused); the role of a
  `fenced` RBox row is the local name of its first IRI (after the last `#`
  or `/`).  Untrusted (checked): the `__ria__` marker readings, the
  transitive roles `Tx` (declared or inverse of declared, `txB`), the
  non-simple roles, the at-most definer readings.
* Seventh session, frontend decoding: the ABox of the source (exported by
  `frontend/cbalg_source.rs` as `["ca", C, a]` and `["ra", r, a, b]`; the
  parser has already swapped an assertion over an inverse role) as
  `ABoxS`: a name of the clause signature is that source name, any other
  name an extra name of the ABox (`inl`/`inr`, matched by name like the
  TBox).  Any other ABox axiom (`SameIndividual`, `DifferentIndividuals`,
  negative role assertions) and any source with data-property assertions
  (count `data_assertions` from the parser's profile) is refused.  That the
  record holds every ABox axiom of the file stays trusted (the parser, as
  for the TBox).  `≤n R.C` (any `n ≥ 1`) and `≥n R.C` (`n ≥ 2`) as
  conjuncts of a right side are constraints `(G, R, C, n)` of `DModelN`;
  elsewhere they are refused.  Untrusted (checked): the `≥n` function table
  `gtab`, the groups `gw`, the at-least and at-most definer readings.
* Eighth session, frontend decoding: `{"Nominal": o}` as the proxy name
  `__nom__o` with the semantics `NomS` (exactly one element); a source
  class name starting with `__nom__` is refused, and every proxy of the
  clause signature must be a nominal of the source.  Under the certified
  route a source with nominals has its class and role assertions rewritten
  to `{a} ⊑ C` and `{a} ⊑ ∃r.{b}` before the record is written (trusted,
  same models).  Untrusted (checked): the names `τ n`, the proxies' roots.
* Ninth session, frontend decoding: `{"HasSelf": R}` (and `∃R⁻.Self`) as
  the atom of the loop concept `σ R` of the run (`__self__<k>__<R>`), the
  source axioms `reflexive R` as `⊤ ⊑ σ R` and `irreflexive R` as
  `σ R ⊑ ⊥`, all read with the loop semantics `FrontSelfN.selfDI` (the atom
  `σ R` denotes the loops of `R`); the RBox rows `fenced reflexivity R` and
  `fenced irreflexivity R` are accepted when the source axioms hold that
  axiom.  Every snapshot name starting with `__self__` must be a loop
  concept of `loop_concepts`, so no source class is read as a loop.
  That published rows never mention a loop concept rests on the
  orchestrator dropping `__` names (trusted, as for definers and proxies).
  An answer with `"inconsistent": true` is read as "the source has no
  model" (published as `consistent: false`); the checker accepts it only
  from an unsatisfiable nominal proxy (`FrontNom.front_inconsistentNom`).
  **Not trusted**: the loop source `loop_source` of the snapshot (any clause
  list will do: the frontend half proves it equivalent to the source and the
  cover check proves the run's clauses equivalent to its `elimN`), the loop
  concept table `σ` (checked injective and fresh), the merge role `ε`, the
  renamings of the cover check and the loop proxies' readings.
  Eleventh session: with transitive (closed) roles the loop semantics is
  read for the roles `Ru` that have a loop atom in the loop source
  (`FrontSelfNT`, `selfDI σ Ru`); the checker refuses a source that
  mentions the loop concept of any other role and a run in which a role of
  `Ru` is closed.
* For the positive half of a run with equations in its contexts
  (`CertHistE`): the decoding of the history's `paramodulate` evidence
  (`left`, `right` as `s ≈ t`; the literal's kind picks Eq into a
  predicate atom, an equation or an inequation) and of `factor` evidence;
  each premise and conclusion is re-checked.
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
* The comparison of units with the published rows (string match on names).
  Tenth session: the orchestrator's mapping of the worker's rows to the
  `km classify` output is no longer trusted as a whole: the publication
  audit (`orchestrate/cbalg_audit.rs`) maps the exact answer bytes each
  accepted worker gave the checker and refuses unless the answer about to
  be printed is that set (pairs, unsatisfiable classes, consistency).
  Trusted there: the audit's own mapping (the name tables `iri_map` and
  `named` the orchestrator recorded, the internal-name filter: `Q_`, `__`,
  `aux_`, `def_`, prefixed names, self pairs dropped, a row with
  `owl:Nothing` read as an unsatisfiable class whose other pairs stay), and for an inconsistent
  answer that every class is unsatisfiable.  The later `--iris full`
  renaming and the JSON/lines serialisation stay trusted.
* Tenth session, frontend decoding: `r⁻` inside a class expression is
  exported in the DL source record as the role `__inv__r` together with
  `inverse(r, __inv__r)` (`cbalg_source::export`; the parser's own encoding
  of an inverse operand of a property axiom, and the clausifier's name for
  the converse).  The same models up to the fresh role, which is the
  converse of `r` in each; `__inv__r` cannot be a source role (the parser's
  registry keeps it fresh).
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
With equality both regimes are supported since the third session
(`EqRustT.engLtT` takes the concept tie; `rlrT B` ranks the concepts other
than `B` by the number of concepts below them, which every strict partial
order raises, so `rlrT_ext` holds for every `B` below no concept).  The
equality checker asks r-Succ closure (`EqGlobal.ClosedE.rsucc`) or, for
ontologies without backward role atoms whose contexts never hold `R(x,y)`
in a head, nothing (`EqNoOffer.completenessE0`, fifth session; 2678).

## 5. Results on corpus ontologies

### 5.0l Twelfth session (2026-12-01): rows of unsatisfiable classes dropped on every route

Decision (A) of 5.0k, taken: plain `km classify` prints no `SUB` row whose
subclass is unsatisfiable, on every route; the class is listed under
`unsatisfiable` only.  One filter, `drop_unsatisfiable_rows`
(`orchestrate/mod.rs`), runs on the outermost answer of
`classify_with_evidence_mode` whatever route produced it (flat pairs,
grouped JSON rows, and the reachability graph, where clearing the edges of
an unsatisfiable subject removes exactly its pairs, since a class with a
path to an unsatisfiable class is unsatisfiable).  The extended outputs
already dropped these rows (docs/V1.7.0-SPEED.md 4(c3)), and so did the
checked publication (`classification_check`).  `km --help` says so.

Certified route: `cbalg_audit::expected_from_answers` drops the pairs of
every class that some checked answer reads as unsatisfiable, so the
publication audit expects what plain prints; the refusal "whose printing
depends on the route" is now a mapping-error check (a published row of an
unsatisfiable class).  No Lean change: the checker reads rows, not the
printing convention.

Tests: `tests/unsat_rows_route_independent.rs` runs three small inputs
(`unsat_row_el.ofn` = `u1`, `unsat_row_neg.ofn` = `u3`, `unsat_row_q9.ofn`)
through `elc` (EL input only), `cb_plain1`, `ht_general`, `auto` and the
default route, JSON and lines, and requires byte-identical output equal to a
fixed answer; `tests/top_cli.rs` now expects no `SUB :A :E` for `top-unsat`
and the `--top` taxonomy equal to plain; `cbalg_publication_audit` publishes
q9 (certified = plain, byte-identical).  Full suite (`cargo test --release
--no-fail-fast`): 3,906 passed, 21 failed, all 21 the known library tests
that need the Lean checker variables of `lean/checker-env.sh` (18
`tableau::hypertableau`, 2 `tableau`, 1 `cli::cb_derivation_candidate_tests`);
every integration test passes.

**Measurement** (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s15/m/`,
same 718 inputs, certified only, engine `km-unsatrows1`, checker 42; plain
recomputed for the 59 inputs whose plain answer lists an unsatisfiable
class, the others reused from `s10`): **published 260, none different from
plain** (before 259): corpus 114 of 300 (`ore_ont_12792` published in the
batch this time), probes 146 of 418 (new: `s31_probes/q9`).  Of the 59
recomputed plain answers 56 are unchanged and 3 (`ore_ont_12992`, `14861`,
`7868`) lost exactly their rows of unsatisfiable classes (55, 1,440, 1,110);
none of the three publishes, for reasons unrelated to these rows and as
before (12992: frontend clauses not justified; 7868: no CB worker checked;
14861: the checker refuses with an empty reason after 207 s).

### 5.0k Eleventh session (2026-12-01): loops with transitive roles; rows of unsatisfiable classes; test environment

Checker `cbalg-cert-check-42`, engine `km-audit4` (= `7bdffeaa`; this
session changed no engine code, only tests).

**Core set.**  The 23 CB-routed corpus ontologies with `km-audit4` and
checker 41 (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s14/core23/log`,
plain outputs recomputed with the same binary and equal to the `s12` ones):
22 published, each byte-identical to plain; 2678 refused (frontend half:
data-property assertions), as before.  Every published one passed the
publication audit.  Re-run with checker 42 (`log42`): the same 22
published, byte-identical, 2678 refused.

**Loops with transitive roles (`FrontSelfNT`).**  `FrontSelfNG.gen_entails`
needs the frontend check's completeness map to be the identity; with
transitive roles it is `closeI Tc` (every role of the closure set replaced by
its transitive closure), which changes the loops of a closed role.
`genK_entails` (`unsat`, `consistent`) takes any completeness map `k` that
keeps the concepts and the roles that have loop atoms (`selfDI_k`), so the
loop semantics survives the closure when no role with a loop atom is closed.
The roles of `elimN` (every role: an instance of a clause can send a
neighbour to `x`, which makes a loop of any role) and the roles with loop
atoms `Ru` are now separate: the loop semantics is read for `Ru`
(`selfDI σ Ru`), the hypotheses about loop atoms only for `Ru`
(`holds_deA'`).  Instances: `front_entailsTT` (`frontOKT`, no pruned
bridge, `Ru ∩ Tc = ∅`), end to end `selfT_entails` (runs with equality,
through `elimNQ`) and `selfTN_entails` (equality-free runs, through `elimN`;
`liftSE`, `deloopE_liftSE`), and with a positive ABox `front_entailsATN`,
`front_entailsATQ` (`sumClosed_TT`, `full_TT`: the one-point model is
transitive).  Non-vacuity: `NVFrontSelfNT` (`T` transitive and closed, `r`
with a loop, `C(z₀) ∧ T(x,z₀) → P(x)`, the marker propagation
`P(z₀) ∧ T(x,z₀) → P(x)`, `A(x) → r(x,x)`; `frontOKT`, the cover both ways and
every other hypothesis decided; the source does not entail `A ⊑ C`, so
neither does the run).  Axioms (`tools/cb_refine/ax11.lean`, 22 theorems):
each on a subset of `[propext, Classical.choice, Quot.sound]`.  Checker 42:
the throw "loops with transitive roles or chains" now covers chains only;
with loops and a non-empty closure set it refuses numbers, a non-positive
ABox, a closed role with a loop atom and a source that mentions the loop
concept of a role without loop atoms.  Of the 13 inputs refused for this
reason, 3 publish (`sriqx/x1`, `x4`, `x5`, byte-identical); the others
stop at chains (5), a closed loop role (`ore_ont_8298`: a role that is
transitive and has loops; the loops of the closure would have to be read as
`TransGen` loops), pruned bridges (`ore_ont_1475`), a non-positive ABox (2)
and clauses the frontend does not justify (`sriqx/x3`).

**Nominals with equality: not done.**  The 35 refusals (10 corpus, 25
probes) are runs with functional, inverse-functional or at-most clauses and
nominals (e.g. `nominal_probes/n3`: `A ⊑ ∃r.{a}`, `B ⊑ ∃r.{a}`,
`Functional(r⁻)`).  `FrontNom.merge_model` merges the elements of a proxy
into one; with a functional role that merge breaks functionality unless the
successors of the merged elements are merged too, and with an
inverse-functional role their predecessors.  The merge must therefore be
the least congruence that contains the proxy's elements and is closed under
the equality clauses, and every class of that congruence must carry one
label set, which `τ` does not give: the check would have to decide, per
run, that the identified successors have the same types (a model
construction, not a closure check).  Plan in section 6.

**Rows of unsatisfiable classes: which routes print them.**  Plain
`km classify` prints `SUB C D` rows for an unsatisfiable class `C` on some
routes and not on others.  Five inputs
(`s14/unsatrows/`: `u1` `A ⊑ B ⊑ C`, `A ⊑ ⊥`; `u2` the same with
`A ⊑ ∃r.D`, `D ⊑ ⊥`; `u3` `A ⊑ B ⊑ C`, `A ⊑ ¬C`; `q9`; `top-unsat`) on every
route of `km routes` (`table.tsv`, rows printed for unsatisfiable classes /
rows entailed):

| route family | u1 | u2 | u3 | q9 | top-unsat |
|---|---|---|---|---|---|
| EL (`elc`, `elc_cert`, `certified_el_production`) and the portfolio routes when an EL arm answers (`auto`, `default*`, `production_all*`, `manual`, `cb_portfolio16`, `certified_card_proxy_abox`) | all 2 | all 2 | all 2 (`elc` refuses: not EL) | `auto`, `production_all*`, `certified_el_production`: none; the others: 1 (`elc`, `elc_cert` refuse) | 1 |
| CB (`cb_plain*`, `cb_absorb*`, `cb_trigger*`, `cb_absorb_portfolio16`, `lean`, `seq_on/off`, `nominals`, `nominal_ni_abox`, `ht_rules`) | none | none | 1 of 2 | 1 | none |
| HT and tableau (`ht_general`, `ht_full`, `ht_features`, `ht_bridge`, `ht_card`, `card_fn`, `certified_nominals`, `certified_card_nominals`) | none | none | none | none | none |

So EL routes list every derived superclass of an unsatisfiable class, CB
routes list the units its root context derived before the empty clause (a
subset that depends on the order of saturation), HT routes none; `auto`
answers through whichever arm wins.  Every printed row is entailed (an
unsatisfiable class is below every class); none of the three is the
complete set (every class).  The documented format says only "SUB C D: C is
subsumed by D"; docs/V1.6.0-STATUS.md (2026-11-10) calls these rows "no
information once UNSAT is printed" and has the P3 stage drop them,
docs/V1.7.0-SPEED.md 4(c3) drops them from every extended output
(`--realize`, `--values`, `--properties`) but keeps them in plain
`classify`, and `tests/top_cli.rs` asserts the `top-unsat` row.  In the
718-input sample 59 consistent plain answers have an unsatisfiable class;
3 of them (all corpus: `ore_ont_12992` 55 rows, `14861` 1,440, `7868`
1,110) print such rows.  Decision for the user (not changed here):
(A) plain `classify` drops every `SUB` row whose subclass is unsatisfiable,
as the extended outputs do (route-independent; changes those 3 answers and
the `top-unsat` test; the certified route then publishes `q9`); (B) keep the
documented route dependence (the certified route keeps refusing such
answers); (C) print every class as a superclass of an unsatisfiable class
(complete, large).  Recommended: (A).

**Test environment.**  Library tests share one process environment;
`test_env` gives every test a read or write lock.  Fixed: tests that set a
variable without restoring it (`KM_HT_NUMBER` in ten hypertableau tests,
`KM_CACHE_CONFORMANCE` in two source-statistics tests, `KM_TAB_CAREFUL_NOBJ`
in two tableau tests, `KM_CBALG_FRONT` in `cbalg_source`, which set it
without any lock): each now holds the write lock and a scoped `EnvVar`; 61
library tests that took no lock at all now take the read lock (found by a
scan of every `#[test]` body).  Integration tests: `incremental_reasoning`
(two tests set `KM_THREADS` while the others ran; now a read/write lock and
a restoring guard) and `mirror_route` (a test spawned `km` while another
test had its worker variables set, so the child inherited them; now it
takes the file's lock).   Library tests (`cargo test --release --lib`, three runs): 3288 passed,
21 failed, the same 21 as before the change and in each run (they need the
Lean checker variables of `lean/checker-env.sh`, which these runs did not
set); `incremental_reasoning`, `mirror_route`, `cbalg_publication_audit`,
`unsat_rows_route_independent` pass.

**Measurement** (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s14/m1/`,
`one.sh`, `driver.sh`, `results.tsv`; the same 300 + 418 inputs, certified
only, plain outputs of `s10`, 10 in parallel, 16 GB, 900 s; `km-audit4`,
checker 42): **published 259, none different from plain** (before 256):
corpus 114 of 300 (as before; `ore_ont_12792` refused once in the batch
with an empty checker line, a crash under load, and was published when re-run
alone, `redo12792.tsv`), probes 145 of 418 (before 142: `sriqx/x1`, `x4`,
`x5`).  Largest refusals (`python3 ../../s10/rank.py results.tsv`): nominals
not closed even per query (87), no CB worker ran (49 + 35), frontend clauses
not justified (48), time-outs (43), nominals with equality (35), ABox without
consistency witness (31), checker out of memory (20).

### 5.0j Tenth session (2026-12-01): publication audit; query-relative nominal check; inverse roles

Checker `cbalg-cert-check-41`, engine `km-audit2` (= this branch).

**Audit of the certified publish path.**  Traced from the gated worker
(`cli.rs`) through the orchestrator (`classify_with_evidence_mode`, the
source rewrites that recurse into it, `map_engine_out_to_evidence`, the
inconsistent-answer path) to `km classify`'s printing (`bin/km.rs`).
Findings: (1) `--realize`, `--properties`, `--top`, data properties,
values and different individuals were accepted with `--cbalg-checker` and
printed role hierarchies, instances and value tables the checker never
reads; they are now refused (exit 2).  (2) The gate counted `ACCEPT` lines
only, so any row added after the worker (as the alias rows were, 5.0i) or
by a path that runs no gated worker beside one that does would have been
printed.  Now each gated worker leaves the exact bytes the checker read
(`$KM_CB_CBALG_LOG.rows/`), `km classify` reads them at the gate, and before
anything reaches stdout `orchestrate::cbalg_audit` maps them with the name
tables the orchestrator used and refuses unless the answer to be printed
is exactly that set (every pair, every unsatisfiable class, consistency),
both directions.  (3) Not stdout but noted: `--export-model` writes a model
file that is not checked; `KM_ALLOW_APPROXIMATE=1` can still mark a forced
route's answer approximate (the answer says so); without
`KM_CB_CBALG_FRONT_REQUIRED` the clausification is trusted (as before).
Tests: `tests/cbalg_publication_audit.rs` (a stand-in checker keeps what it
read; the test maps those rows itself and compares them with the printed
answer, including the rows of two equivalent classes and an unsatisfiable
class; a stand-in that leaves an extra checked row makes `km` refuse with
nothing on stdout; the extended flags are refused), unit tests in
`cbalg_audit.rs`.

**Query-relative nominal check (`FrontNomQ`).**  `NomOK` needs only that
every model of `Op` is uniform on each proxy.  With *forcing* clauses
`n(x) → P(x)` for `P ∈ τ n` and uniformity clauses for the other names,
that holds for any `τ` (`unif_of_forcing`, `NomOK.of_forcing`), without
`τ` being entailed.  The checker (`nomCheckQ`, tried when the run is not
closed for `nomCheck`'s uniformity clauses) checks each root `q` on its
own: the contexts reachable from `q`, plus those reachable from the root of
each proxy no reached context holds; `τ n` = the units of the reached
contexts that hold `n(x)`; `Op` = clauses + forcing + uniformity
clauses, all merge-safe; that sub-snapshot (edges renumbered) plus, for
each proxy without a root holding it, a root copy of a reached context
with `n(x)` (its y-free clauses and core atoms, `n(x)` added to the core)
must be closed for `Op` (`check`).  Then `check_entails`/`check_unsat` on
that snapshot read `q`'s units (the same clauses as in the run), and the
`FrontNom` readouts apply with this `Op`.  Work is bounded (refuses above
2·10⁶ context checks).  Non-vacuity: `NVFrontNomQ` (`τ N` = all names,
`Op` with three forcing clauses, `nvQ_nomOK`, `nvQ_forced`: `Op ⊨ N ⊑ A`
which `O` does not entail, readouts).

Of the 106 inputs refused "not closed for the uniformity clauses", the
clause answer of 47 probes (and the 3 that plain finds inconsistent) is
*missing* entailments that plain publishes (e.g. `pn1`: merging needed);
no check can publish those without an engine that merges.  Of the
others, checker 41 publishes 9 (`g6`, `g12`, `pn6`, `pn7`, `rt1`, `sn4`,
`sn8`, `sy7`, `sy8`); 4 more pass it and then stopped at inverse roles
(next paragraph).  The rest fail because a proxy's contexts carry an
undecided disjunction (`rt11`: `q ⊑ C ⊔ D` holds at every context of `q`
reached from the root of `C`; no choice of `τ q` is closed without
re-saturating).  None of the 47 incomplete runs passes.

**KM regression fixed (from the ninth session).**  The ninth session made
the CB route drop the row of an unsatisfiable class (`373704fc`, test
`unsat_rows_route_independent`).  That also changed plain `classify`:
`tests/top_cli.rs::top_output_prints_no_sub_row_of_an_unsatisfiable_class`
failed (`top-unsat`: plain `classify --lines` must print `SUB :A :E` next
to `UNSAT :A`; docs/V1.7.0-SPEED.md 4(c3): only the extended outputs drop
such rows, and the route dependence of these rows is a known, documented
difference).  The orchestrator change is reverted; the q9 test now states
the documented convention (CB route: `:A` unsatisfiable with its row
`:A ⊑ :C`).  Since plain prints such a row on some routes only (q9: the
automatic route has none, `top-unsat`: it has one) and the certified route
cannot know which, the publication audit refuses an answer in which an
unsatisfiable class has a row (`q9` is no longer published; re-run of the
38 published inputs with an unsatisfiable class: the other 37 unchanged,
`s13/m2/`).  Test `a_row_of_an_unsatisfiable_class_is_not_published`.

**Inverse roles in class expressions.**  KM clausifies `∀r⁻.D` over its
converse proxy `__inv__r` with bridge clauses; the source record kept
`r⁻`, so the frontend half could not justify the bridge clauses.  The
record now writes `r⁻` in class expressions as `__inv__r` with
`inverse(r, __inv__r)` (section 3).  No Lean change: the existing inverse
decoding justifies the bridge clauses (`pp1`, `ls1`: front checked true).

**Measurement** (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s13/m1/`,
`one.sh`, `driver.sh`, `results.tsv`; the same 300 + 418 inputs, certified
only, plain outputs of `s10`, 10 in parallel, 16 GB, 900 s; `km-audit2`,
checker 41): **published 257, none different from plain, no publication
audit refusal** (256 after the unsatisfiable-row refusal below, which
drops `s31_probes/q9`): corpus 114 of 300 (as before; `ore_ont_13124` refused once
in the run with an empty checker line, a crash under load, and was
published when re-run alone, `redo13124.tsv`), probes 143 of 418 (before
92): 38 more from the inverse-role decoding, 13 from the query-relative
nominal check (9 alone, 4 together with the inverse decoding).  Largest
refusals now: nominals not closed even per query (87), frontend clauses not
justified (47), time-outs (41), no CB worker ran (35 + 32 + 19), nominals
with equality (35), non-positive ABox without witness (31), checker out of
memory (20), loops with transitive roles or chains (13).  Axioms
(`tools/cb_refine/ax10.lean`, 10 theorems): each on a subset of
`[propext, Classical.choice, Quot.sound]`.  No KM bug found beyond the
unchecked-output paths above.

### 5.0i Ninth session (2026-11-30/12-01): loops (Self, reflexive, irreflexive); inconsistent nominal sources

Checker `cbalg-cert-check-40`, engine `km-self4` (= this branch).

**Loops.**  KM writes `∃R.Self`, `Reflexive(R)`, `Irreflexive(R)` with the
loop atom `R(x,x)`, which neither half reads.  Under `KM_CB_CBALG_CHECKER`
the engine now runs on the loop-free clause set (`selfq::certified_elim_s`,
untrusted): without equations Lean's `FrontSelf.elimS` (every instance of a
clause with a set of its neighbour variables sent to `x`; the loop of `R` is
the concept `__self__<k>__<R>`), with equations `FrontSelfQ.elimQ` (merge
role `__merge__` and its congruence clauses, as KM's plain pass).  The
snapshot carries the input clauses with their loops (`loop_source`) and the
loop concepts (`loop_concepts`); a role that occurs only in loops is added to
the role table.  The checker decodes the loop source, recomputes
`elimN σ O` (`elimNQ σ ε O`), checks that every clause of the run is a
variable renaming of one of them and conversely (`coverAll`, renamings found
by a search, checked by `subsB`), and runs the frontend half on `O` with
every loop written as its loop concept (`deloop`).  Lean:

* `FrontSelfN`: `elimN_entails_iff`/`unsat`/`consistent` (no hypothesis
  beyond `LoopOK`: `σ` injective on the roles, loop concepts fresh;
  `loopOKb`), `cover_model`, `front_entailsS`/`unsatS`/`consistentS` (the
  loop semantics `selfDI`), joined in `self_entails`/`unsat`/`consistent`.
* `FrontSelfNQ`: the same with equality (`elimNQ_entailsE_iff` from
  `FrontSelfQ.elimQ_entailsE_iff` on `goal/cb-algorithm`; guardedness and
  Skolem inequations decided by `guardedSEB`, `hneFB`; symbols read back by
  `goodAll`), `coverE_model` (equations in either orientation),
  `front_entailsTS` (functional roles, no closed role, no pruned bridge),
  `selfQ_entails`.
* `FrontSelfNA`: the loop semantics is closed under disjoint unions and
  holds in the one-point model, so `FrontCheckA.lift_entails` adds the
  ABox: `front_entailsAS`, `front_entailsATS` (and primed forms for any
  consistency witness).
* `FrontSelfNG`: one argument for every frontend variant whose maps keep the
  roles (`gen_entails`), instances `front_entailsQS` (at most one) and
  `front_entailsNS` (numbers above one).
* Non-vacuity: `NVFrontSelfN` (`A ⊑ ∃r.Self`; the run does not entail
  `A ⊑ B`), `NVFrontSelfNQ` (with `Functional(r)`), `NVFrontSelfNG` (ABox,
  `frontOKQ`, `frontOKN` on the same input).

Still refused with loops: transitive roles and chains (the closure changes
loops), nominals, an ABox with numbers, inverse roles in class expressions
(KM's `__inv__r` with its bridge clauses: a frontend gap that also refuses
loop-free inputs, e.g. `s32/m7` without its Self axioms), non-positive
sources with a non-atomic ABox.

**Inconsistent nominal sources (`FrontNomI`).**  The soundness half of the
frontend check alone shows that a proxy `__nom__o` unsatisfiable in the
clauses leaves the source without a model (`{o}` has one element):
`front_inconsistentNom` (base path), `front_inconsistentTNom`, NV witness
`{o} ⊑ ⊥`.  The certified worker answers "inconsistent" when a proxy row
holds `owl:Nothing`; the checker accepts such an answer only from a proxy
root with the empty clause and the frontend check.  Two of the 13 earlier
refusals were not inconsistent: their proxy had no root because certified
runs still merged equivalent query names (next paragraph).

**Gap closed: alias rows.**  Certified runs collapsed mutually subsumed
query names into one root (`collapse_mutual_unit_queries`) and restored the
others' rows afterwards; those rows had no root context and the checker
never read them, so they were published unchecked (of 40 published corpus
inputs re-run with the new check and the old engine, `ore_ont_11274` had 6
such rows).  Under `KM_CB_CBALG_CHECKER` the engine now keeps a root per
query, and the checker refuses a published non-internal row without a root.

**KM bug fixed (reverted in the tenth session, 5.0j: it changed plain
`classify` against its documented convention).**  An unsatisfiable class was published with a row on the CB
route when its root held a unit next to the empty clause (`s31/q9`:
`A ⊑ C` with `A` unsatisfiable), while the automatic route lists it only as
unsatisfiable.  The output mapping now drops the row of every unsatisfiable
class (`orchestrate/mod.rs`, test `tests/unsat_rows_route_independent.rs`).
The answer was not wrong (an unsatisfiable class is below every class), but
published answers depended on the route.

**Measurement** (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s12/`):
the same 300 + 418 inputs as 5.0g, certified only (plain outputs of `s10`),
10 in parallel, 16 GB, 900 s; `km-self3` with checker 39 on all 718
(`one.sh`, `driver.sh`, `results.tsv`), then the 13 inputs refused for an
unsatisfiable proxy re-run with `km-self4` and checker 40 (`t5/sub.tsv`;
spliced: `results_final.tsv`).  **Published 206, none different from
plain**: corpus 114 of 300 (as before: none of the four corpus inputs with
loops publishes: two have transitive roles, 13762 nominals that need
merging, 9422 an asymmetric role), probes 92 of 418 (before 44: 41 with loops, 7
inconsistent nominal sources).  Time-outs 39 (38 corpus; machine load).
Loop refusals left: transitive roles or chains 13, inverse roles in class
expressions about 20, non-positive sources with an ABox, at-most with an
ABox, loops with nominals, 5 outside the language of the pass.  The 23
core ontologies with `km-self4` and checker 40 (`s12/core23/log`, every
query with its own root): 22 published, byte-identical, 2678 refused, as
before.  Axioms (`ax9.lean`, 50 theorems): each
on a subset of `[propext, Classical.choice, Quot.sound]`.

### 5.0h Eighth session (2026-11-30): nominals

Checker `cbalg-cert-check-33`, engine `km-nom3` (= this branch, commit
after `0a7f2ea2`).

**Why the clause set alone is not enough.**  KM writes `{o}` as the proxy
name `__nom__o` and saturates the clauses without the nominal axioms.  The
clause answers are sound for the source (a source model is a clause model
with the proxy read as `{o}`) but can miss entailments that need two
elements of `{o}` merged: `posnom_probes/pn1` (`A ⊑ ∃r.({o} ⊓ B)`,
`A ⊑ ∃r.({o} ⊓ C)`, `B ⊓ C ⊑ E`, `∃r.E ⊑ G`): plain publishes `A ⊑ G`, the
CB worker's clause answer lacks it, and the frontend half refused it
(checker 30 refused every source with a nominal).

**The per-run condition (`FrontNom.lean`).**  For each proxy `n` let `τ n`
be `n` and the units of every context whose core is `{n(x)}` or empty (the
history proves each entailed by `n`), and let `Op` be the clause set plus
`n(x) ∧ P(x) → ⊥` for every name `P` outside `τ n`.  If the run is closed
for `Op` as well (the same `check`, same contexts, ontology `Op`), every
clause of `Op` is merge-safe (`msB`: no Skolem term in a body, at most one
body role atom, no Skolem head term in a clause with a body role atom,
neighbour variables guarded), and the root of every proxy lacks the empty
clause, then:

* every model of `Op` is uniform on each proxy (`unif_of_model`: its
  elements have exactly the names `τ n`);
* disjoint unions of models of merge-safe clauses are models (`comp_model`,
  `sum_model`), so a countermodel can be joined with a witness for every
  proxy (`add_wit`);
* merging the elements of a uniform proxy into one keeps every merge-safe
  clause true (`merge_model`, `merge_step`, `merge_all`), so
  `nom_witness`: a model of `Op` with an element `d` gives a model of `Op`
  where every proxy has exactly one element and an element has the names
  of `d`.

Readouts (`front_entailsNom`, `front_unsatNom`, `front_consistentNom`; over
`FrontCheckT` `front_*TNom`; over `FrontCheckR` in `FrontNomR.lean`
`front_*RNom`): with the source semantics `NomS` (each proxy denotes
exactly one element), whatever the clause set `O` entails the source
entails, and whatever the source entails `Op` entails.  The checker's
history (for `O`) and closure (for `Op`) then make the published rows
exact: a unit is entailed by `O`, an entailment of the source is a unit or
the empty clause of the root for `Op`.  Non-vacuity (`NVCertNom.lean`):
`nvN` (`A ⊑ ∃r.{o}` with KM's clauses, `nv_nomOK`, `nv_front_entailsNom`,
`nv_front_consistentNom`), and the readouts over `nvT` and `nvR` of the
transitive and `__ria__` paths.  pn1 is refused (`the run is not closed for
the 16 uniformity clauses`): its proxy carries `B` in one context and `C`
in another.

**Engine and orchestrator (untrusted / trusted).**  Under
`KM_CB_CBALG_CHECKER` every proxy gets a root (`reasoner.rs`; untrusted:
the checker reads it, its row is internal and `compare` skips it).  Under
`KM_CBALG_FRONT` a source with a nominal and an ABox of class and role
assertions only keeps the ABox as nominal axioms (`C(a)` as `{a} ⊑ C`,
`r(a,b)` as `{a} ⊑ ∃r.{b}`; `cbalg_source::abox_as_nominals`, unit test
`abox_becomes_nominal_axioms_with_nominals`), so the worker saturates the
assertions as clauses over proxies and the frontend half proves them;
certified classify with the front half required no longer counts nominals
as dropped axioms (`orchestrate/mod.rs`, as for assertions in 5.0g).

**Measurement** (same 300 + 418 inputs as 5.0g, certified only, plain
outputs of `s10` reused since the changes are gated on certified mode; 10
in parallel, 16 GB, 900 s; `/mnt/data1/leechuck/km-work/cb-refine-s5/work/s11/`,
`one.sh`, `driver.sh`, `results.tsv`): **published 156, none different
from plain**: corpus 114 of 300 (before 113 with checker 30; the one more,
10742, has no nominal and was a resource refusal before), probes 42 of 418
(before 21: 21 nominal probes, e.g. `nominal_probes/n4`, `posnom/pn4`,
`pn8`, `readout/rb1`, `sync/sy6`); time-outs 36 (34 before; machine load).
Nominal refusals now: a run with equality (34; functional roles or numbers
with nominals, e.g. `nominal_probes/n3` with an inverse-functional role;
merging is not safe there), not closed for the uniformity clauses (8;
merging needed, e.g. pn1), other ABox kinds left as ABox (32, with
`SameIndividual`/`DifferentIndividuals`/negative assertions), a proxy
unsatisfiable (inconsistent sources, refused).  No corpus input with a
nominal is published: each of the 20 has an ABox plus equality, numbers or
other ABox kinds, or (8627) a frontend `__trans__` clause not justified.
Axioms (`tools/cb_refine/ax8.lean`, 24 theorems): each depends on a subset
of `[propext, Classical.choice, Quot.sound]`.  No KM bug found.

**Second part.**  `abox_as_nominals` also rewrites `SameIndividual` as
`{a} ⊑ {b}`, `DifferentIndividuals` as `{a} ⊓ {b} ⊑ ⊥` and negative role
assertions as `{a} ⊑ ∀r.¬{b}` (same models), and certified classify no
longer counts those as dropped (the checker refuses them in a source
without nominals).  Engine `km-nom4`.  Re-run on the 177 inputs of the
sample whose refusal involved a nominal or an ABox kind (the change is gated
on sources with nominals; `s11/t4/sub.tsv`): 2 more published
(`nomneg_probes/nn16`, `nn17`), byte-identical; the others now refuse for a
reason of the nominal check (not closed 104, equality 34, proxy
unsatisfiable 13) or keep an ABox without nominals (20).  Totals on the
718: corpus 114, probes 44.  The 23 core ontologies with `km-nom3` and
checker 33 (`s11/core23/log`): 22 published, byte-identical, 2678 refused,
as before.

**Not done.**  The refusal the previous write-up called "individuals in the
clause set" (103 inputs) is `R(x,x)` atoms (reflexive roles, `Self`), not
individuals; the CB half still does not decode them.  Nominals with
equality (functional roles, `≤n`) need a merge that also merges
successors.

### 5.0g Seventh session, second part (2026-11-30): a wider measurement; atomic ABoxes

Checker `cbalg-cert-check-30`, engine `km-front5` (= this branch).

**Measurement.**  Certified `km classify` (front half required) and plain
`km classify` on 718 inputs: a seeded random sample of 300 of the 1,920
`v150-corpus` files outside the 23, and the 418 `.ofn` probes of
`tools/cb_differential/*_probes`; 10 in parallel, 16 GB virtual memory per
process, 300 s for plain and 900 s for certified per input (driver and
rows: `/mnt/data1/leechuck/km-work/cb-refine-s5/work/s10/`, `one.sh`,
`results.tsv`, ranking `rank.py`).  **No published answer differed from
plain.**  Published (checker 29): corpus 105 of 300, probes 20 of 418;
time-outs 34 (all corpus); with checker 30 and `km-front5` (below) corpus
113 of 300, probes 21.  Refusal reasons, most common first (corpus /
probes): a nominal in the source (20 / 164); individuals in the clause set,
which the CB half does not decode (5 / 99); the worker or the checker out of
resources (time-out 34 / 0; no CB worker answered while plain did 29 / 0,
mostly the 16 GB limit; the checker cannot read a snapshot above 2 GB, 18 /
0: `INTERNAL PANIC: out of memory` at 23 GB on 12651's 2.5 GB snapshot);
clauses not justified or axioms not entailed by the frontend check (10 /
44); an ABox over a non-positive source (13 / 13); other ABox kinds
(`SameIndividual`, `DifferentIndividuals`, negative assertions; 6 / 19);
the frontend answered without a CB worker (inconsistent ABox 8 / 12, invalid
input 27 / 7); data-property assertions (6 / 0); numbers outside
`FrontCheckN` (7 / 23); no source record from the frontend (6 / 0).

**Atomic ABoxes (`FrontCheckA.atomic_consistent`).**  The most common
reason that a proof of a few lines removes: an ABox of class assertions over
a source with disjointness or `⊥`.  With class assertions of names only and
no role assertion, the knowledge base is consistent when every individual
has a picked name that the TBox does not make unsatisfiable and that is
below every source name asserted of it (`pick_models`: one model per
individual, joined by disjoint unions; extra names are true everywhere).
The checker (`atomicOK`) takes the facts from the run itself: the picked
name is a root of the snapshot, a source name, its published row has no
`owl:Nothing` and holds the other names; the CB half proves those rows
exact for the clause set, and `front_entails*`/`front_unsat*` carry them to
the source TBox.  Readouts from any witness: `front_entailsA{R,Q,T,D}'`,
`front_unsatA*'`.  Non-vacuity `NVCertA.nv_atomic`,
`nv_front_entailsA_atomic`.  Tampering (13503: every asserted class marked
unsatisfiable in the answer): refused.

**Orchestrator change (trusted, `orchestrate/mod.rs`).**  A forced route
(`cb_plain1`) counted the ABox as dropped axioms and refused to publish
("the answer would be approximate"), so the checker's acceptance was never
used for these.  Under `--cbalg-checker` with `KM_CB_CBALG_FRONT_REQUIRED`,
class and role assertions are no longer counted: the checker reads them
from the source record and publishes only with a consistency witness, so
the answer is exact for the source with its ABox.  Other ABox kinds still
count (and the checker refuses them).

The 23 with `km-front5` and checker 30 (`s9/certcmp30/log`): 22 published,
all byte-identical, 2678 refused.  Results (`km-front5`, checker 30, the 26 inputs refused for an ABox over a
non-positive source, `redo.tsv`): **10 now published, all byte-identical to
plain**: 8 of the 13 corpus inputs (644, 2038, 11703, 12452, 12792, 13139,
13503, 14863; up to 219 s) and 1 probe (`abox_probes/s5`); still refused:
the 5 corpus inputs with role assertions and disjointness (2989, 9002,
10537, 10888, 16855) and 12 probes.  Axioms (`ax7.lean`, now 49 theorems):
each depends on a subset of `[propext, Classical.choice, Quot.sound]`.

### 5.0f Seventh session (2026-11-30): the ABox certificate; numbers above one

Checker `cbalg-cert-check-29`, engine `km-front4` (= this branch).

**ABox (`FrontCheckA`).**  The knowledge base is the source TBox over
`(Con, Rol)` and an ABox `ABoxS` of class assertions (any source concept,
over `Con ⊕ Ec`, `Rol ⊕ Er`: names outside the clause signature are extra
names) and role assertions; `KEntails M Ab A B`, `KUnsat`, `KConsistent` for
any TBox semantics `M` (`DModel`, `DModelT`, `DModelQ`, `DModelR`).
Theorems: `gext_dsum` (every source concept keeps its extension in a
disjoint union `dsum`), `sumClosed_D/T/Q/R` (concept and role inclusions,
functional roles, at-most-one constraints, transitivity and chains survive
disjoint unions), **`lift_entails`, `lift_unsat`** (if the knowledge base has
a model, `A ⊑ B` and `A ⊑ ⊥` hold with the ABox iff they hold in the TBox;
`⇐` by the disjoint union of a TBox countermodel and a model of the
knowledge base, individuals on the right), `pos_consistent` (the witness:
the one-point interpretation where every name and role is true is a model
of every TBox whose right sides are positive, `posC`: names, `⊤`, `⊓`, `⊔`,
`∃`, `∀`, and of every positive ABox), readouts `front_entailsA{R,Q,T,D}`,
`front_unsatA*`, `front_consistentA*` (the checker's acceptance and
`posAB` give the answer exact against TBox and ABox, and the knowledge base
consistent).  The checker runs `posAB` on the accepted input's source
axioms at every acceptance (`aboxGate`); a non-positive source with an ABox
is refused.  Non-vacuity (`NVCertA`): `nvR` with a class assertion over a
source name, one over extra names and a role assertion
(`nv_front_entailsAR`, `nv_consistentAR`), `nvQ` with an ABox
(`nv_front_entailsAQ`); `⊥(a)` is refused by `posAB` and makes every
subsumption hold (`bot_kentails`) while the TBox of `nvR` does not entail
`C ⊑ Q` (`nv_not_entails`), so the consistency hypothesis is needed.  The
ABox drop is no longer a trusted rewrite on this route: the certified worker
saturates the TBox clauses, and the theorem carries the answer to the
source with its ABox.

Results (final, checker 29): certified `km classify` against plain `km
classify` on all 23 (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s9/certcmp29/log`;
checker 27 gave the same, `certcmp/log`): **22 published, all
byte-identical to plain**; 2678 refused (`data-property assertions`).
1034's front half: 548 source axioms, 28 role assertions, 76 ms.
Regression (`front_all.sh`, outputs `/mnt/data1/leechuck/km-work/cb-refine-s13`,
log `/mnt/data1/leechuck/km-work/cb-refine-s5/work/s9/front29.log`): CB
half accepted on 23, frontend half on 22 (not 2678); 1272: CB half 252 s,
front half 863 s (two runs in parallel).  Rust unit tests of the exporter
pass (`cbalg_source`).

**Numbers above one (`FrontCheckN`).**  Source constraints `(G, R, C, n)`:
`AtMostN` (no `n+1` distinct `R`-successors in `C`), `AtLeastN` (`n`
distinct ones), `DModelN`.  KM's `≤n` schema `Q(x) ∧ ⋀_{i ∈ zs} (R(x,z_i) ∧
P(z_i)) → ⋁_{i≠j} z_i ≈ z_j` (`qnOK`: `n+1` distinct neighbours, every pair
as an equation in either orientation) is sound by pigeonhole
(`nodup_map_or`, `modelN_schema`); its `≥n` groups (`Q → R(x,f_k)`,
`Q → C(f_k)`, `Q → f_i ≉ f_j`, `gOK`) are sound when the Skolem functions of
a group read the `n` distinct witnesses of one choice per element
(`witL`, `jOfN`, `gOK_sound`); every other clause mentions no table
function and keeps its truth value (`modelE_congr`).  Completeness
(`dmodelN_of_modelE`): each `≤n` constraint has a schema with its role
(outside the closure set, not pruned), number and guards (`guardN`: a
path of clauses `G → Q₁ → … → Q` from the name `G`, possibly empty, with
the path an untrusted hint `gpath`, or a guard clause); each `≥n`
constraint a group of `n`
functions with all role, filler and inequation clauses (`gcompG`); fillers
of `≥n` are names or `⊤`.  Readouts `front_entailsN/unsatN/consistentN`,
non-vacuity `NVCertN.nv_frontOKN` (`A ⊑ ≤2 r.C`, `B ⊑ ≥2 r.C`).  The
at-most-one path (`FrontCheckQ`) is unchanged; `FrontCheckN` runs when some
number is above one.  An ABox together with `≥n` is refused (the one-point
model has one successor).

Synthetic probes (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s9/syn`,
certified against plain): `nr2` (`A ⊑ ≤2 r.C`, `B ⊑ ≥3 r.C`, `E ⊑ ≥2 r.C`,
`D ⊑ A ⊓ B`, `D` unsatisfiable), `nr3` (`A ⊑ ≤3 r.⊤`, `B ⊑ ≥3 r.C`,
`D ⊑ A ⊓ B ⊓ ≥2 r.E`, `E ⊑ ¬C`, `F ⊑ A ⊓ ≥4 r.C`: `D`, `F` unsatisfiable; the
guard of `≥2 r.E` is the path `D → Q₃ → Q₄`, and the facts for `D ⊑ A ⊓ B`
come from a new hint tier, one hop through clauses `D(x) → Q(x)`) and `nr4`
(`≤2`/`≥2` with `C ⊑ E`, `∃s.D`) published, byte-identical; refused (fail
closed): `nr5` (a complex `≥n` filler), `nr6` (`≥n` nested in `∃`), `nr7` (an ABox with
`≥2`).  Tampering `nr2` (front half only): an inequation clause removed,
`≥3` raised to `≥4`, `≤2` raised to `≤3`: all refused.

Axioms (`tools/cb_refine/ax7.lean`, 37 theorems): each depends on a subset
of `[propext, Classical.choice, Quot.sound]`.  No `sorry`, no new axiom, no
`native_decide`.  **No KM bug found** (no published answer changed).

### 5.0e Sixth session, second part (2026-11-30): real role chains; handover

Checker `cbalg-cert-check-26`.

**Role chains `r ∘ s ⊑ t` (`FrontCheckR`, `FrontRIAX`).**  The source
chains are a trusted list `Ch` (decoded from `chain` axioms and RBox rows of
length 2; longer chains are refused) and the source semantics is now
`DModelR` = `DModelT` plus `ChainR` (readouts `front_entailsR` etc. are
stated against `DEntailsR`; with no chain they are the old statements).  The
RBox of the closure is the told inclusions, `T ∘ T ⊑ T` for `Tx` and `Ch`.
Completeness: a domain or range clause of a role is admitted only when the
role is outside `Xc` (untrusted, checked: the targets of chains other than
`T ∘ T ⊑ T`, closed upwards), by `gen_lettersX`, `first_edgeX`,
`last_edgeX`; inverse bridges with chains are closed under them (`mirB`,
general chain case of `mirror`); KM's `__chain__` consumers are moves of the
automaton the clause list defines (`goodB` already handles any chain; its
untrusted role universe now includes chain operands).  Soundness:
`moveOK` has a chain case (`∃S.∃R.g` with `S ⊑* r`, `R ⊑* s` gives `∃t.g`)
and collapses `∃T.∃R.g` to `∃T.g` for a transitive `T ⊒ R` (`colB`).
Synthetic probes (`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s8/syn`,
certified `km classify` against plain): `ch1` (`r ∘ s ⊑ t`, `∃t.C ⊑ B`)
and `ch2` (the same with `Trans(t)`, `t ⊑ u`) are published and
byte-identical; `ch3` (domain and range of a chain target) and `ch4`
(`∀ti.B` over the inverse of a chain target: KM's `__riaf__` markers) are
refused (fail closed).  Missing for `ch3`: the clause
`__chain__s__(z₀) ∧ r(x,z₀) → E(x)` needs the source domain axiom
(`∃t.⊤ ⊑ E`) in `moveOK` (today only the definer reading of the head is
used); for `ch4`: the deterministic `__riaf__`/`__riab__` families
(`FrontRIAAll` notes why the move condition fails for them).

**Numbers above 1: not done.**  Probe `nr2.ofn` (`A ⊑ ≤2 r.C`,
`B ⊑ ≥3 r.C`) is refused (`AtMost n > 1`).  KM's clauses: the schema
`Q(x) ∧ ⋀_{i≤3} (r(x,z_i) ∧ C(z_i)) → ⋁ z_i ≈ z_j` and, for `≥n`, `n` Skolem
witnesses `Q(x) → r(x,f_i)`, `Q(x) → C(f_i)` with `Q(x) → f_i ≉ f_j`.  Plan:
(a) `≤n`: generalise `QFunc`/`qsOK` of `FrontCheckQ` to `n+1` neighbours
(soundness: pigeonhole over `n+1` successors in a source model; completeness
unchanged in shape); (b) `≥n`: the inequation heads are outside
`frontOK`; soundness needs `jOf` to interpret the `n` Skolem functions of an
owner as `n` distinct witnesses (today `skf` picks one witness per function
by `Classical.choose`), i.e. an owner table `f ↦ (Q, R, G, k, n)` and a
choice of an injective `Fin n → successors`.

**The certified route keeps the ABox (new finding).**  Certified `km
classify` against plain on the 22 accepted ontologies
(`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s8/certcmp/log`): 14 published and byte-identical to plain `km classify` (1034's and the others' refusals below; published: 1272, 1618, 1793, 2195, 2228, 3231, 338, 3931, 4897, 5404, 6246, 7639, 13277, 13759), 8 refused with nothing published (1034, 2237, 2333, 2557, 3640, 10951, 15098, 15791).  Final regression with checker 26 (`front26.log`, outputs `cb-refine-s11`): CB half accepted on 23, frontend half on 22 (not 2678).
The refusals are all `unsupported source axiom abox`: on the default route
(`front_all.sh`) the frontend elides a separable positive ABox before
recording the source, on `cb_plain1` it does not.  So the frontend half of
section 5.0d for those ontologies is exact against the source **after ABox
elision** (a trusted pre-clausal rewrite, section 3), and certified
classify refuses them (fail closed, nothing wrong published).  This makes
the TBox+ABox consistency certificate (item 4 of the coordinator) the next
step for more than 2678.

**Handover: the TBox+ABox consistency certificate (not started).**
Theorem to prove (Lean, `FrontCheck` level): for a source without nominals
(`DModelT`/`DModelQ`/`DModelR` semantics, all local), if `S ∪ ABox` has a
model then `DEntails S A B ↔ DEntails (S ∪ ABox) A B` for names (`⇒`
trivial; `⇐`: the disjoint union of a countermodel of `S` and a model of
`S ∪ ABox`; every constructor of `GC`, functional/at-most constraints,
transitivity and chains are preserved by disjoint unions).  Needs: ABox
syntax and semantics (class and role assertions, individuals as
constants), and a per-run consistency witness.  Witness idea: the CB run on
the TBox already gives, for every root context, a model fragment; for an
ABox whose individuals' types are conjunctions of names and whose role
assertions do not interact with `∀`/at-most/functional constraints, a
model is the disjoint union of the canonical models of the individuals'
types plus the asserted edges, which must then be checked against the
TBox's universal, functional and at-most clauses (all clauses with a body
role atom).  2678 also needs KM's sort clauses (`A(x) ∧ __data__(x) → ⊥`,
`→ Q(x) ∨ __data__(x)`): a two-sorted DL semantics, or the sort theory as
trusted source axioms like the `__dt__` clauses.

### 5.0d Sixth session (2026-11-30): role-chain automata, at-most-one, the bottom prepass

Checker `cbalg-cert-check-25` (Lean theorems below; decoder changes recorded
in section 3), engine `km-front3` (= this branch: `km classify
--cbalg-checker` also sets `KM_NO_BOTTOM_PREPASS`).

**`__ria__` automata (3231, 4897): `FrontRIAX`, `FrontCheckR`.**  The
closure of `FrontCheckT` makes every role of the closure set transitive,
which breaks the move `q₃(z₀) ∧ P7(x,z₀) → q₂(x)` of KM's automaton for
`∃P7.Place` (`P7` is not transitive, its sub-roles `P26`, `P27` are).  The
completeness half now takes `FrontRIA.closeR` (every role becomes the union
of the paths of its words) for the RBox read off the clauses: the told
inclusions `S(x,z₀) → R(x,z₀)` and `T ∘ T ⊑ T` for the transitive roles.
Every equality-free clause must be admissible (`admR`, decided per run):
no body role outside the simple ones; a told inclusion; an inverse bridge,
when the bridges are closed under the RBox (`mirB`, `FrontRIA.mirror`:
sub-roles bridged into sub-roles, transitive roles into transitive roles);
a domain or range clause of any role (`first_edge`, `last_edge`: every letter
of every word of `R` is a told sub-role of `R`, `gen_letters`); or a move or
consumer `S(x,z₀) ∧ ⋀C(z₀) → Q(x)` whose automaton reads every word of `S`
from `Q` to the filler.  The automaton is the one the clause list itself
defines (states are concept names, `none` is "`⋀C` holds": `AccC`, moves and
ε-moves up to atom order, `accC_run`), so KM's `__trans__` encoding (a move
into the filler) and its `__ria__` encoding (`C(x) → q₁(x)` as an ε-move into
the filler) are the same case.  "Every word" is decided by a set of triples
`(q, R, q')` closed under the RBox's rules (a one-letter run for `R`; the
triple for every told sub-role; a middle state for `T ∘ T`), computed as a
greatest fixpoint (untrusted) and checked (`goodB_sound`).  Soundness reads
each marker as a disjunction of `∃R.G` and `G` (untrusted readings by a
fixpoint over the marker clauses): an ε-clause is sound when every disjunct
is covered up to a told role inclusion (`covL`), a move `S(x,z₀) ∧ A(z₀) →
B(x)` when `∃S.d` is covered for each disjunct `d` of `A`, or `d = ∃R.g` and
some transitive `T ⊒ S, R` has `∃T.g` covered (`moveOK_sound`).  Transitive
roles are the declared ones and inverses of declared ones (`txB`,
`tx_trans`).  Readouts `front_entailsR`, `front_unsatR`, `front_consistentR`
(same statements as `FrontCheckT`); non-vacuity `NVCertR.nv_frontOKR` (the
3231 shape: `T ⊑ S`, `Trans(T)`, the consumer `∃S.C ⊑ Q` with its automaton,
by `decide +kernel`).  3231: front half 2.5 s (a first `goodB` that
recomputed ε-closures took 110 s; now one table per state); 4897: 0.4 s.
Tampering (3231): without `Trans(P26)` 11 clauses are not justified; without
`P26 ⊑ P7` the inclusion clause is not justified.

**At-most-one (7639; 1618 by `≥1`): `FrontCheckQ`.**  Every number
restriction in the corpus has `n = 1`.  The decoder reads `≥1 R.C` (and
`at-least` definers with `n = 1`) as `∃R.C`, and `A ⊑ ≤1 R.C` (also as a
conjunct of a right side) as a constraint `(A, R, C)` of the source (trusted
decoding, section 3).  KM's clauses: `A(x) → Q(x)` and the schema `Q(x) ∧
R(x,z_i) ∧ R(x,z_j) ∧ P(z_i) ∧ P(z_j) → z_i ≈ z_j` (`qsOK`, atoms in any
order).  Soundness: every disjunct of the reading of `Q` (untrusted: the
disjunction of the guards of the constraints with that role) is below a
constraint's guard and `P` below its filler (`ent`).  Completeness: each
constraint has a schema clause with its role, outside the closure set and
not pruned, and the clauses `A(x) → Q(x)` and `→ P(x)` (or `C(x) → P(x)`),
so the model `FrontCheckT` builds satisfies it.  `frontOKQ` runs
`frontOKT` on the other clauses.  Readouts `front_entailsQ` etc. against
`DModelQ` (= `DModelT` and the constraints); non-vacuity
`NVCertQ.nv_frontOKQ`.

**Inclusions between enlarged roles (1272).**  With the diagnostic mode
`CBALG_FRONT_ONLY=1` (prints `FRONT-ONLY`, never an acceptance, skips the CB
half) 1272's frontend half failed in `pruOK`: the symmetric roles
`homologous_to`, `orthologous_to`, `paralogous_to`, `similar_to` are
enlarged by their own converse (pruned bridges), and the inclusions
`orthologous_to ⊑ homologous_to ⊑ similar_to` read an enlarged role without
being a bridge.  `bridgeOK` (core `FrontCheck`) now also admits an inclusion
`a ⊑ c` between enlarged roles whose partners are included (the clause
itself for roles enlarged by their own converse, or another clause), and
`model_enl` covers it (`rinc_apply`).  Two more 1272 fixes: the pruned pair `has_part`/`part_of` (`part_of`
transitive) must lie wholly inside or outside the closure set (`pruT`), so
the decoder now closes the set under pruned pairs; and the frontend half
was quadratic in the clause count (92,105 clauses): `frontOKT` now walks the
clause list against the `frontOK` list in one pass (`walkB`) and `admB`
looks up only untrusted candidate clauses per clause (indices into the
equality-free list, `admAll`, `admX_mono`; the decoder indexes clauses by
body).  1272 is accepted on both halves and the frontend (CB half 253 s, frontend
half 759 s, 5.7 GB); the old
diagnostic path alone ran over 15 min.

**The bottom prepass.**  On the default route 1618's clauses held 19
`A(x) → ⊥` clauses (and forced subclasses) from `frontend/bottom_prepass.rs`,
entailed but not justifiable clause by clause.  `km classify
--cbalg-checker` now sets `KM_NO_BOTTOM_PREPASS` (the engine derives the
same unsatisfiable classes itself); `front_all.sh` does the same.  Published
answers byte-identical to the plain route: 1618, 3231, 4897, 7639 (certified
`km classify` against plain `km classify`).  Regression (checker `cbalg-cert-check-25`, engine `km-front3`,
`front_all.sh`, clause sets with the prepass off, outputs
`/mnt/data1/leechuck/km-work/cb-refine-s10/`, log
`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s8/front25.log` and
`front25_1272.log`): CB half accepted on all 23; frontend half accepted on
22 of 23 (all but 2678).  Plain `km classify` with and without the prepass:
identical on all 23.

**Decoder fixes** (all fail-closed before): the `fenced` RBox rows name
their role by an IRI without `#` on 7639 (`…/foaf/0.1/currentProject`);
the local name is now taken after the last `#` or `/`.  An `inverse` axiom
with one role outside the clause signature (7639: `curates`) is skipped like
`symmetric`/`transitive` (trusted reading: that role is the converse of its
partner; a second partner, or the same role also skipped as symmetric,
transitive or a chain target, is refused).  Hints: the definers table may
list the operands of `⊓`/`⊔` in another order than the source axiom
(1618 on `cb_plain1`: `SpatialThing ⊓ StorageLocation`); both orders are
now indexed (untrusted).

**2678** stays refused: its source has an ABox (298 rows; the certified
route drops it, section 5.0c), and its TBox alone still fails: KM's sort
clauses `ADDRESS(x) ∧ __data__(x) → ⊥` (object classes disjoint from data
values) are not source axioms of the DL syntax.  Not started: the
TBox+ABox consistency certificate (item 4 of the coordinator).

**Counterexamples (answer-changing): none.  No KM bug found.**

### 5.0c Fifth session, second part (2026-11-30): handover

Checker `cbalg-cert-check-19` (decoder changes only, no new theorem):

* RBox rows `fenced complex-domain R`, `fenced complex-range R`,
  `fenced inverse-functional R` are diagnostics of `frontend/rbox.rs` for
  axioms that stay in the source list; the decoder now accepts such a row
  only when the source holds `∃R.⊤ ⊑ …`, `⊤ ⊑ ∀R.…` or
  `inverse-functional R` itself, and refuses it otherwise.
* `symmetric`, `transitive` and a `chain … ⊑ S` for a role outside the
  clause signature are skipped; every other mention of such a role is
  refused, so reading it as the full relation satisfies those axioms
  (trusted decoding, section 3).

Effect: 3231 and 1272 now get past decoding but are still not exact:

* **3231**: 31 clauses not justified, all `__ria__` automaton clauses for
  `∃P7.Place`-style consumers over a non-transitive role with transitive
  subroles (`P26 ⊑ P7`, `P27 ⊑ P7`).  KM's states: `q1 = C`, ε-clauses
  `q1→q3→q5`, `q3→q7`, `q4→q5`, `q6→q7`, `q4→q2`, `q6→q2`, `q2→q0→Q`, edges
  `P7·q3 → q2`, `P26·q5 → q4`, `P27·q7 → q6`; solved,
  `q0 = ∃(P7 ∪ P26⁺ ∪ P27⁺).C`.  Next step: (a) soundness: read each state
  as a DL concept (`q4 = ∃P26.C`, `q5 = C ⊔ ∃P26.C`, `q2 = ∃P7.C`), justify an
  edge clause `q_b(z) ∧ T(x,z) → q_a(x)` with `q_a = ∃T.G`, `T`
  transitive, `q_b ⊑ G ⊔ ∃T.G` (a generalised `transB`) and the ε-clause
  `q4 → q2` by the role inclusion `P26 ⊑ P7` (needs `ent` with role
  inclusions or a dedicated case); (b) completeness: a model construction
  that enlarges `P7` by `P26⁺ ∪ P27⁺` instead of closing `P7`
  (`FrontTransX.close_modelX` closes every role of `Tc`, which breaks the
  edge clause over `P7`), with the automaton argument per run.  The same
  `__ria__` scheme blocks **4897** (60 states, roots `_has_part`,
  `_part_of`).
* **1272**: no `__ria__`; the chain goes into an unused role.  `frontOK`
  now fails with every clause justified and every axiom entailed, so the
  failing part is `pruOK` or `lemOK` (7,755 lemmas); the frontend half takes
  561 s there (CB half 247 s).  Not diagnosed further.
* Number restrictions inside concepts (**1618, 2678, 7639**): not started
  (section 6, item 1a).

**Certified classify drops 2678's ABox** (item 3 of the coordinator):
`--cbalg-checker` forces the route `cb_plain1`, which drops ABox assertions
(157 class, 44 role on 2678; `orchestrate/mod.rs` around line 2130 fails
closed with "the answer would be approximate").  This is correct fail-closed
behaviour, not a bug.  To publish, the certified route must also certify
that TBox+ABox is consistent: for an ontology without nominals a
consistent ABox does not change named subsumptions (disjoint union of a
model of the knowledge base and a countermodel of the TBox), so the TBox
certificate plus a consistency certificate suffices.  KM's CB route that
keeps the ABox uses a ground context (individuals), which the checker
refuses; certifying it is section 6 item 3 (nominal engine-state checks).
Not started.

### 5.0b Fifth session (2026-11-30): 2678, the frontend for equality and transitivity

**2678 accepted** (both halves).  Completeness half: the run has r-Succ off
(no backward role atom in the ontology) and failed the r-Succ condition in a
root.  `EqNoOffer.completenessE0` drops that condition by a reduction:
adding every hypothesis `B(y) → B(y)` to every non-root context gives a
structure that is closed *with* r-Succ and has the same root (proof in
section 2), so `completenessE` applies to it.  `checkE` asks r-Succ closure
or `noOfferB` (no backward ontology atom, no context head `R(x,y)`; 2678:
0 of each).  Positive half: 2678's contexts hold equations (307 Eq events,
all into concept atoms), so the equality-free history of the third session
does not apply; `CertHistE` checks the history over the clauses with
equality (Hyper with equality heads, Pred, Eq, Factor).  2678: 17,080
events, both halves in 4.6 s.  Tampering: dropping a published superclass
(`REJECT … entailed (unit) but not published`), adding one (`… published
but no unit`), pointing one Eq event's premise at the equation clause
itself (`REJECT … event 15055 (eq (predicate)) fails its check`).

**Frontend half beyond ALCHI.**  (a) Functional and inverse-functional
roles (`FrontCheckE`): KM's clause for `Functional(R)` is exactly
`R(x,z_i) ∧ R(x,z_j) → z_i ≈ z_j` (87 such clauses on 2195, 1 on 3640);
`frontOKE` asks each clause with an equation to be that schema for a role
of the source's functional list and each functional role to have it; the
rest is `frontOK` on the equality-free clauses.  (b) Transitive roles
(`FrontTransX`, `FrontCheckT`): KM drops `Trans(T)` and replaces each
existential consumer over `T` by a marker `P = __trans__T__C`
(`C(z₀) ∧ T(x,z₀) → P(x)`, `P(z₀) ∧ T(x,z₀) → P(x)`, `P(x) → Q(x)`).
Soundness reads `P` as `∃T.C` and uses `Trans(T)` for the propagation
clause.  Completeness takes a clause model, restores the pruned inverse
bridges (`enl`), and replaces every role of the closure set `Tc` (the
transitive roles and the roles they are included in, e.g. `T ⊑ R` on 3931)
by its transitive closure; every clause must be admissible (`admB`: no body
atom over `Tc`, a bridge between roles of `Tc`, a consumer with its two
markers, a first-step or a last-step clause, all up to atom order), so the
closure is still a model (`close_modelX`), now with `T` transitive, and the
pruned bridges stay restored (`enl` of the closure is the closure).
Functional roles must lie outside `Tc` and outside the restored bridges.

Results (checker `cbalg-cert-check-18`, engine `km-front2` = `85c6ca45`,
driver `tools/cb_refine/front_all.sh`, outputs
`/mnt/data1/leechuck/km-work/cb-refine-s7/`, log
`/mnt/data1/leechuck/km-work/cb-refine-s5/work/front18.log`):

| result | ontologies |
|---|---|
| answer proved exact against the DL source (both halves and the frontend) | 17: the 12 of section 5.0a and 2195 (functional), 2333 (transitive, inverse, pruned bridges), 3640, 10951 (functional, transitive, inverse), 3931 (functional, transitive, `T ⊑ R`) |
| CB answer proved exact for the clause set; frontend refused: `≥ n`/`≤ n` inside concepts | 3: 1618, 2678, 7639 |
| same; frontend refused: role chains (`__ria__` markers) | 2: 1272, 4897 |
| same; frontend refused: RBox row `fenced complex-range` | 1: 3231 |

Frontend time: 0.6 s (3640), 2.2 s (3931), 2.7 s (10951), 5.6 s (2333,
996 lemmas); a first version of `admB` that tried every clause with a
single head concept as a marker took 16 s on 3640 and over 5 min on 2333.
Tampering: without `Trans(part_of)` in 2333's source, 411 clauses are not
justified (`front checked false`); without one `Functional` axiom in
2195's source, the schema clause is refused.

Certified `km classify --cbalg-checker` on 2678 (checker 18): the worker
answer is accepted, but classify exits 3 because the `cb_plain1` route
drops 2678's ABox (157 class and 44 role assertions; "the answer would be
approximate"), so nothing is published (fail closed, as before for a
different reason).

Build: no Lake (section 7).  `tools/cb_refine/incr_build.sh ContextCalculus`
with the 17 modules added or changed since the last full Lake build (the
merged `goal/cb-algorithm` files and this session's): 546 modules in the
library's import closure, 18 compiled (those, their dependents, the root),
no error; unchanged modules keep their oleans and were not recompiled.
`cargo` was not run (no Rust change this session).

**Counterexamples (answer-changing): none.**  No engine bug found this
session.

### 5.0a Fourth session (2026-11-29): the frontend half

Method (`FrontCheck.lean`, section 2): a per-run check, not a model of the
clausifier.  `normalise` is 2,900 lines with trigger absorption (DNF of
antecedents, contrapositives, negative disjuncts moved into bodies),
polarity-dependent definers, shared restriction definers and the `∀`
introduction family; the clause stream is further pruned
(`prune_dead_inverse_bridges`) and extended (domain/range, datatype
clauses).  Matching `FrontSRIQG.kmSG` exactly would have needed all of that
in Lean plus deciders for its side conditions.  Instead the checker shows
the two model inclusions directly: every clause is valid in every model of
the source once definers are read as their concepts (soundness of the
clause set), and every source axiom holds in every model of the clause set
(completeness), by small validity tests whose soundness is proved.
Untrusted hints keep the tests small: per clause one source axiom, per
axiom the facts over its symbols, and derived lemmas `Q ⊑ ψ_Q`, `ψ_Q ⊑ Q`
for definers bottom-up, so a deep axiom is checked one level at a time.
Inverse bridges the frontend pruned (6246: 10 of 68 directions) are
restored by enlarging the role with its partner's converse, still a model
of the clause set because only the partner bridge reads that role
(`pruOK`, `model_enl`).

Plumbing: `KM_CBALG_FRONT` (set by `km classify --cbalg-checker`) makes the
frontend record the ontology as `normalise` receives it
(`frontend/cbalg_source.rs`, field `cbalg_source` of the worker input); the
snapshot carries `role_names`; the certified worker writes `front.json`
(source, RBox rows, definers) and runs `cbalg-cert-check SNAPSHOT ANSWER
FRONT`, which reports `front checked true|false` on its first line;
`KM_CB_CBALG_FRONT_REQUIRED` makes the gate require it.

Results (checker `cbalg-cert-check-13` = `8a67d016`, engine `km-front` =
`4aaea9df`, driver `tools/cb_refine/front_all.sh`, snapshots
`/mnt/data1/leechuck/km-work/cb-refine-front/`, logs
`$HOME/tmp/cb-refine/front1.log`, `front2.log`):

| result | ontologies |
|---|---|
| answer proved exact against the DL source (both halves and the frontend) | 12: 338, 1034, 1793, 2228, 2237, 2557, 5404, 6246, 13277, 13759, 15098, 15791 |
| frontend half refused: equality (functional roles, `≤ n`) | 6: 2195, 3231, 3640, 3931, 7639, 10951 |
| frontend half refused: transitive roles or role chains | 3: 1272, 2333, 4897 |
| frontend half refused: `≥ n` | 1: 1618 |
| CB answer rejected (as before) | 1: 2678 |

The frontend half takes 9–190 ms on the 12 (1.1 s on 6246, 163 derived
lemmas); before the lemmas and the pure-literal pruning it took 250 s on
6246 and failed on its deepest axiom (a five-level `∃` chain).  Every
clause of the 12 clause sets is justified and every source axiom entailed.

**Counterexamples (answer-changing): none on the corpus.**  One engine
bug found by the algorithm agent (`goal/cb-algorithm` section 4.51,
s35_probes/l1, reproducers `~/tmp/cb-algorithm/s35/l1_d.json`, `l1_e.json`)
was traced here: `hyper_results` pinned the triggering maximal predicate
only at the *first* body position it unifies with.  In
`C(y0) ∧ C(y1) ∧ p(x,y0) ∧ q(x,y1) → y0 ≈ y1` with `C` on the p- and the
q-successor, the instance needing the trigger at `C(y1)` was found only
when the other premise arrived later; when it had arrived first, the
resolvent was lost and `A ⊑ ⊥` was missed (single body order, `l1_d`).
**Fixed** (`7fe94169`): every unifying position is pinned; regression
test `engine/tests/hyper_side_positions.rs` (single-order and both-order
inputs).  The per-run checker **rejects** the old `l1_d` run (`REJECT
closure or shape check (with equality) failed: context 0 (root true):
hyper`), so certified mode would have refused it rather than publish the
wrong answer; `l1_e` (both orders, correct answer) is refused as well, at
r-Succ (the no-r-Succ equality variant of item 2).

Builds and tests (fourth session): `lake build ContextCalculus` before the
merge of `goal/cb-algorithm` (`e51dcaa0`): 9203 jobs, no error.  After the
merge (`85c6ca45`) `cargo test --release`: 3895 passed, 21 failed, the
same 21 library tests that fail on `goal/cb-algorithm` (hypertableau and
CB-derivation Lean-evidence tests); the 28 data-property failures of the
pre-merge run are fixed by the merged `1763c58d`.  Certified classify with
`KM_CB_CBALG_FRONT_REQUIRED` (`km-front2` = `85c6ca45`): 338, 1793, 5404,
6246, 13277 publish the default answer; 15791 refuses on the `cb_plain1`
route (its ABox stays in the source there; on the automatic route the
frontend half accepts it); 1618 refuses (`≥ n`).  The post-merge `lake
build` was stopped: Lake tried to re-clone `plausible` in the shared
package cache (it reported a changed URL) and failed on memory; the
re-cloned checkout is at the manifest revision `86210d4` but has no build
outputs.

### 5.0 Third session (2026-11-29)

Checker `cbalg-cert-check-10` (= `aa30f094`), engine `km-cert` (=
`cb4774af`), both in `/mnt/data1/leechuck/km-work/cb-refine-bin/`; the
snapshots of section 5.1 (`cb-refine-snap2/`), log
`$HOME/tmp/cb-refine/all9.log` (checker 9 = 10 before the merge fix).

| result | ontologies |
|---|---|
| whole CB answer proved exact (both halves) | 22: the 21 of section 5.1 and **1272** |
| rejected: equality, Sequoia order, r-Succ off (section 4) | 1: 2678 (now passes Hyper, Eq, Pred; fails at r-Succ in a root) |

**1272** (30,916 contexts, 773,241 clauses, 61,550 edges): both halves in
280 s and 5.7 GB (engine with history 13 s, 1.3 GB); before, over 60 min
without finishing.  The fix is the Pred index of section 5.1, proved
(`predOKI_sound`): each context's function-free clauses are bucketed once by
their first body atom outside the core (`mkPIdx`, `mem_mkPIdx`); per edge
`u --f_i--> v` only the buckets of `b` with `up i b` maximal in some clause
of `u` are visited (`pback i (up i b) = b`, `pback_up`), plus the clauses
whose body lies in the core.  A skipped clause has a body atom without a
premise, so its Pred condition is vacuous.  The other 21 inputs are as fast
as before (14.7 s 10951, 14.8 s 3231, 25 s 6246, under 5 s the rest).

**Certified `km classify`** (`--cbalg-checker`, section 7), measured on the
23 (`$HOME/tmp/cb-refine/overhead.log`, `cb-refine-ovh/`): the published
JSON equals the default route's output on all 21 other accepted inputs
and on 1272; 2678 exits 6 (refused).  So 22 of 23 corpus
ontologies classify in certified mode with the default answer.  Wall time default route → certified:
0.01–0.03 s → 0.09–0.16 s on the ten small inputs, 0.02 → 0.40 s (1618),
0.17 → 3.2 s (2333), 0.09 → 2.6 s (3640), 0.08 → 5.1 s (3931), 0.19 → 2.6 s
(5404), 0.02 → 3.1 s (4897), 0.11 → 15.3 s (3231), 0.26 → 16.0 s (10951),
0.04 → 33 s (6246; the plain CB route alone takes 3.9 s there, the default
route answers elsewhere), 3.2 s → 298 s and 5.7 GB (1272; same JSON as
the default route).  Against the plain CB route (`cb_plain1`, same
engine without history and checker) certified mode takes 8–60 times as long
(8.5 s → 298 s on 1272, 0.26 → 15.3 s on 3231); the checker dominates (on
6246 two thirds of it is the completeness half, section 5.1).  A first run on 1272 was cut off
by the worker's wall cap (235 s, `KM_CENTRAL_TIME_CAP`) while the checker
ran, and classify refused (fail closed); the flag now raises the cap to an
hour.

**Elim-Q pass** (`goal/cb-algorithm` `35547123`, `selfq.rs`): not yet
checkable.  The pass is switched off whenever `KM_CB_LIVE_STATE` is set
(`selfq::applies`, `Skip::Disabled`), so a certified run saturates the
clauses with loop atoms `R(x,x)`, which the decoder refuses; on the 27
probes of `SelfQRust.lean` certified classify refuses all 27 (exit 6,
"unsupported ontology role atom 65535 65535").  Every one of those probes
also has an individual in the snapshot (`source_individual_count` 1), which
the decoder refuses as well.  The plain and the history run of `s31/q1`
differ only in the internal `__self__` rows (not published).

**Counterexamples (answer-changing): none.**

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

**Handover (eleventh session, 2026-12-01).**  Done: loops with transitive
roles when no role with a loop atom is closed (`FrontSelfNT`, 3 probes),
the route table of rows of unsatisfiable classes (5.0k; open decision:
recommended (A), drop those rows from plain `classify`), test environment
leaks.  Next:

* *Decision on rows of unsatisfiable classes* (5.0k): with (A) the
  orchestrator drops the rows in plain `classify` (as `split_with_options`
  does for the extended outputs), `tests/top_cli.rs` and
  `tests/unsat_rows_route_independent.rs` change, and the audit's refusal
  of such rows becomes dead code (keep it as a guard).
* *Nominals with equality (35)*: needs a merged model that is a congruence
  for the equality clauses.  Plan: per proxy `n`, the closure `≡` of
  `{elements with n}` under "same functional predecessor/successor"; Lean:
  `merge_modelE` over `ModelE` with the quotient by `≡`, valid when every
  class of `≡` is uniform for a label assignment `τ'` that the checker reads
  from the run (the contexts reached from the proxy's root along functional
  roles), and the forcing clauses of `FrontNomQ` extended to those
  successors; check per query as `nomCheckQ` does.  Start with
  `nominal_probes/n3` and `s32/n1`.
* *A closed role with loops* (`ore_ont_8298`): read the loop concept of a
  closed role as `TransGen` loops (`selfDI` with `closeI` applied first) and
  show that the frontend's completeness map turns a model of `elimN` into
  one; or refuse as now.
* *Loops with chains (4)*, *pruned bridges with loops* (`ore_ont_1475`).

**Handover (tenth session, 2026-12-01).**  Done: the publication audit
(every printed row is a checked row), the query-relative nominal check
(`FrontNomQ`, checker 41), inverse roles in class expressions (source
record).  Next:

* *Nominals that need merging*: 47 probes of the 106 have clause answers
  that miss entailments (section 5.0j); publishing them needs the engine
  to merge (a second saturation with the forcing clauses of a chosen `τ`,
  then `nomCheckQ` on that run).  The others fail on a disjunction at a
  proxy (`rt11`); the same second pass would decide it.
* *Loops with transitive roles (13)*: plan worked out, not started.
  `closeI 𝒯` changes only the roles of `Tc`, so when no loop role is in
  `Tc` the loop semantics survive the closure.  Generalise
  `FrontSelfNG.gen_from`/`gen_entails` from `hfrom : ModelE J OE → MX (dI J)`
  to a map `k` with `(k J).conc = J.conc` and `(k J).role R = J.role R` for
  `R ∈ Rs` (lemma: `selfDI σ Rs (dI (k (setL σ Rs I))) = dI (k (setL σ Rs I))`),
  instance `k J = closeI (· ∈ x.Tc) J` with `front_entailsT`'s maps
  (`modelT_of_dmodelT`, `dmodelT_of_modelE`, `pru = []`); for the
  equality-free run lift `elimN` through `liftE` as `front_entailsTNom`
  does; in the checker replace the throw at "loops with transitive roles"
  by `Tc ∩ Rs = ∅` and the T path.
* *Nominals with equality (35)*: as in the ninth-session handover.

**Handover (ninth session, 2026-12-01).**  Done: loops (5.0i), the
inconsistency certificate for nominal sources, alias rows.  Next, by size
on the 718 sample (`s12/results.tsv`, `python3 ../s10/rank.py`):

* *Nominal elements that would need merging (104, "not closed for the
  uniformity clauses")*: not started beyond a design.  The clause answers
  are sound but can be incomplete (`posnom/pn1`).  A per-run merge check
  must show that no answer is missing.  Plan: (1) per proxy `n`, collect
  the labels `L n` of `n(x)` over *every* context whose core contains
  `n(x)` (not only the root); (2) if every such context's labels are in
  `τ n` the run is closed as today; otherwise (3) rerun the engine (or a
  second saturation pass) on `O + {n(x) → P(x) | P ∈ L' n}` restricted to
  the queries whose contexts reach a context with `n` — this is only sound
  when `P` holds of `o` in *every* model, so the check must instead use the
  conditional form: a root `A` whose contexts reach `n` with labels `L`
  needs `O + {A-witness ⊑ ...}`; the clean statement is a *query-relative*
  uniformity: for a query `A`, the models of `O ∧ ∃A` restrict `{o}` to one
  label set.  Write the Lean side as `FrontNom.merge_model` over a model
  where only the elements reachable from the query's witness are merged
  (`Unif` per query, not global), with `Op_A = O + uniformity clauses for
  τ_A n` checked per root.  That needs one closure check per root (the
  checker's `check` on the contexts reachable from that root).
* *Nominals with equality (34)*: as before (merge successors identified by
  the equality clauses).
* *Loops with transitive roles or chains (11 probes)*: the closure
  `FrontTrans.closeI` changes loops; read the loop concept of a closed role
  as `TransGen` loops, or keep `Tc` disjoint from the roles with loop atoms.
* *Inverse roles in class expressions (`__inv__r` with bridge clauses,
  about 20 probes, loops or not)*: decode `__inv__r` as `r⁻` (a fresh role
  defined as the converse: a conservative extension; prove it like
  `FrontCheck.enl`).
* *8627*: as before.

**Handover (eighth session, 2026-11-30).**  Next steps, in order of size of
the refused group on the 718-input sample (`s11/results.tsv`,
`python3 ../s10/rank.py results.tsv`):

* *`R(x,x)` atoms (103 refusals, `UNSUPPORTED unsupported ontology role atom
  65535 65535`)*: reflexive roles and `Self`.  Not individuals.  The CBAlg
  language (`OA`, `LA` in `Basic.lean`) has no `R(x,x)`; the route is item
  4 below: run KM's Elim-Q pass (`selfq.rs`) in certified mode so that the
  snapshot holds `elimQ O` (fresh concepts `R_self`, merge role, no
  `R(x,x)`), check that clause set as usual, recompute `elimQ` in Lean from
  the original clauses carried in the snapshot, and transfer with
  `FrontSelfQ.elimQ_entailsE_iff` (`goal/cb-algorithm`); the frontend half
  then needs `Self`/reflexivity in `GC` (`FrontSelf*.lean` have the DL side).
* *Nominals with equality (34)*: `merge_model` needs merge-safe clauses; a
  functional or `≤n` clause has two neighbours.  Plan: merge each proxy and
  also the successors that the equality clauses identify (quotient by the
  least congruence containing the proxy's elements), proved over `ModelE`
  (`EqGlobal`), with the uniformity clauses read in `checkE` (`runE` today
  returns `a run with equality` for any proxy).
* *Other ABox kinds with nominals*: done (second part of 5.0h).
* *8627*: the nominal part passes; the `__ria__` path does not justify 96
  `__trans__` clauses (a frontend gap independent of nominals).


Done in the fifth session: equality without r-Succ and the positive half
with equations (2678), the frontend half with functional, inverse-functional
and transitive roles (17 of 23).  Done in the fourth session: the frontend
half on the equality-free, transitivity-free fragment (12 inputs).  Done in
the third session: 1272 (body-atom index), equality with the Sequoia order,
the certified `km classify` flag and its overhead.  Open, in order of value:

1. **Frontend half for 2678**: data-property assertions in the source
   (refused; they need the datatype reading of `__dt__val__` assertions) and
   KM's sort clauses for data values (`A(x) ∧ __data__(x) → ⊥`), which the
   DL syntax of `FrontCheck` does not have (a two-sorted semantics, or the
   sort theory as trusted source axioms like the `__dt__` clauses).  ABoxes
   over non-positive sources need a better witness than the one-point
   model (seventh session idea: canonical models of the individuals' types
   from the root contexts plus the asserted edges, checked against every
   clause with a body role atom); `SameIndividual`/`DifferentIndividuals`
   and negative assertions are refused.  Numbers: complex `≥n` fillers, numbers inside other constructors, and ABoxes together
   with `≥n`.  `r ∘ s ⊑ t` consumer families `__riaf__`/`__riab__` and
   domain clauses of chain targets (5.0e).  The parser and the pre-clausal
   rewrites stay trusted (section 3).
2. The six equality runs other than 2678 still use the equality-free
   history (no equation in a context); `CertHistE` would also accept them.
3. **Nominal engine-state checks** (`PosRunOK`, `PredOrig`, the demand
   gate, H4, delivery supports on the ground context): not started.  No
   corpus run has an individual; the probes of `tools/cb_differential` that
   route to CB do (every elim-Q probe has one, section 5.0), so they are the
   test inputs.  First step: decode the ground context and the individual
   terms, then check `PosRunOK`'s closure fields as `check` checks
   `ClosedG`.
4. **Elim-Q runs**: let the pass run under `KM_CB_LIVE_STATE` (today
   `selfq::applies` declines; outputs must stay byte-identical on the
   corpus), so the snapshot holds `elimQ O`; the checker then reasons about
   that clause set (fresh concepts `R_self`, merge role `E`, its congruence
   clauses), and `FrontSelfQ.elimQ_entailsE_iff` transfers the answer to
   `O`.  The pass's agreement with Lean's `elimQ` is a differential test
   (`SelfQRust`), so per run the checker should recompute `elimQ` on the
   original clauses (which the snapshot must then also carry).  Needs item 3
   for the probes, which all have an individual.
5. **Checker speed**: 10–60 times the engine (section 5.0).  The
   equality checker still enumerates premise combinations (`allFns`); the
   depth-first search of `CertCheck` would apply.
6. **Record Pred providers at derivation time** (engine.rs, opt-in): not
   done; 1–2 % of Pred events lack evidence and the decoder searches those
   itself (well under a second on every corpus input).
7. Classes without a root context are still outside every check.

## 7. Building and checking

Eleventh session: `FrontSelfNT` and `NVFrontSelfNT` are proof-only (the
checker does not import them; `link.sh OUT CBAlgCertCheck` relinks it);
`tools/cb_refine/ax11.lean` prints the axioms of 22 theorems.  Checker 42 is
`/mnt/data1/leechuck/km-work/cb-refine-bin/cbalg-cert-check-42`, engine
`km-audit4`.

Tenth session: `link.sh` also links `FrontNomQ`; `tools/cb_refine/ax10.lean`
prints the axioms of `FrontNomQ` and `NVFrontNomQ`.  Checker 41 is
`/mnt/data1/leechuck/km-work/cb-refine-bin/cbalg-cert-check-41`, engine
`km-audit2` in the same directory.

Ninth session: `link.sh` also links `FrontSelf`, `FrontSelfN`,
`FrontRIABuild`, `FrontRIARep`, `FrontRIAAll`, `FrontSRIQ`, `FrontSelfE`,
`FrontSelfQ`, `FrontSelfNQ`; `tools/cb_refine/ax9.lean` prints the axioms of
the loop and inconsistency theorems (50 theorems, each on a subset of
`[propext, Classical.choice, Quot.sound]`).  Lean under memory pressure
(`vm.overcommit_memory = 2` near its limit while a measurement runs) fails
with `failed to create thread`; run Lean when the measurement is idle.

Eighth session: `link.sh` also links `FrontNom`; `tools/cb_refine/ax8.lean`
prints the axioms of the nominal theorems.

Seventh session: `tools/cb_refine/link.sh` also links `FrontCheckA` and
`FrontCheckN`; `tools/cb_refine/ax7.lean` prints the axioms of the new
theorems.  The comparison script is
`/mnt/data1/leechuck/km-work/cb-refine-s5/work/s9/certcmp/run.sh`.

```bash
cd lean
lake build ContextCalculus.CBAlg.CertCheckE ContextCalculus.CBAlg.FrontCheck cbalg-cert-check
.lake/build/bin/cbalg-cert-check SNAPSHOT.json ENGINE_OUT.json [FRONT.json]
```

Since 2026-11-29 the shared package cache's `plausible` has no build and
Lake wants to re-clone it, so the fifth session built without Lake:
`tools/cb_refine/lenv.sh` puts every package's `.lake/build/lib/lean` and a
private build of `plausible` (revision `86210d4`,
`/mnt/data1/leechuck/km-work/plausible-build`) on `LEAN_PATH`; `lc MODULE`
compiles one module with `lean` (olean, ilean, C);
`tools/cb_refine/link.sh OUT MODULE…` compiles the given modules' C and
relinks the checker from Lake's last response file (plausible objects
swapped for the private build, the new modules' objects added);
`tools/cb_refine/incr_build.sh ContextCalculus CHANGED…` compiles every
module of the library's import closure whose olean is missing, the changed
modules and every module importing them, in dependency order.

`FRONT.json` (written by the certified worker when the input carries
`cbalg_source`, i.e. under `KM_CBALG_FRONT`): `{"source": {"axioms",
"dropped"}, "rbox", "definers"}`; the first output line then ends with
`front checked true (…)` or `front checked false: …`.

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
on rejection).

**Certified classification** (`engine/src/bin/km.rs`, third session):

```bash
km classify --cbalg-checker /path/to/cbalg-cert-check ONTOLOGY
```

sets `KM_CB_CBALG_CHECKER` for every CB worker, takes the route
`cb_plain1` (only `cb_plain*` routes are allowed: no EL, HT or tableau arm
can answer), raises the worker's wall cap to an hour (the checker runs
inside the worker), and has each gated worker append `ACCEPT …` or
`REFUSE …` to a log (`KM_CB_CBALG_LOG`, in the temporary directory).
Before publishing, classify requires at least one `ACCEPT` and no other
line; otherwise it prints the reason and exits 6 with nothing on stdout.
Certificate-mode routes decline as under `KM_CB_LEAN_REQUIRED`
(`finite_cover_certificate_mode`).  Still trusted here: the orchestrator's
mapping of the accepted worker answer to the published JSON (internal
names, IRIs), and that on a `cb_plain*` route the published answer is that
worker answer.

Sixth session: `tools/cb_refine/link.sh` also links `FrontRIA`, `FrontRIAX`,
`FrontCheckR`, `FrontCheckQ`; `tools/cb_refine/ax6.lean` prints the axioms
of the new theorems; `CBALG_FRONT_ONLY=1` runs only the frontend half and
prints `FRONT-ONLY (diagnostic) …` (exit 4, never an acceptance);
`front_all.sh` turns the bottom prepass off and takes `GATE_TIMEOUT`.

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
`not_consistentE_of_eqFree`: `[propext, Quot.sound]`.  Third session (same
file, after the merge): `predCl_sound`, `predOKI_sound`, `mem_mkPIdx`,
`pix_get`, `mem_dedupH`, `pback_up`, `EqRustT.rlrT_ext`, `rlrT_ordOK`,
`rlrT_least`, `engLtT_false`, `crk_mono` and the rebuilt `CheckE` readouts:
only `propext`, `Classical.choice`, `Quot.sound` (46 lines of output, no
other axiom).  Fourth session (same file): `FrontCheck.front_entails`,
`front_unsat`, `front_consistent`, `ent_sound`, `shape_iff`,
`model_of_dmodel`, `dmodel_of_model`, `model_enl`, `lem_valid`: `[propext,
Classical.choice, Quot.sound]`.  Fifth session (`tools/cb_refine/ax5.lean`,
40 theorems: `completenessE0`, `closedE_addHyp`, `shapeE_addHyp`,
`complE_of`, the rebuilt `checkE_*` readouts, `histE_valid`,
`stateE_valid`, `histE_entails`, `histE_unsat`, `histE_inconsistent`,
`front_entailsE/unsatE/consistentE`, `close_modelX`, `admB_sound`,
`front_entailsT/unsatT/consistentT`, `dmodelT_of_modelE`,
`modelT_of_dmodelT`, `entails_liftE` and the `NVCertE` witnesses): each
depends on a subset of `[propext, Classical.choice, Quot.sound]`.  Sixth session
(`tools/cb_refine/ax6.lean`, 30 theorems: `front_entailsR/unsatR/consistentR`,
`modelR_of_dmodelT`, `dmodelR_of_modelE`, `admR_clause`, `tx_trans`,
`moveOK_sound`, `covL_sound`, `upsD_sound`, `mirror`, `accC_run`,
`goodB_sound`, `gen_letters`, `simple_of_out`, `first_edge`, `last_edge`,
`front_entailsQ/unsatQ/consistentQ`, `modelQ_of_dmodelQ`,
`dmodelQ_of_modelE`, `model_enl`, `rinc_apply`, `front_entails`,
`front_entailsT` and the `NVCertR`/`NVCertQ` witnesses): each depends on a
subset of `[propext, Classical.choice, Quot.sound]`.  No `sorry`, no new axiom, no
`native_decide`.
