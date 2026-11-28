# The CB algorithm: a Lean model and its correctness proof

Status 2026-11-28, branch `goal/cb-algorithm`. Lean sources:
`lean/ContextCalculus/CBAlg/` (eight modules, about 3,900 lines, no `sorry`,
no new axioms; every main theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`).

## 1. What is proved, in plain words

For every ontology whose clauses lie in the equality-free, individual-free,
Self-free fragment described in section 3, the saturation procedure that the
Lean model defines (the rules Core, Hyper, Succ, the predecessor-label offer,
Pred, with KM's literal order and KM's central or pay-as-you-go strategy):

* **terminates**: a fixed point is reached after at most
  (number of contexts) x (number of possible clauses) rounds;
* is **sound**: every clause in every context is a consequence of the
  ontology and the context's core;
* is **complete and exact for the published answers**: a class `A` is
  unsatisfiable iff its query context holds the empty clause; `A ⊑ B` holds
  iff the query context of `A` holds the empty clause or the unit `→ B(x)`
  (for every `B` in KM's default order, for every named `B` in the Sequoia
  order); the ontology is consistent iff the `⊤` context does not hold the
  empty clause.

The completeness argument is a model construction from any context structure
that is closed under the rules modulo subsumption (Elim). It does not depend
on the order in which rules fire, so it applies to any run of an engine that
stops in such a closed state.

For the frontend, a model of KM's default structural transformation for
ALCHI in negation normal form (definers, Skolem functions, inverse-role
bridges) is proved to preserve and reflect subsumption between class names,
unsatisfiability of class names and consistency, and every clause it emits
lies in the fragment above (section 4.6).

## 2. Relationship to the Lean reference procedure

The Lean reference procedure of KM 1.8.0 (`StrongGeneral.consistent`,
`SRIQN.Proc.searchGeneralN`) is **not** the CB calculus. It searches for a
finite realisation: core types over a bounded number of elements, labelled
edges, and a type-elimination check (`SRIQN/GeneralProcedure.lean`,
`SearchPropUpTo`). It never builds context clauses, does not use a literal
order, a context-creation strategy, Hyper or Pred. Its run time is the size
of the type space, which is why it needs 71 GB on a 22 KB ontology, while the
CB engine runs the same input in seconds. The two decide the same semantic
question; neither proof says anything about the other procedure.

The model in `CBAlg/` is a model of the Rust engine's calculus. It reuses
from the earlier library only the propositional candidate-model construction
over a fixed interface (`CompletenessExchange.ItrueOver`,
`exists_rank_extending_lower`, `lits_eq_empty_bot`).

The calculus the Rust engine implements also differs from the published
Sequoia calculus in one place that matters for the proof: Pred sends back
every clause whose head is function-free (engine.rs `pred_pool_eligible`),
not only clauses whose head literals are predecessor triggers. The predecessor
triggers only shape the order (they sit at the bottom). The model follows the
engine.

## 3. Languages

### 3.1 What the proof covers (clause level)

`OClause.Guarded` clauses over concept names, role names and Skolem
functions `f_i(x)`:

* atoms `B(x)`, `B(z)`, `R(x,z)`, `R(z,x)`, and in heads also `B(f(x))`,
  `R(x,f(x))`, `R(f(x),x)`, for neighbour variables `z`;
* bodies contain no Skolem term, and every neighbour variable of the clause
  occurs in a body role atom with `x`;
* no equality or inequality literal, no individual, no atom `R(t,t)`.

### 3.2 OWL constructs whose KM clausification lies in that fragment

Checked by running `km ofn` on one-axiom ontologies and testing every
emitted clause against the fragment (script used:
`tools/cb_fragment_check.py`, which reads the JSON of `km ofn`):

Inside: `SubClassOf`, `EquivalentClasses`, `DisjointClasses`,
`DisjointUnion`, class names, `owl:Thing`, `owl:Nothing`,
`ObjectIntersectionOf`, `ObjectUnionOf`, `ObjectComplementOf`,
`ObjectSomeValuesFrom`, `ObjectAllValuesFrom`, `ObjectMinCardinality(1 …)`,
`ObjectMaxCardinality(0 …)`, `ObjectInverseOf`, `SubObjectPropertyOf`
(also with property chains), `EquivalentObjectProperties`,
`InverseObjectProperties`, `SymmetricObjectProperty`,
`TransitiveObjectProperty`, `AsymmetricObjectProperty`,
`DisjointObjectProperties`, `ObjectPropertyDomain`, `ObjectPropertyRange`.

Outside (the engine handles them with rules this proof does not cover):
`FunctionalObjectProperty`, `InverseFunctionalObjectProperty`, cardinalities
other than the two above (equality and inequality literals),
`ObjectHasSelf`, `ReflexiveObjectProperty`, `IrreflexiveObjectProperty`
(atoms `R(x,x)`), `ObjectOneOf`, `ObjectHasValue` and all ABox axioms
(individuals; without `KM_NOMINALS` the frontend replaces a nominal by a proxy
concept, which is sound but not exact), data properties and datatypes, keys.

Two points need care:

* For ALCHI (class inclusions over `⊤ ⊥ ¬ ⊓ ⊔ ∃ ∀`, inverse roles, role
  inclusions) the structural transformation is proved correct
  (`CBAlg/Front.lean`, section 4.6). Not proved: transitivity and role
  chains (`__trans__`/`__chain__` concepts in `frontend/preprocess.rs`),
  n-ary `⊓`/`⊔`, domain/range/disjointness shortcuts, the absorption options
  (`KM_ABSORB`, `KM_TRIGGER_ABSORB`, `KM_EMELIM`, `KM_ABSORB_HOIST`, all off by
  default). The default polarity pass for complement definers has its own
  Lean proof (`PolarityDefiners.step_answers`) on a separate clause type, not
  yet connected to this model.
* `DisjointObjectProperties` and `AsymmetricObjectProperty`, two of the
  constructs the reference procedure refuses (docs/PROVED-ROUTE-PLAN.md), are
  inside the fragment: the CB engine's clauses for them are covered by these
  theorems. `IrreflexiveObjectProperty` is not (it needs `R(x,x)` atoms).

### 3.3 Published outputs

`Engine::subsumptions` (engine.rs): for each query context of a class `A`,
`owl:Nothing` when the context holds the empty clause, and every `B` with a
unit `→ B(x)`; `Engine::inconsistent`: the `⊤` context (empty core) holds the
empty clause. The theorems in section 4.4 are exactly these readouts. Not
covered: the ground (nominal) context, `nominal_shortcuts`, the
`nothing`-concept prepass (a class with a told clause `C(x) → ⊥`, which is
sound by itself), realisation and property hierarchies.

## 4. Theorems

All in namespace `ContextCalculus.CBAlg`.

### 4.1 Model (`CBAlg/Basic.lean`)

Local atoms `LA` (`cx B`, `cn B n`, `out R n`, `inn R n` with `n ∈ {y, f_i}`),
ontology clauses `OClause`, Skolem interpretations `Interp`, `Model`,
`Valid O K c` (the clause holds wherever the core `K` holds), `Entails`,
`Unsat`, `Consistent`. Context structures `CState` and the closure conditions
`Closed O st ord`:

| condition | rule | Rust |
|---|---|---|
| `core` | Core | `add_core` |
| `hyper` | Hyper, `σ(x)=x`, premises maximal, premise map injective | `hyper_results`, `build_hyper_resolvent`, `unify` |
| `succ` | Succ: a maximal head atom over `f_i(x)` has an edge and a hypothesis there | `propagate_inner`, `apply_succ` |
| `rsucc` | predecessor-label offer: a maximal `B(x)` gives `B(y) → B(y)` to every successor | `rsucc_pool_eligible` and the r-Succ cross step |
| `pred` | Pred for function-free clauses, body and core resolved | `pred_pool_eligible`, `pred_payload`, `apply_pred_payload` |
| `coreFact` | successor cores are unit facts of the predecessor | `fact_trigger_sets` |

### 4.2 Completeness of the closure conditions (`CBAlg/Completeness.lean`)

`completeness (hcl : Closed O st ord) (hsh : Shape st ord rk q)
(hg : ∀ oc ∈ O, oc.Guarded)`: there is a model of `O` and an element where
the core concepts of the root context `q` hold; and for every `B` whose atom
is rank-least among the head atoms of `q` and whose unit `→ B(x)` is not in
`q`, `B` fails there.

`Shape` collects: `q` is never a successor; clauses of `q` have empty bodies;
`q` does not hold the empty clause; bodies of other contexts are interface
atoms; cores are interface atoms; the orders are irreflexive; per-context
injective ranks that are compatible with the order inside each clause head
and, outside `q`, put the interface atoms first.

Proof structure: `nodeOf` unfolds the context graph into a tree of paths;
each node carries the candidate model of its context over the interface
values given by its parent (`ItrueOver`). `child_interface` (Pred) shows that
the parent's values satisfy the child's function-free clauses, `local_sat`
that the candidate model then satisfies all clauses, `deliver` and
`supp_of_hyp` (Succ and the label offer) that true interface atoms are
supported, `inst_sat` (Hyper) that every local ontology instance holds,
`agree` that local and global values coincide, and `model_sat` that the
unfolding is a model.

`completeness0` (`CBAlg/NoOffer.lean`): the same conclusion from the
closure conditions without the label offer (`Closed0`), for ontologies
without backward role atoms (`OClause.NoInn`) and states whose clause heads
never hold `R(f(x),x)` or `R(x,y)` (`NoOfferShape`).

### 4.3 The procedure (`CBAlg/Procedure.lean`)

`Setup` (ontology, orders, cores, root predicate, strategy) with `Setup.WF`
(guarded clauses, interface cores, root cores without `y`, the strategy picks
a context whose core lies in the fact triggers and which is not a root).
`round` adds every one-step consequence (`Step`); `run n`; `saturate`.

* `saturate_fixed`: `round P (saturate P) = saturate P` (termination within
  `bound` rounds).
* `closed_of_fixed`: a fixed point is `Closed`.
* `shapeInv_run`: bodies of successor contexts are interface atoms; root
  clauses have empty bodies and no atom about a predecessor.
* `closed0_of_fixed`, `noOfferInv_run`: the same for runs without the offer.
* `hyper_valid`, `pred_valid`: rule soundness.

### 4.4 Exactness (`CBAlg/Classification.lean`)

With `OrdSpec P` (each order is a strict partial order in which interface
atoms are downward closed) and `OfferOK P` (the offer is off only for
ontologies without backward role atoms and cores without `R(x,y)`):

* `unsat_iff`: `⊥ ∈ saturate P r ↔ Unsat P.O A` for a root `r` with core
  `{A(x)}`;
* `entails_iff`: `(⊥ ∈ saturate P r ∨ (→ B(x)) ∈ saturate P r) ↔
  Entails P.O A B` when no atom without `y` lies below `B(x)` in the root's
  order;
* `consistent_iff`: `⊥ ∉ saturate P r ↔ Consistent P.O` for a root with
  empty core.

### 4.5 The engine's order and strategies (`CBAlg/RustInstances.lean`)

`rustLt` transcribes `pred_lteq_base` (predecessor triggers at the bottom;
term-major on the largest term; concept tie; concepts below roles; roles by
source, target, iri), for any trigger bits, term ranks and role ranks.
`rust_ordSpec` proves `OrdSpec`; `rust_readout_min` proves the readout
condition when nothing lies below `B` in the concept tie. `centralSetup`
(successor keyed by fact-trigger core and remaining triggers, engine.rs
`central_successor_for_key`) and `perFSetup` (`successor_for`) satisfy
`Setup.WF` (`centralSetup_wf`, `perFSetup_wf`) and `OfferOK`
(`centralSetup_offerOK`, `perFSetup_offerOK`), with the offer switched on
exactly when the ontology has a backward role atom, as in the engine.

Final statements, for the central strategy with the engine's order (`kmRun`):
`km_unsat_iff`, `km_entails_iff`, `km_consistent_iff`, and the two regimes
`km_default_entails_iff` (incomparable concepts: every `B`) and
`km_sequoia_entails_iff` (`KM_SEQ_ORDER`: every named `B`).

### 4.6 The frontend (`CBAlg/Front.lean`)

`nnf` and `ext_nnf` (negation normal form preserves meaning); `defs`
(`Clausifier::define`: one definer per non-name subconcept, both directions
for `⊤ ⊥ ¬A ⊓ ⊔ ∃`, the forward `∀` clause, and the `∀` introduction with
`NQ`/`ND` and a Skolem function when `intro` selects the concept,
KM's `needs_forall_intro`); `axClauses` (`subclass_clauses`: `Q_C → Q_D`;
role inclusions); `bridges` (`link_inverse`); `tr`.

* `tr_entails_iff`, `tr_unsat_iff`, `tr_consistent_iff`: for an ontology
  whose inverted roles have bridges (`Covers`) and whose left-hand sides get
  the `∀` introduction (`NegCover`, the polarity pre-pass), DL subsumption
  between names, DL unsatisfiability of a name and DL consistency coincide
  with the same questions for the clause set under the Skolem semantics of
  section 4.1. One direction reads the names off a clause model
  (`red_model`, using `red_ext`: definers imply their concepts, and the
  converse at negative occurrences); the other expands a DL model by
  definers and Skolem witnesses (`sk_model`).
* `tr_guarded`: every emitted clause is guarded, so section 4.4/4.5 apply.

### 4.7 End to end (`CBAlg/Rename.lean`)

`entails_map`, `unsat_map`, `consistent_map`: the three questions are
invariant under a renaming of the symbols that is injective on the occurring
symbols. `finL` renames the clauses of `tr O` into finite types (the
occurring symbols plus all class names, as KM interns them).

* `km_alchi_entails_iff`: for an ALCHI ontology `O` (bridges for its
  inverted roles, `∀` introduction for left-hand sides), the query context
  of `A` in KM's saturated run (central strategy, default order, any trigger
  bits and term ranks) holds the empty clause or the unit `→ B(x)` iff
  `O ⊨ A ⊑ B` in the DL semantics.
* `km_alchi_unsat_iff`: the empty clause iff `A` is unsatisfiable.
* `km_alchi_consistent_iff`: the `⊤` context is free of the empty clause iff
  `O` is consistent.

## 5. Where the Rust engine departs from the model

None of these is known to lose an answer; each needs its own argument before
a refinement proof can go through.

1. **Reachability concepts are not pushed without r-Succ**
   (`Pred::is_succ_trigger` excludes `__trans__`/`__chain__` concepts when
   `sig.rsucc` is off). The model pushes every maximal atom over `f(x)`.
   Partial argument: such a concept over `f(x)` comes back only through Pred
   from a function-free successor clause, and when it is maximal at the
   predecessor no role atom is in that clause, so the successor resolved it
   itself. Not proved.
2. **The predecessor-label offer is on only when some clause has a backward
   role** (`clause_enables_rsucc`). **Proved**: the model's offer follows the
   same condition (`Setup.offer`, `hasInnB`), and `completeness0`
   (`CBAlg/NoOffer.lean`) shows that without backward role atoms the offer is
   not needed: no clause head then holds `R(f(x),x)` or `R(x,y)`
   (`noOfferInv_run`), so every ontology instance that sends a neighbour
   variable to `y` has a false guard. `rsucc_labels_only` is set only when the offer would
   otherwise be off (no backward role) and the offer is switched on for
   individual labels (engine.rs `prepare_opts`); central labels then stay off
   exactly in the case `completeness0` covers. Settled for the fragment.
3. **Trigger skip** (`trigskip`, default on): a concept trigger `C(f(x))` is
   not pushed when the current successor already holds `→ C(x)`. Argument:
   later successors along the same edge have larger cores and keep the unit
   by monotonicity of the calculus under core growth. Not proved.
4. **Class-hypothesis dropping** (`redundant_class_hypotheses`): a
   conditional trigger `p` is not offered when a kept trigger `q` of the same
   condition class derives it by a one-premise clause `q → p`. In the
   model's terms the support for `p` is the clause `q → p`, which is true
   because `q` is true whenever `p` is. Not proved.
5. **Deletion and order of rule application.** The model saturates without
   deleting clauses; the engine deletes subsumed clauses and processes
   messages lazily. The completeness theorem is stated for any closed state
   modulo subsumption, so the remaining obligation is that the engine's
   terminal state is closed (a refinement obligation, partly checked today
   by the CB certificate checkers, `CBHyperClosure`, `CBSuccClosure`,
   `CBRSuccClosure`, `CBPredCoverage`).
Differential test (2026-11-28, `tools/cb_differential/`): 600 random
ALCHI ontologies with transitive roles, inverses and role chains (6 classes,
3 roles, 4 to 9 axioms), route `cb_plain1`, default against each optimisation
switched off (`KM_NO_TRIGSKIP`, `KM_NO_CLASS_SUBSUMPTION`, `KM_RSUCC=1`,
`KM_NO_SHARE`, and all four together). No answer differed. The only
differences: four runs with `KM_NO_CLASS_SUBSUMPTION` exceeded the 20 s limit
(seeds 40, 330, 446, 492), and one run listed a redundant subclass line for a
class that both runs report unsatisfiable. So no counterexample to items 1, 3
and 4; they remain unproved.

6. **Self-pairs.** The engine never pairs a clause with itself in Hyper
   outside the nominal ground context; the model's closure condition already
   assumes only injective premise maps.
7. **Other order modes.** `KM_ORDERED_ALL`, `KM_ROOT_ORDERED` and the
   branch order used by the splitting driver order concepts totally; the
   readout condition of `entails_iff` then fails for every concept that is
   not least, matching the engine's own record that these modes lose
   subsumptions without the residue repair.
8. **Safety budgets.** A truncated run (`incomplete()`) is not a fixed
   point; the engine declines to publish it.

## 6. What remains

1. Equality: number restrictions, functionality, Eq, Ineq, Factor, the
   `x ≈ y` predecessor trigger. The completeness proof needs the rewrite-
   system model of the paper; the existing `CompletenessEq.lean` and
   `CompletenessTermRewriting.lean` are pieces of it.
2. Nominals: the ground context, Join, r-Succ, r-Pred, Nom, and the order
   rules R2/R3 (`CompletenessExchange.lean` covers the propositional exchange
   core only).
3. `R(x,x)` atoms (Self, reflexive, irreflexive roles), data properties,
   datatypes, keys.
4. The frontend beyond ALCHI: transitivity and role chains, n-ary
   connectives, sharing details of `q`, the polarity pass connected to this
   model, the absorption options; a check that the Rust clausifier emits exactly `tr`'s clauses
   (today by reading the code; a differential test against `km ofn` would
   make it mechanical).
5. The deviations of section 5 and a refinement proof of the Rust engine
   against `Step`/`Closed`.
6. The open items of docs/PROVED-ROUTE-PLAN.md that concern the reference
   procedure (OWL-syntax regularity transported to `HKSRegular`, query
   completeness, refused constructs, `pizza.ofn` admission) were **not**
   worked on in this branch.

## 7. Building and checking

```bash
cd lean
lake build ContextCalculus.CBAlg.RustInstances
```

`#print axioms` for `completeness`, `saturate_fixed`, `closed_of_fixed`,
`unsat_iff`, `entails_iff`, `consistent_iff`, `km_unsat_iff`,
`km_entails_iff`, `km_consistent_iff`, `km_default_entails_iff`,
`km_sequoia_entails_iff`, `completeness0`, `tr_entails_iff`,
`tr_unsat_iff`, `tr_consistent_iff`: `[propext, Classical.choice,
Quot.sound]`; `tr_guarded`, `perFSetup_wf`: `[propext, Quot.sound]`.
