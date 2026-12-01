# The CB algorithm: a Lean model and its correctness proof

Status 2026-12-01 (fifty-fifth session), branch `goal/cb-algorithm`. Lean sources:
`lean/ContextCalculus/CBAlg/` (234 files, about 74,100 lines, and `DataSingLocal.lean` beside it; no `sorry`,
no new axioms; every main theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`).

## 0. What remains: coverage by input feature (2026-12-01, fifty-fifth session)

**Fifty-fifth session in one paragraph** (section 4.75). Target: the link
from KM's run to the obligations of `km_noNN2_model` for the 57 `noNN2`
inputs, then route and cover them. **Not reached; coverage unchanged:
1,448 covered, 225 declined, 35 open.** Proved: the local step (handover
item 47 (1)): `EqLocalInd.loc_of_local` derives `RealEOK0.loc` at one element
from the closure of its context over the terms `x`, `y`, `f_j(x)` and the
individuals (Hyper with ground body atoms kept, Eq and Factor through
`EqPred.pred_model_red`), with non-vacuity witnesses on a context holding a
merge `f₁ ≈ f₀`, a successor caught by a nominal and a ground role atom. Still
open, and why the 57 stay declined: the tree of such contexts below the
ground context (`rep`, `parOK`, `yOK`, `ifc`, the supports of interface atoms,
distinct targets of head inequations), ground agreement (`gnd`), the
r-Succ/r-Pred obligation `inv`, and the run invariant along `Reach2`; this is
a proof gap, not a wrong answer. Checks: the corrected test rejects all four
probes of session 54 (Python and Lean agree) and accepts four new probes
`s55_probes/q1`–`q4` whose answers need both a merge and a nominal (KM's two
routes agree with HermiT); the 57 as a set: default route 56 agree with
HermiT, HermiT out of memory on 1; CB-only route 52 agree, 4 engine time-outs,
1 crash on a 64 GB allocation (ore_ont_15687); no wrong answer.

The paragraph below is the fifty-fourth session's.

**Fifty-fourth session in one paragraph** (section 4.74). Target: the
link from KM's run to the obligations of section 4.73 for the 99 inputs.
Not proved. Found instead: the syntactic test that selected the 99 is too
weak, so for 42 of them KM's run does *not* meet the run invariant (an
anonymous element points into a nominal along a counted role: a nominal
under a universal catches successors along sub-roles, `s54_probes/g4`; a
counted role merges a successor or the parent into the individual, `g1`,
`g2`). KM answers all probes as HermiT does (it runs Nom): a gap in the
test, no engine bug. `NomCount2` checks a corrected test in Lean
(`noNN2`, `decide`; the probes pass the old test and fail the new one) and
restates the model theorem with it (`km_noNN2_model`); 57 of the 99 pass.
**Coverage unchanged: 1,448 covered, 225 declined, 35 open**; the 57 are
the target for the run-level proof.

The paragraph below is the fifty-third session's.

**Fifty-third session in one paragraph** (section 4.73). Target: the 99
declined inputs with positive nominals and an object at-most restriction on
which KM's Nom rule cannot fire. Proved: the model half. `RedirectEq`
extends the positive route's redirected model to clauses with equality and
merges inside contexts (`redirectE_model`): a realisation meeting local
obligations is a model with the exact nominal semantics, and the one case
that would need Nom (an at-most clause at an individual counting an
anonymous element that points into it) is excluded by an obligation `nn`.
`NomCount` makes the syntactic test a checked predicate (`noNN`, a `Bool`,
`decide` on concrete sources) and proves that on KM's clausification it
gives `nn` from a run invariant (`km_noNN_model`); `RedirectEqPos` shows
that the positive route's closure conditions (`PosRunOK`) already give the
new obligations where there are no number restrictions. Not proved: the
obligations from KM's closure conditions for contexts with equality next to
individuals, so **the 99 stay declined; coverage unchanged: 1,448 covered,
225 declined, 35 open**. The Lean test (role chains included) selects the
same 99 as session 52's script. Empirical check of the 45 smallest: default
route agrees with HermiT on 44 (HermiT times out on one), CB-only route on
38 (7 time-outs); no wrong answer.

The paragraph below is the fifty-second session's.

**Fifty-second session in one paragraph** (section 4.72). Task 1, positive
nominals with object at-most restrictions (191 declined inputs): read and
probed, not proved. KM's CB engine runs the nominal calculus with the Nom
rule; on eleven NN-style probes (`s52_probes/nn1`–`nn11`) both the default
route and the CB-only route `--route nominals` agree with HermiT wherever they
answer, but the CB-only route does not finish on `≤ 2` into a nominal with
forced predecessors (`nn2`, and the three-axiom `min/m3`, 900 s): the Eq rule
on disjunctions of equalities among the additional nominals and Skolem terms
grows without reaching a fixpoint; the default route answers (hypertableau).
No wrong answer, no engine change. A syntactic test splits the 193 declined
inputs with positive nominals and an object at-most: 99 cannot trigger Nom
(no at-most counts edges from anonymous elements into a nominal), 94 can;
the 99 are the next proof target. Task 2 (secondary), forced data without
individuals: **`DataTBoxX`** proves that KM's unsorted abstraction has the
real answers (`fentailsX_tbox_real_iff`, `fconsistentX_tbox_real_iff`: each
data value becomes a copy of an object, and conversely each element is split
into an object and a data node). **Covered 1,422 → 1,448 (85 %), declined
225, open 61 → 35**: 22 of the 31 inputs "forced data, TBox only" covered, 4
more given the datatype-map conditions (type names at negative polarity:
ore_ont_11357, 12824, 1707, 5604; now 8 covered inputs rest on those
conditions), 5 still open (one with Self; four datatype maps outside
`XsdMap2`: `owl:real`, `rdf:XMLLiteral`, facets with `NaN`). Empirical check
of the 26 newly covered: section 4.72.

The paragraph and table below are the fifty-first session's, with the row
this session changed updated.

### The fifty-first session's count

**Fifty-first session in one paragraph.** Recount with one per-input
classifier (`tools/cb_differential/s51_coverage/status.py`, `status_after.py`):
at the start 1,412 covered (one fewer than the fiftieth session's 1,413: ore_ont_9422 has an
asymmetric object property, outside `SrcX`, and was counted among the
inert-data TBox inputs), 235 declined, 61 open (10 inputs with asymmetric or
disjoint object properties and data were counted under data groups: 1
covered, 5 declined, 4 open; they are now open under "role constraints").
The run condition of `DifferentIndividuals` is gone (section 4.71: KM's run
with the `a ≈ b → ⊥` clauses decides `.eqD` and `.eqDC` with merged
individuals; 14 inputs no longer conditional), and number restrictions with
`SameIndividual` and no nominals are covered (`.eqSm`, `.eqSmC`, section
4.71: 10 forced-data inputs, were declined). **Now: covered 1,422 (83 %),
declined 225, open 61**; 4 covered inputs still rest on the datatype-map
conditions, none on a run condition.

**What blocks the 225 declined and 61 open inputs, and where KM's Rust
router sends them** (`km profile`, `selected_route`, all 296 inputs of the
start of the session; script `s51_coverage/prof.sh`). "X" = number
restrictions or functional roles (data ones included: in KM's sorted source
a data role is an object role). Every route listed runs the CB engine: the
nominal portfolios (`certified_nominals`, `certified_card_*`) race the
native completion bridge or hypertableau worker against the nominal CB
engine, which is the exact fallback; `production_all` races the certified
bridge against the CB engine (preferred, always running); `ht_rules` runs
the DL-safe rule stage and then one CB taxonomy run; `elc` is the EL
completion with the production portfolio as fallback. A sampled default
run with `KM_TIMING` (`s51_coverage/engrun.sh`, the first 42 inputs of the
list) shows who answers by default: in 28 of the 42 the hypertableau worker
of the race (`HT-first phase ended … answer=true`), in 3 the bridge, in 11
the log names no winner (the CB stack, or a time-out at 180 s); 2 of the 42
went to `ht_bridge` rather than the profiled route. The CB-only route
`--route nominals` is what the Lean theorems describe.

| Blocking feature | Object only | Inert data | Forced data | Total | KM's route |
|---|---|---|---|---|---|
| **declined** | | | | | |
| positive nominals with X, no identity or negative assertion | 8 | 10 | 54 | 72 | `certified_nominals` (1 profile error) |
| positive nominals with X and `DifferentIndividuals` | 24 | 12 | 29 | 65 | `certified_nominals` |
| positive nominals with X and `SameIndividual` (11 with both identities) | 10 | 0 | 56 | 66 | `certified_nominals` |
| positive nominals with X, negative and different assertions | 1 | 0 | 0 | 1 | `certified_card_nominals` |
| nominals of negative polarity only, with X | 0 | 0 | 2 | 2 | `certified_nominals` |
| Self with individuals and X, nominals or identity | 12 | 2 | 5 | 19 | `certified_nominals` 12, `production_all` 5, `certified_card_proxy_abox` 2 |
| `SameIndividual` with X, no nominals (**now covered**, `.eqSmC`) | 0 | 0 | 10 | 10 | `certified_nominals` 8, `production_all` 2 |
| **open** | | | | | |
| forced data, no individuals (KM's unsorted abstraction; **26 now covered**, section 4.72) | 0 | 0 | 31 | 31 | `production_all` |
| DL-safe rules or keys | 0 | 3 | 10 | 13 | `ht_rules` 12, `nominals` 1 |
| asymmetric or disjoint object properties | 1 | 1 | 9 | 11 | `production_all` 7, `certified_nominals` 4 |
| Self with an ABox and complex class assertions | 3 | 0 | 0 | 3 | `elc` |
| exact data cardinality in an equivalence | 0 | 0 | 2 | 2 | `certified_nominals` |
| forced data, Self with an ABox | 0 | 0 | 1 | 1 | `certified_nominals` |

So 204 of the 225 declined inputs have positive nominals together with
number restrictions (191 of them an object at-most restriction or
functional object role; 103 with `ObjectOneOf`, the rest `ObjectHasValue`
only): H5 with TBox nominals is the one large gap. Negative assertions occur
in a single declined input, and there only with nominals. The 10
`SameIndividual` inputs pass the clause-list check of the datatype map
(`dtcheck2.py`: all OK) and the counting-shape check (`cscan.py`: all
"ok"; functional data roles and `= 1` restrictions only), and none has a
`SameIndividual` with a repeated name.

The table below is the fiftieth session's, with the rows this session
changed updated.


**Which inputs reach a CB engine.** KM's Rust router (`engine/src/routing.rs`,
`semantic_fragment`, `general_rules`, `select_v153`) sends every input to a
route whose bundle runs the CB engine as the main or the fallback arm: the
production portfolios (`production_all*`, `cb_*`) on nominal-free inputs, the
nominal portfolios (`certified_nominals`, `certified_card_*`, `nominals`) on
inputs with an ABox or nominals (the CB engine in nominal mode is the exact
fallback), `nominals` also for DL-safe rules that the frontend turns into
nominal-guarded inclusions, `elc`/`certified_el_production` with the
production portfolio as fallback when the EL certificate refuses, and
`ht_rules` (keys are rewritten to DL-safe rules by `has_key.rs`), whose CB run
classifies the rule-free part. So the question is per input feature, not per
Rust route: every feature combination below can reach the CB engine.

**What the Lean router does with it.** The composed router (`routeXO` of section 4.71 over `routeXM` of section 4.69 over `routeXK` (4.68), `routeXJ` (4.65), `routeXH` (4.64), `routeXC`, `routeXP`, `routeXD` of
section 4.57 over `routeXE`, `routeXSC`, `routeXS`, `routeXN`, `routeXR`,
`routeXA`, `routeX`, `routeP`, `routeI`; theorems `km_composedXD_*`, the H5
route also as `km_composedXEN_*`) either covers a source (KM's published
answer equals the DL answer under the route's hypotheses), declines it
openly (published answer `False`), or the source lies outside the Lean
source language `SrcX` or reaches a route whose hypotheses it cannot meet
("open"). Counts: the 1,708 admitted ORE inputs of `v150-corpus`
(`docs/V1.7.0-CENSUS.md`; construct counts from its `scan.jsonl`, nominal
polarity, complex class assertions and data forcing from a line parser,
`tools/cb_differential/s47_coverage/`, `counts.txt`) and the 503 probe files
`tools/cb_differential/*_probes` (`probe_counts.txt`). The test is
syntactic (see the census limits); "X" means any number restriction or
functional role, "identity" `SameIndividual`/`DifferentIndividuals`,
"negative" negative role assertions.

| Input features | Lean router | Corpus | Probes |
|---|---|---|---|
| TBox only (SRIQ, number restrictions included), no Self | covered (`.tbox`) | 666 | 55 |
| TBox with Self, reflexive or irreflexive roles | covered (`.self`, selfq pass); residual open, see (e) | 13 | 77 |
| ABox (identity and negative assertions included), no X, no nominals, class assertions of class names | covered (`.skip`, `.ground`) | 414 | 27 |
| as above with complex class assertions | covered (`.gc`, section 4.59; was silently open) | 27 | 22 |
| ABox with at-least restrictions, no nominals or identity | covered (`.atl`, `.atlS`, `.atlSC`) | 1 | 20 |
| ABox with at-most or functional roles, no RBox, no nominals or identity | covered (`.eq`, H5) | 0 | 43 |
| ABox with at-most or functional roles and an RBox, class assertions of class names | covered (`.eqS`, section 4.64; was declined) | 15 | 12 |
| as above with complex class assertions | covered (`.eqSC`, section 4.68; was declined) | 6 | 0 |
| number restrictions with `DifferentIndividuals`, no nominals, negative or `SameIndividual` assertions | covered (`.eqD` of `routeXO`, section 4.71, on KM's run with the `a ≈ b → ⊥` clauses, merged individuals included; was under a run condition) | 3 | 0 |
| number restrictions with `SameIndividual` (and possibly `DifferentIndividuals`), no nominals or negative assertions | covered (`.eqSm`, `.eqSmC`, section 4.71; were declined) | 0 object-only, 10 forced data | 0 |
| number restrictions with nominals or negative assertions | declined (`GapRoute`), see (b) and the breakdown above | 43 | 56 |
| nominals of negative polarity only, no X | covered (`.ground`) | 1 | 13 |
| positive nominals, no ABox, no X | covered under run conditions (`.pos`, `PosRunOK`), see (f) | 1 | 66 |
| positive nominals with an ABox, no X | covered under run conditions (`.posA`, section 4.58; was silently open) | 52 | 66 |
| Self with an ABox, no X, nominals or identity | covered (`.selfA`, `.selfR`); complex class assertions with an RBox open | 3 (all open) | 19 |
| Self with X and individuals, or Self with nominals or identity | declined (`routeX`) , see (d) | 12 | 4 |
| data, inert (no value forced), no individuals | covered (sections 4.60, 4.61, on the TBox routes) | 42 | 3 |
| data, inert, with individuals, sorted source on a covered route | covered (section 4.62, `DataSortX`, then the router on the sorted source: `.ground` 37, `.eq` 2, positive nominals 1) | 40 | 1 (`s48_probes/e1`) |
| data, inert, with individuals, sorted source on `.eqS` | covered (sections 4.62, 4.64) | 11 | 0 |
| data, inert, with individuals, sorted source on a declined route | declined (X with nominals or identity 22, Self with X 2) | 24 | 0 |
| data that forces values, no data role counted, with individuals, sorted source on a covered route | covered (section 4.63, `DataRealX`, with `Realize` and `DtSound` from `XsdMap`, section 4.66: 30 of 33, and from `XsdMap2`, section 4.70: the other 3, ore_ont_1430, 10781, 8362); routes `.ground` 18, positive nominals 1, at-least 1, `.eqSC` 11 (counted on `.eqS` before, which a data assertion's complex class assertion misses, section 4.68), `.eqDC` 2 (under the run condition; counted on `.eqD` before) | 33 | 3 (`s48_probes/e2`, `e3`, `e5`) |
| data that forces values, no data role counted or counted as in section 4.67, complex class assertions with at-most and an RBox | covered (`.eqSC`, section 4.68; was declined): ore_ont_4775, and 15682 given the datatype-map conditions (facets) | 2 | 0 |
| data that forces values with `DifferentIndividuals`, no nominals or `SameIndividual` | covered (`.eqDC` of `routeXO`, section 4.71; the run condition of section 4.69 is gone) | 9 | 0 |
| data that forces values, sorted source on a declined route | declined (X with nominals or negative assertions, Self with X); 10 with `SameIndividual` and no nominals now covered (row above) | 151 (of 161) | not reclassified |
| data that forces values with a counted data role (functionality, at-most, at-least of at most one), sorted source on `.eqSC` or `.eq` | covered (section 4.67, `DataRealX` with counted data roles; was open): 74 with the datatype map of `XsdMap`/`XsdMap2`, 3 given the datatype-map conditions (type names at negative polarity: ore_ont_4410, 2837, 8666) | 77 | not reclassified |
| data that forces values with an exact cardinality in an equivalence (`≥ 2 u.F` at positive polarity) | **open**: needs distinct values for distinct data nodes (ore_ont_14379 on `.eqSC`, 10109 on `.eqSC`; 10109 was declined) | 2 | 0 |
| data that forces values, other | TBox only: **covered** for 26 of 31 (`DataTBoxX`, section 4.72; 4 of them given the datatype-map conditions); **open**: TBox only with Self (1) or a datatype map outside `XsdMap2` (4), Self with an ABox (1), see (g) | 36 | 20 (earlier probes, not reclassified) |
| asymmetric or disjoint object properties | open: not in `SrcX` | 1 | 0 |
| DL-safe rules or keys | open: the rule step is outside this proof | 13 | 0 |

Covered: 1,413 corpus inputs (83 %; 1,319 at the start of the fiftieth
session, 1,277 at the start of the forty-ninth); 4 of them given the
datatype-map conditions of section 4.63 (type names at negative polarity in
ore_ont_4410, 2837, 8666; facets in 15682; the 3 of the forty-ninth session
are discharged by `XsdMap2`), 14 under the run condition of `.eqD`/`.eqDC`
(no two individuals merged in KM's final ground state; 3 object-only, 11
with forced data); declined 240, open 55 (other data 36, rules and keys 13,
Self with complex class assertions and an RBox 3, exact cardinalities in an
equivalence on data roles 2, role constraints 1). A correction: the
forced-data inputs counted on `.eqS` (11) and `.eqD` (2) in the
forty-ninth session have data assertions, which are complex class
assertions in KM's sorted source, so the Lean router declined them; they
are now on `.eqSC` and `.eqDC` (section 4.68). Scripts
`tools/cb_differential/s49_coverage/` (the groups) and `s50_coverage/`
(`dtcheck2.py`: the clause-list check of section 4.70; `cscan.py`: the
counting shape of the data number restrictions, section 4.67; `dtfeat.py`).

**Open items, in order of the inputs they affect** (each with the earlier
name used in this document):

* (g) *Inert data covered with and without individuals (sections
  4.60–4.62: 82 inputs); forced data with individuals covered, counted data
  roles included (sections 4.63, 4.67: functionality, at-most, at-least of
  at most one; 33 + 77 + 2 + 9), with `Realize`/`DtSound` from `XsdMap`
  and `XsdMap2` (sections 4.66, 4.70) for all but 4.* Open: forced data in
  TBox-only inputs (KM runs the unsorted abstraction there, where `⊤`
  ranges over data nodes too; 35, 5 with Self), Self with an ABox (1),
  exact cardinalities in an equivalence on data roles (2: distinct values
  for distinct nodes), the datatype map with type names at negative
  polarity (3) and facets (1). Data properties (437 corpus inputs; 115 of them never force a data
  value: no data assertion, no `DataSomeValuesFrom`, `DataHasValue` or
  positive `≥ n` at positive polarity, no `∀`/`≤ n` at negative polarity).
  The two-sorted theorems (`TwoSortedDL`, `DataValueSingletonElision`,
  `DataSingLocal`, section 4.51) are not linked to KM's clause stream and to
  `SrcX`; `t5` (a value whose only undecided relation is to the probe value)
  has no theorem.
* (a) *Done (section 4.58).* Positive nominals with an ABox, no number
  restrictions (52): were sent to `.ground`, whose `GroundHyp.src`
  (`SrcNegS`) they fail; now `.posA` (the ABox as nominal axioms).
* (b) *Partly done (sections 4.64, 4.65, 4.68, 4.69, 4.71; the run
  condition and `SameIndividual` without nominals are done in 4.71, the
  rest of this item is as written in the fiftieth session).* At-most with an
  RBox and an ABox: covered (`.eqS`, `.eqSC` with complex class
  assertions); `DifferentIndividuals` without nominals: covered under the
  run condition (`.eqD`, `.eqDC`; that KM's `a ≈ b → ⊥` clauses never fire
  under it is proved). Open: the run condition itself (with merges the
  clause fires; the invariants of section 4.69 on `runKD`),
  `SameIndividual` with number restrictions (renaming as in `RepOK`, not
  composed with `.eqS`; 10 forced inputs), and number restrictions with
  nominals or negative assertions (43 object-only): H5 with TBox nominals,
  true equality literals at elements (H3), the complement definers of
  nominals (item 37 of section 6, `s35_probes/n3`, `n5`), at-least with
  negative nominals (`AtLeastNomNeg`, proved but not in the router), H5 with
  an RBox.
* (c) *Done for 27 (section 4.59).* Complex class assertions without
  number restrictions: now `.gc`. Open: the 3 with Self and an RBox
  (`.selfR` asks `AtomicAB`), and complex assertions with nominals,
  identity or negative assertions (none in the corpus).
* (d) Self with nominals, identity, negative assertions, or with number
  restrictions and individuals (12).
* (e) Self in the TBox (13): covered when a loop-role set meets `LoopOK` or
  the selfq pass applies; otherwise KM runs on loop atoms and only the
  `EqPred` fields of the renamed state are proved (`LoopRwEq` Succ/Pred
  fields of `EqGlobal` open; the selfq pass's admitted language: section
  4.49 found 7 corpus Self files outside it, all with individuals, so in
  the declined row today).
* (f) Cross-cutting, every input: the run conditions the router theorems
  take as hypotheses (`PosRunOK` and the readout conditions of `.pos`, the
  tunes' orders) are not derived from engine.rs (owned by `goal/cb-refine`);
  the published route theorems are not yet the ones the engine's
  certificate wire refers to (handover (2) of section 4.56, `TuneOKN` for
  the H5 route); r-Pred returning hypothesis consequences `B(o) → Q(o)` to
  the offering successor context is not modelled (not needed by the
  readout, handover (1) of section 4.56); engine follow-ups of the
  forty-fourth handover (certificate tests that decode packed terms,
  stale `Nominals.lean` mirror).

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
stops in such a closed state. Since 2026-11-28 it needs even less from Succ:
the successor need not hold the hypothesis `a → a` for a pushed atom, any
*covering clause* will do (section 4.8). Three of the engine's departures from
the model (trigger skip, class-hypothesis dropping, unpushed reachability
concepts) are of this kind, so the theorems apply to the engine's final state
as soon as that state contains the covering clauses, which a new run-time
check (`KM_CHECK_SUCC_COVER`) verifies.

For the frontend, a model of KM's default structural transformation for
ALCHI in negation normal form (definers, Skolem functions, inverse-role
bridges) is proved to preserve and reflect subsumption between class names,
unsatisfiability of class names and consistency, and every clause it emits
lies in the fragment above (section 4.6).

Equality (number restrictions, functionality): the engine's Eq, Factor,
Ineq and Hyper with equality heads are sound and saturation terminates;
since the change of the engine's literal order to the paper's (171324c2)
completeness is proved at the clause level: every closed context structure
whose root lacks the empty clause has a model of the ontology, with the
exact readouts for subsumption and unsatisfiability, under the ontology
condition that every head inequation comes with clauses creating its two
Skolem terms (section 4.10). Since the fourth session (2026-11-28) this is
composed end to end (section 4.13): the saturation procedure with equality
terminates, its fixed point is closed, every clause is sound and the shape
conditions hold (`EqProc`), and for an ontology of ALCHI axioms plus
cardinality axioms in KM's normal form (`A ⊑ ≥ n r.B`, `A ⊑ ≤ n r.B`,
`≥ n r.B ⊑ A`, `Functional(r)`) the published answers of any such run are
exactly the DL answers (`km_q_entails_iff`, `km_q_unsat_iff`,
`km_q_consistent_iff`). Every conditional theorem has a concrete instance
that meets its hypotheses (section 4.11).

Fifth session (2026-11-28, section 4.14): the engine's literal order with
equality (calc.rs `lteq`) is modelled; for every concept `B` a literal rank
extending it with `B(x)` least is constructed, so **one run gives the exact
answer for every `B` at once**; the run with the engine's order and the
central strategy meets every condition of the procedure, which gives the
end-to-end theorems for that concrete run (`km_q_rust_entails_iff`). For
role chains and super-roles of transitive roles, KM's role-inclusion
automata (`__ria__` markers) are proved sound and to lose no answer
(`FrontRIA`, section 4.15).

Sixth session (2026-11-28, sections 4.14, 4.16, 5 item 9): the open order
question is closed by an engine change. With functional roles a context
derives clauses such as `D(x) ∧ T(x,y) → C(x) ∨ R(x,y)` for a role `R` that
no body reads backwards (seen on probe `ord1`), so the invariant "a role atom
over `y` only in units" is false; the engine now ranks **every** atom over
`y` at the bottom (as the Lean model `engLt` does), so the end-to-end
theorems of section 4.14 hold for the engine's actual order. KM's
role-inclusion automaton builder is transcribed into Lean and proved to
accept **only** words of its role for every RBox, and **every** word with
every move complete when the unfolding order has a rank (section 4.16).
Probing the builder found a **wrong answer**: with told-equivalent roles
(`R ⊑ S`, `S ⊑ R`, `Trans(S)`, `P∘Q ⊑ R`, consumer `∃R.C`) the CB route
missed `A ⊑ D` (HermiT 1.4 misses it too; KM's `ht_full` finds it). Fixed:
the builder unfolds a class of told-equivalent roles together.

Seventh session (2026-11-28, section 4.17): KM's regularity check does
**not** give the rank that the builder's completeness needed: it admits
`a∘b ⊑ x`, `x ⊑ c`, `c∘d ⊑ y`, `y ⊑ a`, on which the CB route **missed
`A ⊑ D` silently** (probe `c8`). The engine now takes branch
`goal/el-algorithm`'s builder (representatives of equivalent roles, and
**fail closed** on every stack cut: the consumer is reported as dropped),
so preprocess.rs is identical on both branches. Proved: the builder is
complete whenever its flag is unset, for every RBox, with no rank or
regularity hypothesis (`km_rep_lang`), and one closure keeps the `__ria__`,
`__trans__` and `∀` markers true together, so dropping chains and
transitivity loses no answer for clause sets of those shapes
(`entails_all_iff`).

Eighth session (2026-11-28, section 4.18): **one SRIQ theorem end to
end**. For ALCHI axioms with role inclusions and inverse roles, number
restrictions in KM's normal form over simple roles, and an RBox with role
chains and transitivity (mirrored for inverse roles), encoded as KM does
(chains and transitivity dropped, `__ria__` families with KM's own
automaton, `__trans__` and `∀` marker families), one saturation of the
engine's run with its real order and the central strategy gives exactly
the DL answers for every pair `A`, `B`, for unsatisfiability and for
consistency (`km_sriq_enc_entails_iff`, `_unsat_iff`, `_consistent_iff`),
whenever the automaton builder's fail-closed flag is unset and every clause
of the clausification is of an admitted shape (`TrAdm`). A concrete
ontology with KM's automaton, inverses and a functional role meets every
hypothesis (`nv_sriq_entails`). Number restrictions now also take inverse
roles and complex fillers and left-hand sides (`FrontQG`,
`km_qg_rust_entails_iff`), also together with the RBox
(`FrontSRIQG`, `km_sriqg_enc_entails_iff`). No probe found a wrong answer.

Ninth session (2026-11-28, section 4.20): **the nominal ground context for
an ABox**. For a TBox without individuals, KM's `nominals` route keeps the
ABox as ground facts in one ground context; no ordinary context then ever
derives a ground atom, so r-Succ, r-Pred, Join and Nom never fire. Modelled
and proved: the ground context (Hyper at every individual, Succ into
successors of `f(o)`, Pred back, the offer of an individual's labels), the
model built from a closed state (a forest: one root per individual, the
unfoldings of `Completeness.lean` below), rule soundness, termination of the
combined saturation, and exact readouts from **one run**: the ontology with
its ABox is consistent iff the ground context lacks the empty clause, and
`A ⊑ B` holds with the ABox iff the ground context holds the empty clause or
the query context of `A` holds the empty clause or `→ B(x)`
(`km_ground_consistent_iff`, `km_ground_entailsA_iff`). With KM's ABox
encoding this runs from an ALCHI ontology with class and role assertions to
the published answers (`km_abox_run_consistent`, `km_abox_run_entails`).
Ten ABox probes agree with HermiT 1.4 and `ht_full`. Nominals in the TBox
(r-Succ, r-Pred, Join, Nom), equality in the ground context, and items 2–5
of the work plan are **not** done (section 6, item 8).

Tenth session (2026-11-28, sections 4.21, 4.22): **the engine's ABox
shortcuts are answer-preserving**, and **an RBox together with an ABox**.
For the source language of `FrontSRIQG` (ALCHI, number restrictions with
inverse roles and complex fillers, chains and transitivity) with class,
role, `SameIndividual` and `DifferentIndividuals` assertions: with any ABox,
`A ⊑ B` holds iff the ontology is inconsistent or the TBox alone entails it
(`sep_entails_iff`, disjoint unions of models); a positive source with a
positive ABox is consistent whenever the identity assertions have a class
map, so the router's skip publishes exactly the right classification
(`km_pos_abox_entails`); with one class-name assertion per individual the
ontology is consistent iff no asserted class's query context holds the
empty clause (`km_atomic_abox_consistent`); the ABox precheck's clashes are
real inconsistencies (`precheck_sound`). For chains and transitivity with
an ABox of class-name and role assertions, KM's marker encoding with the
ground context gives consistency and every subsumption from one run
(`km_sri_abox_run_consistent`, `km_sri_abox_run_entails`). Eleven probes
agree with HermiT and `ht_full`. TBox nominals (r-Succ, r-Pred, Join, Nom),
equality in the ground context and the composed SROIQ-minus-Self theorem
are still **not** done (section 6, item 9).

Eleventh session (2026-11-28, section 4.23): **nominals of negative
polarity, negative role assertions and `DifferentIndividuals`**. KM writes
`{o}` as the class name `__nom__o` with DL7 `→ __nom__o(o)` and DL8
`__nom__o(x) → x ≈ o`, and `¬R(a,b)` as the guard
`__nom__a(x) ∧ R(x,y) ∧ __nom__b(y) → ⊥`. When every nominal occurs only
negatively (`∃r.{o} ⊑ A`, `{o} ⊑ C`, `hasValue` on the left, `¬{o}` under
a universal, the guards), shrinking each `__nom__o` to its individual turns
any model of the clauses without DL8 into a model with the nominal
semantics, so the clauses without DL8 have exactly the nominal answers; a
copy construction gives distinct individuals distinct elements, so
`DifferentIndividuals` changes no answer either. In the engine DL8 then
only yields `o ≈ o` (dropped) and `a ≈ b → ⊥` never fires, so the
individual-free ground context of section 4.20 applies: consistency and
every subsumption between non-nominal class names are read off one run
(`km_nom_run_consistent`, `km_nom_run_entails`, `km_nomD_run_*`). Eighteen
probes agree with HermiT on the CB routes; **`ht_full` is wrong on two**
(a negative role assertion against an edge entailed by transitivity or a
chain: it reports consistent). Positive nominals (r-Succ, r-Pred, Join,
Nom), `SameIndividual` and number restrictions with an ABox are still not
done.

Twelfth session (2026-11-28, section 4.24): **negative role assertions
with chains and transitivity, DL8 with equality in the model, and
`SameIndividual`**. KM's guard for `¬t(a, b)` is exactly the marker
families' consumer shape, and preprocess.rs gives it an automaton family;
with that, a negative assertion over a chain target or a transitive role
sees every entailed edge, also through anonymous elements, and consistency
and every subsumption are read off one run (`km_nsri_run_consistent`,
`km_nsri_run_entails`; instance: `Trans(r)`, `r(a,b)`, `r(b,c)`, `¬r(a,c)`).
Over a clause language with equality atoms and individual terms, and with
every rule described by what its conclusion is made of, DL8 never yields a
kept clause and no equation is ever derived when nominals are negative
(`der_inv`, `der_drop`): the step that section 4.23 argued in words is now
a theorem. The engine's eager `SameIndividual` quotient (union-find,
renaming to representatives) is exact for every TBox language of section
4.21, and with an RBox it gives the answers from one run
(`km_same_run_consistent`, `km_same_run_entails`). Probes: eleven new ones
agree with HermiT on the CB routes; **`ht_full` is wrong on eight more**
(deep chain loops with a negative assertion, `SameIndividual` with
transitivity or a chain). Positive nominals are still **not** proved
(twelve probes agree with HermiT); see section 6, item 11.

Thirteenth session (2026-11-28, section 4.25): **`DifferentIndividuals`
with an RBox, the raw chain clauses, one statement over the union, and the
merging step for positive nominals**. The copy construction extends to
chains and transitivity (pulling roles back along a map keeps every
inclusion and chain), so `DifferentIndividuals` between distinct names
changes no answer of section 4.24's fragment, end to end
(`km_nsriD_run_consistent`, `km_nsriD_run_entails`). The raw chain and
transitivity clauses that preprocess.rs keeps in `nominals` mode are now
covered by a theorem: any closed state whose clauses are true in every
model that satisfies the RBox gives the exact readouts
(`groundP_consistent_iff`, `groundP_entailsA_iff`), and the raw clauses and
their firings on individuals are of that kind (`rawG_valid`). One source
semantics (TBox, number restrictions, RBox, ABox, nominals, negative
assertions, `DifferentIndividuals`) and the router's choice between the CB
TBox run and the `nominals` ground run give exact answers over the union
of the two fragments (`km_composed_consistent`, `km_composed_entails`).
For positive nominals, the model-theoretic half is proved: an ontology with
nominals of any polarity has exactly the answers of the clauses without DL8
over models in which every nominal name's elements have the same concepts
(`posnom_consistent_iff`, `posnom_entails_iff`; merging by filtration). The
engine-side half, building such a model from a closed state with r-Succ,
r-Pred and Join, is **still not done**. Six new probes agree with HermiT;
`ht_full` is wrong on one more (`dr2`).

Fourteenth session (2026-11-28, section 4.26): **positive nominals need
only equal labels, and the composed statement takes `SameIndividual` and
the positive-ABox shortcut**. For the axiom shapes of KM's normal form
(Boolean bodies with positive or `∀R.C` heads, `∃R.C` bodies with positive
heads, role inclusions), merging the elements of each nominal name is
exact as soon as they agree on concept **names** (`posnomS_consistent_iff`,
`posnomS_entails_iff`); `PosNomMerge` needed agreement on every concept.
That is the form of the property a model built from an engine state can
give (labels), and the `nom1` countermodel still violates it. The composed
theorem now covers `SameIndividual` (renaming to representatives, with
nominal individuals as their own representatives) and the positive-ABox
shortcut as a third route (`km_composedI_consistent`,
`km_composedI_entails`). The engine-side model construction for positive
nominals (r-Succ, r-Pred, Join, the `f(x) ≈ o` crossing and rewrite) is
**still not done**; reading the engine fixed what it has to model (section
4.26). Ten new probes agree with HermiT; two are refused by the `nominals`
route (`positive EL ABox consistency certificate declined`), none is wrong.

Fifteenth session (2026-11-28, section 4.27): **the forest built from a
closed ground state is name-uniform as soon as its candidate models agree
with the ground context at the nominals, and that gives exact readouts for
positive nominals; the identity cases that the composed statement excluded
are covered**. In the forest a child's concept names are its parent's view
of `f_i(x)`, so name-uniformity reduces to one condition (`SyncOK`):
wherever a candidate model puts an element into `{o}` (at a root, at a
root's successor, or at a successor of an ordinary node), its names are the
ground context's names of `o`. Under that condition a closed ground state
without the empty clause has a name-uniform model (`ground_complete_uni`),
and for KM's shallow normal form the source with positive nominals is
consistent iff the ground context has no empty clause
(`posnom_ground_consistent_iff`, also for one saturated run:
`gsat_consistentU_iff`); subsumption is read as inconsistency with a fresh
witness `(A ⊓ ¬B)(q)` (`posnom_ground_entails_iff`). The condition is a
hypothesis: a proof that the engine's Eq on `f(x) ≈ o`, r-Succ, r-Pred and
Join establish it is **not** done, and without equality in the ground
context it can fail on a closed state (`nv_sync_fails`, the pattern of
`ClassAssertion({o}, a)`). New: a collapsed `DifferentIndividuals` pair is
inconsistent (KM's empty clause is exact), several nominal individuals in
one `SameIndividual` class have the answers of the source in which the
merged nominal names are equated with the representative's
(`fconsistentN_iff`, `fentailsN_iff`), and the engine's `⊤ ⊑ {o}` step adds
only entailed equalities (`forced_singleton`, `singleton_consistent_iff`).
Eight new probes agree with HermiT on both routes.

Sixteenth session (2026-11-28, section 4.28): **`SyncOK` is the wrong
target; the engine's rules give redirection.** The context clause language
is extended by individual terms (`B(o)`, `r(x, o)`, `r(o, x)`,
`f_i(x) ≈ o`), with Pred of DL8 and the Eq rewrite of `f_i(x)` to `o`
(`SyncEq`). Proved: under closure under these rules and agreement of the
extended clauses with the ground context's model, the valuation that reads
every successor placed in `{o}` **at `o`** satisfies every clause of the
context (`redir_sat`). Counterexample: a context closed under the same
rules, with a candidate model and an agreeing extended valuation, in which
the successor in `{o}` has a name that `o` lacks (`nv_sync_not_derivable`:
`→ B(f) ∨ C(f)`, the context picks `B(f)`, the ground context picks
`C(o)`). So no proof of `SyncOK` from the engine's rules exists; the
completeness proof must build the model by redirecting successors to
individuals, which is not done. The agreement itself reduces to the
ground context holding the residues of realised contexts
(`agree_of_residue`), which is what r-Succ and r-Pred must give; that step
is not done either. Eight new probes (`sync_probes/sy1`–`sy8`, among them
`A ⊑ ∃r.({o} ⊓ (B ⊔ C))` with `C(o)`, where `A ⊑ ∃r.C` holds only because
the successor is `o`) agree with HermiT on both routes.

Seventeenth session (2026-11-28, section 4.29): **the redirected model is
built and proved a model.** Over an abstract realisation (elements with
extended valuations, redirections and children, plus the ground model),
the interpretation that makes every successor placed in `{o}` the
individual `o` is a model of KM's normal-form clauses without number
restrictions, with `{o}` denoting exactly `o` (`redirect_model`); no
name-uniformity is used. Its local obligations are reduced to the
engine's closure: the instances at an element follow from a closed context
with a `Good` model and Eq on `f(x) ≈ o` (`loc_of_closed`), the instances at
an individual with the element as neighbour from closure under r-Succ,
ground Hyper and r-Pred (`inv_of_closed`), and the instances with an
individual as neighbour from Hyper with `z ↦ o` (`locO_of_closed`). Still
assumed: that every element reads ground atoms as the ground model does,
with supports (the paper's global choice of ground atoms, plan step R2), and
that the engine's r-Succ/r-Pred reach the stated closure; so the readouts
for positive nominals are not yet unconditional. Eight new probes
(`redirect_probes/rd1`–`rd8`: inverse universals at nominals, ground facts
read by senders, two senders, a ground successor in a nominal) agree with
HermiT on both routes.

Eighteenth session (2026-11-28, section 4.30): **ground agreement down a
tree, and the inverse obligation from the separate rules.** Following the
paper (its condition L4: every element below the query element takes the
query element's ground atoms as given), ground atoms `B(o)` are treated as
interface atoms of every successor, like its `x`- and `y`-atoms. With Pred
pushing ground heads up and copying ground body atoms verbatim, a child's
candidate model over the interface read in its parent satisfies the child's
clauses and reads every ground atom as the parent does (`ground_step`); by
induction every element of a tree whose root reads the ground model `G`
does too (`ground_forest`), which is `RealOK.gnd` together with the
satisfaction hypothesis of `loc_of_closed` and `inv_of_closed`. Ground atoms
need no supports below the root: an offered hypothesis `B(o) → B(o)` is
enough for the individual-neighbour instances (`locOG_of_closed`). The
composite closure `InvCl` follows from r-Succ with condition (*), Hyper in
the ground context and r-Pred stated separately, and (*) holds for every
support of an element that is not merged with an individual (`star_of_supp`,
`inv_of_rules`). Still assumed: the root side (the ground context's own
clauses true in `G`; the paper copies them into the query context by r-Pred
with `n = 0`, KM only those over individuals the query context announced),
the supports of non-ground interface atoms below the root (the `deliver`
step over extended atoms), the order condition that interface atoms lie
lowest, and ground premises in the ground context's Hyper. Twelve probes
(`ground_probes/g1`–`g12`: labels of `o` that hold only under a query's
hypothesis, read by a sibling, a successor of `o`, a merged element, through
a role inclusion and a chain; a cross-individual ground disjunction with one
individual announced) agree with HermiT on both routes; no input was found
on which KM's announcement guard or demand-gated offers change an answer.

Nineteenth session (2026-11-28, section 4.31): **the root side of ground
agreement.** KM sends a ground clause of the ground context only to a
context that announced all its individuals and that itself offered every
body atom of the clause. Under the R2 order (comparable ground atoms share
individuals) and closure of the ground clauses under Join, the receiver's
model then extends to a model of all ground clauses that agrees with it on
the announced individuals (`root_ground`), provided every announced ground
atom that the receiver makes true and that some ground clause has in its
body was offered by the receiver (`PushOK`). Replacing the root's ground
atoms by that model keeps the root good (`rootV_good`), and then every
element of the tree reads it (`root_forest`). `PushOK` is necessary
(`nv_push_needed`); twenty probes aimed at a receiver that holds a merge
hypothesis atom only another context offered agree with HermiT. A finding
for the order condition: KM's successor interface includes `r(x, o)` and
`r(o, x)` (they go up by Pred and lie below labels of larger individuals in
calc.rs), so the Lean interface needs Skolem–individual role atoms, which the
extended language does not have yet.

Twentieth session (2026-11-28, section 4.32): **an end-to-end model for
positive nominals without `SyncOK`.** The language now has the parent's view
`r(f(x), o)` of a successor's `r(x, o)`; with it KM's successor interface is a
lower set of every order that puts atoms over Skolem terms on top, as calc.rs
does, so ground agreement down the tree holds for KM's order. The supports
that the children need follow from Succ's covering clauses or r-Succ
hypotheses (`deliverG`). Every obligation of the redirected model follows
from the tree and closure conditions over the extended atoms, and one
theorem (`posnom_model`) goes from such a tree to a model in which `{o}`
denotes exactly `o` and the query element has the query concept. What it
still assumes is listed in section 4.32: that the engine's final state meets
those closure conditions (including `PushOK`; not derived from engine.rs),
no element merged with an individual, no merging of individuals, and no
number restrictions. Fourteen more probes agree with HermiT.

Twenty-fifth session (2026-11-28, section 4.39): **one statement for every
CB route.** The router now sends a source whose assertions are nominal
axioms and whose individuals are all nominals to the positive route, so one
theorem covers the TBox run, the positive-ABox shortcut, the ground run and
the positive route (SROIQ without Self and without number restrictions under
nominals), each under its own hypotheses. Two of the positive route's
hypotheses were reduced: the obligation that resolved ground atoms have
supports follows from KM's r-Pred by an induction over the ground supports'
bodies, and KM's readout convention follows from one condition on the query
context's rank. The bundle of run-state conditions was also shown satisfiable
over KM's real clause types. Eight new probes agree with HermiT.

Twenty-sixth session (2026-11-28, section 4.40): **Self, reflexive and
irreflexive roles.** KM writes `∃R.Self` as the loop atom `R(x, x)`; the
clause language of the proof has no such atom, and needs none: a clause set
with loop atoms has exactly the answers of the loop-free clause set that
names each loop by a fresh concept symbol and adds every instance of every
clause with some neighbour variables sent to `x` (what the engine's Hyper
with `z ↦ x` derives). With that, ALCHI with Self axioms, reflexive and
irreflexive roles (named and inverse) is end to end (`km_self_entails_iff`
and the unsatisfiability and consistency versions), and so is any clause set
with equality whose counted roles carry no loops (`km_selfE_entails_iff`).
Number restrictions on a role that has loops (the `x ≈ y` trigger), Self
through the SRIQ marker encoding, the router, number restrictions with
nominals and true equality literals are **not** done. Twenty new probes
(Self, reflexive, irreflexive, with functional and inverse-functional roles,
nominals, a chain over Self roles) and six data-property probes agree with
HermiT; seven more with Self on a non-simple role are refused by KM as
invalid OWL 2 DL, correctly. None is wrong.

Twenty-seventh session (2026-11-29, section 4.41): **Self through the SRIQ
encoding and in the router; the engine's Hyper on loop atoms; value
singletons.** SRIQ (number restrictions with inverse roles and complex
fillers, role chains, transitivity, KM's marker encoding) with Self,
reflexive and irreflexive axioms on simple roles is end to end
(`km_sriqgx_entails_iff`, unsatisfiability and consistency): with no number
restrictions there is no side condition (`km_srix_*`), and with number
restrictions none either when every Self axiom is negative
(`km_sriqgx_neg_*`); positive Self together with number restrictions needs
the clause-level loop-role condition (no counted role has loops). The
router now takes Self axioms: without individuals they go to the Self run,
with individuals the router declines (no theorem covers Self with an ABox or
nominals), and one statement covers the five routes it does not decline
(`km_composedX_entails`, `_consistent`). The step from KM's run on clauses
with loop atoms to a run on the loop-free set is now proved for the Hyper
rule: every engine instance with `z ↦ x` is, atom for atom, a model instance
of a loop-free instance clause and back (`HyperSelf`). KM's value singleton
clause, which no guarded theorem admits, is a nominal: `v(x) → N_v(x)` under
the nominal semantics has the same answers and the shape of the positive
route (`DataSing`). Number restrictions on loop roles (`x ≈ z`), number
restrictions with nominals (H5), true equality literals (H3) and ground
Hyper with Skolem terms are **not** done. Seventeen new probes (Self through
chains, sub-roles, transitivity and inverses; Self in an ABox; value
singletons; number restrictions with nominals) agree with HermiT.

Twenty-eighth session (2026-11-29, section 4.42): **the loop-role condition
from the source.** The clause-level hypothesis `LoopOK` of the SRIQ theorem
with Self is now derived from a condition on the ontology: some set of roles
contains every role of a positive Self axiom (`A ⊑ ∃R.Self`,
`Reflexive(R)`), is closed upward under the told role inclusions and under
inverses, and contains no counted role (`≤ n R.C`, `≥ n R.C ⊑ A`,
`Functional(R)`). In OWL terms: no counted role is a told super-role of a
Self role or of its inverse. Under it the SRIQ theorem with Self holds end to
end (`km_sriqgx_src_entails_iff`, unsatisfiability, consistency) and so does
the router's Self route (`km_composedXL_entails`, `_consistent`), with
witnesses that meet every hypothesis (a reflexive role next to a functional
one). Reading the frontend settles the value-singleton question: KM's CB
route neither encodes a kept singleton as a nominal nor declines it; it
keeps `v(z₁) ∧ v(z₂) → z₁ ≈ z₂` as an ordinary clause, which no
completeness theorem here admits (section 4.42). Number restrictions on a
role that has loops (`x ≈ z`), number restrictions with nominals (H5), true
equality literals (H3), Self with individuals and the two run-level steps of
`HyperSelf` are **not** done. Seven new probes (counted super-roles of Self
and reflexive roles, inverse-functional Self roles, a chain over a
functional Self role, `≥ 2` with a loop, Self with an ABox) agree with
HermiT on the default, `nominals`, `ht_full` and plain CB routes.

Twenty-ninth session (2026-11-29, section 4.43): **a lost answer from
value singletons, fixed by declining.** A data value whose range
memberships KM cannot decide keeps the clause `v(y₀) ∧ v(y₁) → y₀ ≈ y₁`;
the CB route matched it within one context only and published a
consistent taxonomy without `A ⊑ ⊥` (probe `s29_probes/v2`). The CB clause
reader now drops every clause with an unguarded neighbour variable, so such
an input is published with `DROPPED ≥ 1`; the frontend elides the
singletons of decided values on every input (not only with data
assertions), so data-valued TBoxes stay on the route. Lean (`DataSingRoute`):
the reader's check is exactly the guard of the equality theorems, and the
route's answers are exact for every clause set it accepts.

Thirtieth session (2026-11-29, sections 4.44, 4.45): **Self with an ABox;
the run-level steps of the loop elimination.** ALCHI with Self axioms
(positive, negative, reflexive, irreflexive, named or inverse roles) and an
ABox of class and role assertions, `r(a, a)` among them, is end to end on
KM's ground route (`km_aboxX_run_consistent`, `km_aboxX_run_entails`), and
the router no longer declines such sources when they have no RBox, number
restrictions, nominals, negative or identity assertions
(`km_composedXA_entails`, `_consistent`). The new model construction gives
every individual its own element before the two copies are made, so
individuals stay single and `r(a, a)` is the loop read off the loop symbol.
For the loop elimination of the TBox, the inference step of the invariant
"no loop on a counted role is ever derived" is proved for Hyper, and Pred,
Succ, the offer and Eq act on loop atoms as on the renamed concept atom
(`HyperSelfRun`); one difference turned up: KM rewrites one position of a
loop `R(l, l)` at a time, so it reaches the renamed conclusion one rewrite
later. Number restrictions on roles with loops (item 2 of the language plan)
are **not** done: a probe (`s30_probes/l8`) shows that adding the `x ≈ z`
instances to the loop elimination is not enough (the merged successor's
other roles must become loops), so the change belongs in the equality model
construction, as planned. Number restrictions with nominals (H5) and true
equality literals (H3) are not done either. Twelve new probes agree with
HermiT.

Thirty-first session (2026-11-29, sections 4.46, 4.47): **number
restrictions on roles with loops; Self with an ABox and an RBox.** The
loop-role condition is gone: SRIQ with Self, reflexive and irreflexive
axioms on simple roles and number restrictions on any simple role, the
roles of the Self axioms included, is end to end
(`km_sriqgxq_entails_iff`, unsatisfiability, consistency) and in the router
(`km_composedXQ_entails`, `_consistent`). The proof does **not** follow the
plan of item 29 (changing `EqGlobal` so that a successor can be merged into
its node); it names the equation `x ≈ z` of an instance by a fresh **merge
role** `E(x, z)` with congruence clauses (`B(z)` and `R(x, z)` move to `x`,
`E` is symmetric and functional) and proves, by a model construction that
treats every `E`-neighbour as the element itself, that the new clause set
has the same answers (`FrontSelfQ`). The equality theorems then apply
unchanged. The price: the theorem is about the Lean engine model's run on
the clause set with the merge role, and KM's engine does not build that
set; KM rewrites with `f(x) ≈ x` instead (section 4.46). No run-level
bridge between the two is proved. Self with an ABox now also takes an RBox
(role inclusions, inverses, chains, transitivity, KM's marker encoding) on
the ground route (`km_sriX_abox_run_consistent`, `_entails`) and in the
router (`km_composedXR_*`). Number restrictions with nominals (H5), true
equality literals (H3), Self with nominals, identity assertions or number
restrictions together with individuals, and the whole-run induction over
loop atoms are **not** done. Nineteen new probes (`s31_probes/q1`–`q12`:
Self with functional, inverse-functional and `≤ n` restrictions on the same
role; `r1`–`r7`: Self with an RBox and an ABox) agree with HermiT on every
route that answers.

Thirty-second session (2026-11-29, section 4.48): **the run-level steps for
loop atoms, as a whole run.** KM's one-position rewrite of a loop
(`R(l, l)` to `R(r, l)` to `R(r, r)`) is proved to be completed in every
state closed under KM's Eq, with KM's own literal order transcribed from
calc.rs (`LoopRw.full_rw`); a probe-sized state shows that the intermediate
atom need not be maximal, so KM derives the rewrite of **every** atom over
`l`, not the one-atom rewrite `EqPred.supR` (`nv_not_supR`). The local
model with equality (`EqPred.pred_model`) now accepts either conclusion,
so the renamed KM state satisfies the predicate part of `EqPred.Closed`
(`LoopRw.km_closed_supR`). The induction over a whole run on loop atoms is
done (`LoopRun.der_inv`): for every derivation by KM's rules, in any order,
no foreign loop and no equation with `x` ever appears, so every Hyper
inference of the run is the model's Hyper on the loop-free instances
(`der_hyper_elimSE`). Item 1 of the work list (KM's own run for number
restrictions on roles with loops) is **not** done: section 6, item 31 says
why the `EqGlobal` change does not fit in a session and which engine change
would make the existing merge-role theorems apply to KM directly. Number
restrictions with nominals (H5) and true equality literals (H3) are not
done. Eight new probes (`s32_probes/m1`–`m8`, a successor merged into its
predecessor that carries a loop) agree with HermiT on every route; no
engine change.

Thirty-third session (2026-11-29, section 4.49): **an engine change makes
the merge-role theorems apply to KM's own clause set.** When a counted role
has loops (no loop-role set meets `LoopOK`), the CB engine now runs on
Lean's `elimQ` of KM's clauses (`engine/src/selfq.rs`), built exactly as the
Lean definition (a `decide` check on the 27 probes where it applies); every
other input reaches the engine byte-identically. Proved: KM's choice
between the two forms is exact on both branches (`km_selfRoute_*`); the
hypothesis `hcomp` of the renamed-state theorem is gone, and the renamed KM
state meets every field of `EqPred.Closed` (Eq into predicates, equations
and inequations, Factor) for `EqRust`'s rank (`km_closed_rlr`). All 100
Self probes and seven new blow-up probes agree with HermiT; no corpus
ontology triggers the pass, and the 64 corpus ontologies run give identical
output. Number restrictions with nominals (H5), true equality literals
(H3), ground-context Hyper with Skolem terms and Self with nominals,
identity or negative assertions are not done.

Thirty-fourth session (2026-11-29, section 4.50): **number restrictions
with individuals, first part: at-least restrictions with an ABox.** No
theorem covered number restrictions together with individuals, because the
Lean ground context has no equality. For at-least restrictions none is
needed: when no clause has a head equation, KM's Skolem inequation clauses
`Q(x) ∧ f_i(x) ≈ f_j(x) → ⊥` can be dropped without changing consistency or
any subsumption, with or without ground facts (a copy model in which the
values of different Skolem functions never meet). The engine now drops them
on the `nominals` route exactly under that condition (`engine/src/ineqdrop.rs`),
and ALCHI with at-least restrictions (inverse roles, complex fillers) and an
ABox of class and role assertions is end to end on KM's ground run
(`km_atl_abox_run_consistent`, `_entails`) and in the router
(`km_composedXN_*`). At-most restrictions, functionality and at-least
restrictions on the left with individuals, and every number restriction
with TBox nominals (the rest of H5), true equality literals (H3), Self with
nominals and the other open items are **not** done. Fourteen new probes
agree with HermiT; over all 398 probe files the pass applies only to
those fourteen's admitted cases and leaves every other input unchanged. The 8 failing data-property integration tests were
traced to commit 2703625f of this branch (section 4.50, "Tests").

Thirty-fifth session (2026-11-29, sections 4.51, 4.52): **the data-property
regression fixed, and at-least restrictions with negative nominals.** The
frontend now writes, next to the singleton clause of a fully decided value
(and of the `--data-properties` probe value), the guarded *local*
singletons `p(x,y₀) ∧ q(x,y₁) ∧ v(y₀) ∧ v(y₁) → y₀ ≈ y₁` for every pair of
data roles, and the CB reader uses them in place of the unguarded singleton
clause; all 62 tests of the six data-property test files pass. Proved
(`DataSingLocal`): for fully decided values the local singletons give the
OWL answers for every axiom list (counting and disjoint data properties
included, where the elision theorem needed a gate), and for the fresh
probe value they give the answers of its singleton clause at every query
element; the local singletons pass the reader, so the end-to-end theorems
cover the clause set the engine runs on. The nominal encoding of
`DataSing` was not used: `cb_plain1` refuses nominals and the HT bridge
reads the singleton clause itself. Found: the engine's Hyper misses one of
the two assignments of an asymmetric two-neighbour body (`p(x,y₀) ∧
q(x,y₁)`), so both orders are written. At-least restrictions with an ABox
and nominals of negative polarity are end to end on the ground run
(`AtLeastNomNeg`, engine: `ineqdrop` leaves out inert DL8 clauses). H5
proper (at-most, functionality, left-hand at-least with individuals, TBox
nominals of positive polarity), H3, Self with nominals and the other open
items are **not** done.

Thirty-sixth session (2026-11-29, sections 4.53, 4.54): **at-least
restrictions with an RBox, and a wrong answer of the DL8 check fixed.**
At-least restrictions with an RBox of role inclusions, chains and
transitivity (KM's marker encoding) and an ABox of class-name and role
assertions are end to end on KM's ground run with the inequation pass
(`km_atlS_abox_run_consistent`, `_entails`) and in the router
(`km_composedXS_*`). Probing the DL8 check of the previous session found a
**silent wrong answer**: it let KM's fact `→ __nom__o(a)` (the class
assertion `{o}(a)`) through, so DL8 was left out and `s36_probes/p1`
(inconsistent) was answered "consistent" on the default and `nominals`
routes. The check is now a Lean-proved clause-level condition
(`NomShrink`: a model of the clauses without DL8 shrinks to one with DL8
when every head occurrence of a nominal name is DL7 at its own individual
or one of KM's definer shapes for hasValue and conjunction on the left),
which fixes `p1` and also admits `∃r.{o} ⊑ C` and `C ⊓ {o} ⊑ …` with
at-least restrictions (`km_pin_run_*`). Over all 428 probe files the
`nominals` route gives byte-identical output with and without the change
except `p1`. H5 proper (at-most, functionality, left-hand at-least with
individuals, positive TBox nominals), H3, the link of the two-sorted data
model to the clause stream and the open Self items are **not** done.

Thirty-seventh session (2026-11-30, section 4.55): **complex class
assertions with an RBox.** Class assertions of complex concepts (KM's
asserted-concept definers) together with an RBox of role inclusions, chains
and transitivity, at-least restrictions and role assertions are end to end
on KM's ground run (`km_atlSC_abox_run_consistent`, `_entails`; the
class-name theorems of sections 4.22 and 4.53 are the special case,
`kmSGA_atomic`) and in the router (`km_composedXSC_*`), with a concrete
inconsistent instance that needs the transitivity (`nv_atlSC_bot`). Ten new
probes agree with HermiT on the CB routes; one of them exposed a **silent
wrong answer of the hypertableau route `ht_full`** (not the CB route):
`Trans(t)`, `t(a,b)`, `t(b,c)`, `(¬C)(c)`, `(∀t.C)(a)` is answered
"consistent" (`s37_probes/k10`), recorded, not fixed (section 4.55).
Complement definers of nominals, H5 proper, H3 and the Self items remain
open.

Thirty-eighth session (2026-11-30, section 4.56, route A): H5 steps 1–2
with **one encoding per KM atom**. The per-context model with equality now
reads atoms through a canonical encoding (`EqPredC.pred_modelC`), Eq
re-encodes the rewritten atom at KM's level, and KM's ground state closed
under Eq, Factor and Hyper at the individuals has the merged model with
every ontology clause true at every individual (`km_geq_hyper`, non-vacuity
`nv_km_geq_hyper`). Step 3 in part: the trees of ordinary contexts with
equality below every unmerged `f_k(o)`, started from KM's successor context
with the interface read off the ground model, have the per-node facts
(`ground_tree_facts`, non-vacuity `nv_ground_tree`), and the joined
interpretation is a model of the ontology with the state's facts
(`km_eq_model`, non-vacuity `nv_km_eq_model`; new engine-state hypothesis
`KLocal`). Merges of a successor into its predecessor individual are covered
by the same construction. Rule soundness, the engine's run, the readout and
individual merges remain (step 5).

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
  default). The default polarity pass for complement definers is proved in
  this model and composed with KM's run (`CBAlg/Polarity.lean`, section
  4.9).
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

Since 2026-11-28 the theorem is stated for `ClosedG` (`CBAlg/Basic.lean`),
which replaces the Succ condition by `SuccCov`: the current successor holds a
clause `d` that *covers* the maximal atom `a` of `c` (`Covers`): `d`'s body
atoms are forced at the parent by clauses whose literals lie in `c` (apart
from the resolved atom; `a` excluded), `d`'s other head atoms map into `c`'s
other head atoms, and `down a` is maximal in `d`. `supp_of_covers` shows that
the child then supports `down a` whenever `c` produces `a`; `deliver` uses it.
`Closed.toG` (via `covers_of_hyp`) recovers the old statement
(`completeness_hyp`).

`completeness0` (`CBAlg/NoOffer.lean`): the same conclusion from the
closure conditions without the label offer (`Closed0`), for ontologies
without backward role atoms (`OClause.NoInn`) and states whose clause heads
never hold `R(f(x),x)` or `R(x,y)` (`NoOfferShape`); stated for `Closed0G`
(generalised Succ), with `completeness0_hyp` for `Closed0`.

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

### 4.8 Covering clauses and the engine's Succ departures (`CBAlg/Basic.lean`, `CBAlg/Deviations.lean`)

* `covers_of_hyp`: a subsumed hypothesis `down a → down a` covers (the model's
  own Succ).
* `covers_unit` (**trigger skip**): a unit `→ down a` in the successor covers
  `a`, for every clause `c` of the predecessor.
* `covers_partner` (**class-hypothesis dropping**): if the successor holds
  (modulo subsumption) `down p → down a` and the predecessor has a clause `e`
  with `p` maximal whose body lies in `c`'s body and whose other head atoms
  lie in `c`'s head without `a`, then the hypothesis for `p` alone covers
  `a`.
* `covers_pred` (**unpushed reachability concepts**): a function-free
  successor clause `d` whose Pred image (with premises `prem`) lies in `c`,
  with `down a` maximal in `d` and no premise holding `a` besides its
  resolved atom, covers `a`.
* `state_unsat_iff`, `state_entails_iff`, `state_consistent_iff`: for *any*
  context structure (no procedure assumed) whose root clauses are sound
  (`Valid`), that is `ClosedG` and meets `Shape` when the root is free of the
  empty clause, the three readouts are exact. This is the interface a
  refinement proof of the Rust engine has to meet.

### 4.9 The polarity pass (`CBAlg/Polarity.lean`)

`polGate`, `polStep`, `polRun` restate `polarity_definers`
(frontend/normalise.rs) over `OClause`: for a candidate `(Q, A)` with both
the definition clause `Q(x) ∧ A(x) → ⊥` and the excluded middle
`→ Q(x) ∨ A(x)` present, `Q ≠ A`, and every clause whose body mentions `Q`
being the definition or a complement constraint `N(x) ∧ Q(x) → ⊥`
(`N ∉ {Q, A}`), rewrite each constraint to `N(x) → A(x)` and drop the
excluded middles.

* `pol_model_fwd`: a model of the input is a model of the output;
  `pol_model_bwd`: a model of the output becomes one of the input when `Q`
  is read as `¬A` (`compl`).
* `polRun_entails`, `polRun_unsat`, `polRun_consistent`: the questions are
  unchanged for names that are not a candidate's `Q`; `polRun_guarded`.
* `km_alchi_pol_entails_iff`, `km_alchi_pol_unsat_iff`,
  `km_alchi_pol_consistent_iff`: the end-to-end theorems of section 4.7 for
  KM's run on the clauses after the pass, for any candidate list whose
  definers are not class names.

### 4.10 Equality: soundness, termination, and the order gap (`CBAlg/Equality.lean`)

Added 2026-11-28 (Step 2, partial). In the Self-free, nominal-free fragment
every equality literal of a context clause relates two neighbour terms (`y`
and the `f_i(x)`): `≤ n R.C` and functionality give heads `z_j ≈ z_k` over
neighbour variables, `≥ n R.C` gives heads `f_i(x) ≉ f_j(x)`, and no
neighbour variable is instantiated with `x` without `R(x,x)` atoms. The atom
type `EA` adds `e s t` (`s ≈ t` for neighbour terms) to the predicate atoms;
a context clause keeps its body and its head inequalities in the negative
part. Proved:

* `holdsE_rwA`: rewriting a term by a true equation preserves every atom;
* rule soundness for any core: Eq into a head literal (`supPos_valid`), Eq
  into a head inequality (`supNeg_valid`), Factor (`factor_valid`), Ineq
  (`ineq_valid`), Hyper with equality and inequality heads (`hyperE_valid`,
  over `OClauseE` and `ModelE`, equality read as identity);
* `iterate_fixed`: any inflationary round over finitely many contexts and a
  finite clause space reaches a fixed point within (contexts) × (clauses)
  rounds; `EA` is finite (`Fintype` instance), so saturation with the
  equality rules terminates.

**Not proved: completeness with equality.** The published calculus
(Bate et al. 2016; Tena Cucala et al., arXiv:1805.01396, section 2) orders
literals by the multiset extension of the term order, reading `s ≈ t` as
`{s, t}` and `s ≉ t` as `{s, s, t, t}`, so a head inequality `s ≉ u` lies
above every head equation `s ≈ t` with the same larger side. Its completeness
proof (the Bachmair-Ganzinger rewrite-system model) relies on that. The
engine's order (calc.rs `lteq`, ported from Sequoia's Scala) compares
equations and inequations lexicographically on `(s, t)`, the inequation just
above the equation on the same pair: `s ≉ u` lies *below* `s ≈ t` when
`u < t`. So the engine's order is not a context order of the paper and the
published completeness proof does not apply. Concretely, with terms
`y < f1 < … < f5` and normal forms making `f1 = f5` and `f2 = f3 = f4`, the
clause set `{→ s ≉ f1 ∨ s ≈ f2,  → s ≉ f1 ∨ s ≈ f4,  → s ≈ f2 ∨ s ≈ f5}`
(for one larger term `s`) is closed under the engine's Eq and Factor but not
under the paper's: the paper requires Eq of `s ≈ f5` into `s ≉ f1` (the
paper's maximal literal of the first clause), giving `→ s ≈ f2` once the
lower layer's `f5 ≈ f1` is applied; the engine
only rewrites the first clause's maximal literal `s ≈ f2`. The set is
satisfiable (`s = f2`), but the model is not the one the paper's construction
picks from the engine's closed set (`s = f1`, which violates the first
clause), so a different model construction is needed.

What is known about the engine's order:

* At the level of one rewrite layer (all clauses whose maximal term is the
  same `s`, terms below already decided), satisfiability reduces to a simple
  condition: with `τ` the value given to `s` (a normal form below `s`, or
  `s` itself), a clause is violated exactly when `τ` is none of its positive
  values and every inequation in it names `τ`. A random search over about
  130,000 such layer problems (up to six terms, up to nine clauses of up to
  four literals, closed under the engine's Eq and Factor) and 100,000 small
  clause sets over several layers found **no** closed, empty-clause-free set
  without a model (`$HOME/tmp/cb-algorithm/eqsim/`). Every simple rule for
  choosing `τ` from the closed set failed on some instance, so the model has
  to depend on the inequations; no proof has been found.
* Differential test against KM's hypertableau route `ht_full` (section 8).

**Engine change (2026-11-28, second session).** `lteq` now orders
equations and inequations as the paper does: with the same larger side,
every inequation lies above every equation, and within one kind the order is
by the smaller side (calc.rs, unit test
`equation_order_tests::inequation_above_equations_with_the_same_larger_side`).
The paper's construction then applies. Its equational step is proved in
`CBAlg/EqLayer.lean`: `layer_choice` shows that for residues closed under
the engine's Eq and Factor, with every positive occurrence below every
negative one, some value of `s` (a lower normal form or a new value) makes
every residue true. The choice is the value of the maximal equation of the
pure-positive residue with the least maximum; a violated residue with the
least maximum yields, by Eq with that residue, a smaller violated residue.
`CBAlg/EqFlat.lean` builds on it the rewrite-system model of a whole set of
flat equational clauses (`flat_model`): ground clauses of equations and
inequations between constants, closed under the engine's Eq into equations
(`supP`), Eq into inequations with Ineq (`supN`) and Factor (`fact`) modulo
subsumption, without the empty clause, have a model given by an idempotent,
rank-decreasing normal-form map. The proof goes up the term order; at each
term the residues of the active clauses are closed (`resSet_closed`, the
bridge from the clause-level rules to `layer_choice`), and the chosen value
keeps every earlier clause true. This is the equational core of the
per-context model.

**Per-context model with predicate atoms (2026-11-28, third session,
`CBAlg/EqPred.lean`).** `pred_model` is the whole per-context model. A
context clause is ground over the terms `y < x < f_1(x) < …` (the engine's
term ids); every engine atom has one rewritable term (`B(t)`, `R(x,t)`,
`R(t,x)`, and `B(x)` with the term `x`), so a predicate atom is a symbol and
a term (`MA.p`), an equality atom a pair of terms (`MA.e`). The literal
order (`OrdOK`) is the engine's `lteq` since 171324c2: term-major, and for
one term `s`: equations < inequations < predicate atoms over `s`.
Hypotheses: `S` is closed modulo subsumption under the engine's Eq into
equations, inequations and predicate atoms (`supR`, engine.rs
`eq_from_equation` with a predicate target) and Factor, on rank-maximal
literals of the premises (implied by maximality in the engine's partial
order for any linear extension); negative predicate atoms lie in the
interface (terms of rank below `k₀`; bodies of successor contexts are
function-free); the interface values `J₀` (given by the parent) satisfy
every clause over the interface. Conclusion: a normal-form map `nf`
(idempotent, rank-decreasing, the identity on the interface) and a predicate
valuation `J` read at normal forms (equal to `J₀` on the interface) satisfy
every clause, and every true predicate atom over an irreducible
non-interface term has a productive clause (`Supp`: rank-strict maximum,
true body, other head atoms false), which is what Hyper needs. Proof: up the
term order; at each term `s` the equational layer is `EqFlat.step` on the
clauses whose predicate atoms lie below `s` and are false (`flatSet`;
`EqFlat` now takes the closure only at the current term, `ClosedAt`, and
`step` returns the productive clause of a reduced term, from a strengthened
`EqLayer.layer_choice`); the predicate atoms over an irreducible `s` come
from the candidate model (`ItrueOver`); over a reducible `s` they are copied
from its normal form, and a false clause is refuted by Eq with the
productive clause of `s` (induction on the number of atoms over `s`).
Non-vacuity: `nv_pred_model` (clauses `→ f ≈ y`, `→ B(f)`, `→ B(y)`; the
model sends `f` to `y` and makes `B(y)` true).

**Global model with merged successors (third session,
`CBAlg/EqGlobal.lean`).** A context structure with equality (`CS`: clause
sets over `MA`, successor map, cores) closed under Hyper with ontology
clauses with equality heads and head inequations (`OClauseE`), Eq/Factor
(`EqPred.Closed`), Succ, the predecessor-label offer, Pred and the core
rules (`ClosedE`; maximality is rank-maximality of a head atom over the
other head atoms and head inequations, `PMax`, implied by maximality in the
engine's order), with the shape conditions `ShapeE` (engine order per
context, root without the empty clause, without body predicate atoms and
without `y`, bodies and cores of successors over the interface, equality
atoms between neighbour terms with the larger side first, no `R(x,x)`).
Each node of the unfolding (a path of Skolem symbols) gets the model of
`pred_model` over the values its parent gives to the atoms over `x` and `y`
(`childJ`); the child along `f_i` exists when `f_i(x)` is irreducible and an
atom over it is true; a Skolem term denotes the node of its normal form
(`gden`: the parent for `y`, the child along `f_j` for `f_j(x)`).
`node_facts`: at every node the clauses hold and every true atom over a
normal form has a support (produced atoms by `pred_model`, interface atoms
by the Succ hypothesis and the offer); the interface clauses of a child hold
under its parent's values by Pred. `agreeG`: local and global values agree.
`modelE_sat`: the unfolding is a model of the ontology, equality read as
identity, under two ontology conditions: guarded clauses (`GuardedE`, also
for variables in equalities) and `IneqOK` (every head inequation
`f_i ≉ f_j` comes with clauses of the ontology that create `f_i` and `f_j`
under part of the same body, as KM's clauses for `≥ n R.C` do; without it
two Skolem terms that denote no node would both evaluate to `x`).
`completenessE`: model, root core true, a concept rank-least among the
root's head atoms false unless the root holds its unit. Exact readouts:
`entailsE_iff` (`A ⊑ B` iff the unit `→ B(x)` is in the query context of
`A`, for sound root clauses and `B(x)` rank-least) and `unsatE_iff` (`A`
unsatisfiable iff the empty clause is there). Non-vacuity:
`nv_completenessE`, `nv_entailsE`, `nv_unsatE` on a two-context structure
for `⊤ ⊑ ∃r`, twice, with `f_1(x) ≈ f_0(x)` (both Skolem terms denote one
child) and a query concept with its offer.

Fourth session: Hyper with equality heads now orients each instantiated
head equation by the term order and handles trivial ones as the engine does
(`instQ` uses `EqFlat.ori`; a head `t ≈ t` makes the instance a tautology,
which is not derived; a head `t ≉ t` is dropped, `Triv`); `hyper_local` and
`modelE_sat` were adapted. The procedure and the frontend are in
section 4.13. The `EA` clause type of `Equality.lean` is no longer needed
for the chain: `EqProc` proves soundness of every rule directly on the
`MA`/`GC` clauses the completeness proof uses, so no translation is needed.

### 4.11 Non-vacuity (`CBAlg/NonVacuity.lean`)

Every conditional theorem above is shown to have satisfiable hypotheses on
a concrete instance: the ontology `⊤ ⊑ ∃r.B` (clauses `→ r(x,f(x))`,
`→ B(f(x))`), a query context for `B` and one successor context that is its
own successor (core `{B(x), r(y,x)}`, clauses including the offered
hypothesis `B(y) → B(y)` and the unit `→ r(y,x)`). `nv_closed` proves it
`ClosedG` (all six conditions, with a real edge, a loop and Pred),
`nv_shape` proves `Shape` (ranks with interface atoms first), `nv_sound` the
soundness of the root clauses. Consequences derived through the theorems:
`nv_completeness` (`completeness` gives a model with `B` true and `C` false
at the root), `nv_completeness0` (the no-offer theorem on the same
structure), `nv_not_entails` (`state_entails_iff` reads off `B ⋢ C`),
`nv_sat` (`state_unsat_iff`). The four covering lemmas (`covers_unit`,
`covers_partner`, `covers_class_drop`, `covers_pred`) are applied to
concrete clauses, the equality rules to a valid premise, and the side
conditions of `km_alchi_entails_iff` (`Covers`, `NegCover`) are proved for
the ALCHI ontology `A ⊑ ∃r⁻.(B ⊓ ∀r.A)`. The procedure-level theorems
(`km_*_iff`) need only guardedness, which `tr_guarded` gives for every
ALCHI ontology.

### 4.12 Frontend: cardinalities and transitivity (`CBAlg/FrontCard.lean`, `CBAlg/FrontTrans.lean`)

Added 2026-11-28 (third session).

**Number restrictions and functional roles** (`FrontCard`), modelling the
default cardinality cases of `Clausifier::define` (normalise.rs; no native
cardinality rules, no colouring) for a definer `q`, a role `R` and a filler
name `C`: the forward clauses of `q ⊑ ≥ n R.C` (`q(x) → R(x,f_i(x))`,
`q(x) → C(f_i(x))`, head inequations `f_i(x) ≉ f_j(x)`), the recognition
clause of `≥ n R.C ⊑ q`, the clause of `q ⊑ ≤ n R.C`, and the
functionality clause. Proved: `atLeast_sound` (the forward clauses force
`n` distinct successors), `atLeast_skolem` (an interpretation satisfying
`q ⊑ ≥ n R.C` becomes a model of the forward clauses by choosing the Skolem
values, nothing else changed), `atLeastRec_iff`, `atMost_iff`,
`functional_iff` (each clause holds exactly when the restriction does), and
the side conditions of `completenessE`: `GuardedE` for every clause and
`IneqOK` for the `≥` clauses (`atLeastCl_ineq`: each inequation's Skolem
terms are created by `q(x) → R(x,f_i(x))` under the same body). Not done:
composing these per-definer facts into a theorem for whole ontologies with
cardinalities (the analogue of `tr_entails_iff`, section 4.6), and the
options `KM_NATIVE_CARD`-style rules and colouring.

**Transitivity** (`FrontTrans`): KM drops `T(x,y) ∧ T(y,z) → T(x,z)` and adds
marker clauses (`transitivity_clauses`, `__trans__T__C` for existential
consumers; `forall_transitivity_clauses` for universals over super-roles of
a transitive role). `trans_marker_sound` and `forall_marker_sound`: in every
model of the source clause in which `T` is transitive (and `L ⊆ T ⊆ R`),
the marker can be interpreted (`∃T.⋀C`, `∀T.(¬⋀D ⊔ ⋁C)`) so that the marker
clauses hold and nothing else changes. So the encoding adds no unsound
answer.

The converse (fourth session): **dropping the transitivity axioms loses no
answer** for clause sets of the shapes KM's preprocessing produces.
`closeI 𝒯 I` replaces every role of a set `𝒯` (the transitive roles and
their inverse copies) by its transitive closure. `AdmC` lists the admitted
shapes: clauses with no body atom over a role of `𝒯` (heads may contain
such roles, they only grow); existential consumers `Γ(x) ∧ T(x,y) ∧ ⋀C(y) →
Δ(x)` with their `__trans__` clauses `T(x,y) ∧ ⋀C(y) → P(x)`,
`T(x,y) ∧ P(y) → P(x)` and `Γ(x) ∧ P(x) → Δ(x)` (the marker clauses are
themselves consumers of this kind); inclusions `T(x,y) → S(x,y)` and inverse
bridges `T(x,y) → S(y,x)` between roles of `𝒯`; universals
`Γ(x) ∧ L(x,y) ∧ ⋀D(y) → ⋁C(y)` with `Γ(x) → M(x)`, the propagation
`M(x) ∧ L(x,y) → M(y)` and `M(x) ∧ L(x,y) ∧ ⋀D(y) → ⋁C(y)`. `close_model`:
the closure of any model of such a clause set is a model, every role of `𝒯`
is transitive in it, concepts are unchanged (markers propagate backwards and
forwards along the chain, `marker_back`, `marker_fwd`). `entails_trans_iff`,
`unsat_trans_iff`: over concept names the clause set has the same
consequences with and without transitivity of the roles of `𝒯`. Together
with the marker soundness above, KM's encoded clause set and the source
ontology with its transitivity axioms give the same answers, provided every
clause has an admitted shape. Not covered: super-roles of a transitive role
that are not themselves transitive (an inclusion `T ⊑ R` with `R ∉ 𝒯` is not
admitted: the closure of `T` would have to be added to `R`, and consumers
over `R` then need KM's chain markers), role chains (`__chain__`), and
consumers with more than one role atom. Non-vacuity: `tO_adm`,
`nv_entails_trans` (an encoded consumer `A ⊓ ∃T.C ⊑ B` with its marker).
Probes: six small ontologies aimed at the encodings (a consumer over a
non-transitive super-role of a transitive role, inverses, a universal over a
super-role, a two-step hierarchy, a symmetric super-role;
`tools/cb_differential/trans_probes/`): route `cb_plain1` and `ht_full` give
the same subsumptions on all six (binary of 171324c2).

### 4.13 Equality end to end (`CBAlg/EqProc.lean`, `CBAlg/FrontQ.lean`, `CBAlg/FrontQEnd.lean`)

Added 2026-11-28 (fourth session).

**The procedure with equality** (`EqProc`). A run (`SetupE`: ontology
clauses with equality, ranks of the Skolem symbols, the engine's maximality
of head atoms and of literals per context, any partial order, cores, root
contexts, strategy) adds in each round every clause
derivable in one step by Core, Hyper with equality heads, Eq into an
equation, an inequation or a predicate atom, Factor, Succ, the offer and
Pred; successors are chosen by the strategy from the fact triggers and all
triggers, as in `Procedure.lean`. Conditions (`SetupE.WF`): guarded
clauses, injective Skolem ranks, maximal atoms and literals belong to the
clause, interface cores without `R(x,x)`, root cores without `y`, and the
two strategy conditions. Proved: `saturateE_fixed` (fixed point after
(contexts) × (clauses) rounds), `closedE_of_fixed` (`ClosedE` for every
literal rank compatible with the run's maximality, `Compat`: a
rank-maximal premise is maximal for the engine, i.e. the rank is a linear
extension of the engine's order; so one run is closed for many ranks at
once),
`validE_run` (every clause valid for its core; soundness of Hyper, Eq,
Factor, Pred over the local-term semantics), `shapeE_of` (`ShapeE` for every
root without the empty clause: equations oriented and between neighbour
terms, roots without body atoms and without `y`, no `R(x,x)`), and the exact
readouts `kmE_unsat_iff`, `kmE_entails_iff`, `kmE_consistent_iff`, each for
any compatible rank meeting `OrdOK` (the engine's `lteq` since 171324c2);
for subsumption the rank must put `B(x)` below the other concept atoms over
`x` in the root.

**The frontend** (`FrontQ`). Cardinality axioms `CAx` in KM's normal form
with names `A`, `B` and a named role `r`; `trQ` = `Front.tr`'s clauses
(lifted to clauses with equality) plus, for the `k`-th cardinality axiom,
FrontCard's clauses with Skolem symbols `(k, i)`. `trQ_entails_iff`,
`trQ_unsat_iff`, `trQ_consistent_iff`: the translation preserves and
reflects subsumption between names, unsatisfiability and consistency
(Skolem expansion with chosen witnesses for every `≥` axiom; reduct in the
other direction). `trQ_guarded`, `trQ_ineq`: the side conditions
`GuardedE` and `IneqOK` hold for every such ontology.

**End to end** (`FrontQEnd`). Renaming invariance with equality
(`entailsE_map`, `unsatE_map`, `consistentE_map`, `guardedE_map`,
`ineqOK_map`), interning into finite types (`finLE`, `kmClausesQ`), and
`km_q_entails_iff`, `km_q_unsat_iff`, `km_q_consistent_iff`: for an ontology
`(O, X)` of ALCHI axioms and cardinality axioms (inverted roles with
bridges, `NegCover`), and any run `P` of the procedure with equality on
KM's interned clause set meeting `SetupE.WF`, the saturated query context of
`A` holds the empty clause iff `A` is unsatisfiable, holds the empty clause
or `→ B(x)` iff `A ⊑ B` (for `B(x)` least among the concept atoms over `x`
in the root's rank), and the `⊤` context lacks the empty clause iff the
ontology is consistent.

Lean detail: `saturateE` unfolds to a huge iteration; statements that
mention it in a concrete instance need `attribute [local irreducible]
saturateE runE`, or elaboration runs into `whnf` (NonVacuity, FrontQEnd).

Limits of this composition: (1) a single run reads off `A ⊑ B` exactly for
every `B` that has a compatible rank meeting `OrdOK` with `B(x)` least in
the root; for the engine's order with concepts over `x` incomparable such a
linear extension exists for every `B`, but its construction (a rank on the
finite interned literals meeting `OrdOK` and extending calc.rs `lteq`) is
not done in Lean; (2) the cardinality axioms
take named roles and names (inverse roles in number restrictions, qualified
fillers that are not names before definer introduction, and KM's options
for native cardinality rules are not covered); (3) no concrete Rust
instance of `SetupE` (KM's `lteq` as a rank, the central strategy) is
built, and no theorem says the Rust clausifier emits exactly `trQ`.
Non-vacuity: `eP_wf`, `nv_kmE_unsat`, `nv_kmE_entails` (a run on the
ontology of section 4.10's instance meeting every hypothesis; the theorems
then show the saturated query context is free of the empty clause and holds
`→ A(x)`).

### 4.14 The engine's order with equality, every `B` from one run (`CBAlg/EqRust.lean`)

Added 2026-11-28 (fifth session).

`engLt` is the strict part of calc.rs `lteq` (since 171324c2, default
mode: same-term concepts incomparable in every context, no nominals) on the
literals of a context clause with equality: term-major on the larger term;
for one larger term, equations by their smaller side, then inequations by
their smaller side, then the predicate atoms over the term; over one term
concepts are mutually incomparable and below the role atoms, role atoms are
ordered by calc.rs's key (source, target, iri id); atoms over `y` are
mutually incomparable. `EMx`, `EMxl` are the engine's maximality of a head
atom (against the other head atoms and the head inequations) and of a
literal (against the head literals) in this order.

* `rlr B` (for `B : Option Con`): a literal rank, term-major with blocks of
  width `2M + |Con| + 1 + 2·(max iri id + 1)`. `rlr_ext`: it extends
  `engLt`; `rlr_ordOK`: it meets `OrdOK` (the order conditions of the
  completeness proof); `rlr_least`: `B(x)` lies below every other concept
  atom over `x`; `rlr_compat`: every run whose maximality contains the
  engine's is `Compat` with every `rlr B`.
* `kmE_entails_iff_eng` (with `kmE_unsat_iff_eng`,
  `kmE_consistent_iff_eng`): for such a run, `A ⊑ B` iff the saturated
  query context of `A` holds the empty clause or `→ B(x)`, **for every `B`
  simultaneously**. This closes limit (1) of section 4.13.
* `rustSetupE`: the run with the engine's order (`EMx`, `EMxl`) and the
  central strategy (successor core = admissible fact triggers, key extra =
  the other triggers; contexts: query contexts and successor keys).
  `rustSetupE_wf`: it meets `SetupE.WF` for every guarded ontology and
  injective term ids. Closes limit (3) of section 4.13 up to the
  refinement statement that the Rust engine computes this run.
* `km_q_rust_entails_iff`, `km_q_rust_unsat_iff`,
  `km_q_rust_consistent_iff`: for every ontology of ALCHI axioms and
  cardinality axioms in KM's normal form (`Covers`, `NegCover`) and any
  injective term ids and iri ids, one saturation of `rustSetupE` on KM's
  interned clauses gives exactly the DL answers, for every pair `A`, `B`.
* Non-vacuity: `rP_wf`, `nv_rust_sat`, `nv_rust_entails` (the Rust
  instance on the ontology of section 4.10's instance: the query context is
  free of the empty clause and holds `→ A(x)`).

Two places where `engLt` is not literally `lteq`, both recorded:
(1) calc.rs compares an equation with a role atom `R(x,y)` by the atom's
larger term `x`; `engLt` uses `y`. They differ only for an equation whose
larger side is `x`, which no context clause holds (equations are between
neighbour terms, larger side a Skolem term). (2) `engLt` puts **every**
atom over `y` at the bottom, as if every role were a predecessor trigger.
calc.rs puts only predecessor triggers there (`Pred::is_pred_trigger`: a
role atom `R(x,y)` only when some ontology body reads `R(z,x)`, `R(y,x)`
only when some body reads `R(x,z)`); a non-trigger `R(x,y)` ranks with
the atoms over `x`, above the concepts over `x`. The completeness proof with
equality needs all atoms over `y` below those over `x` (`OrdOK.pp`), so no
rank meeting `OrdOK` extends calc.rs's order when such an atom shares a
clause with a concept over `x`. **Closed in the sixth session by an engine
change** (commit `f09e6252`, calc.rs `is_pred_bottom`): every atom over `y`
now lies at the bottom, exactly as `engLt` says, so place (2) is gone; see
section 5, item 9 for why the invariant route fails.

### 4.15 Role-inclusion automata (`CBAlg/FrontRIA.lean`)

Added 2026-11-28 (fifth session). For a consumer `Γ(x) ∧ R(x,y) ∧ ⋀C(y) →
Δ(x)` over a non-simple role (a super-role of a transitive role, a chain
target), preprocess.rs builds an automaton for `R` (`build`: one move per
role unfolding, ε-moves joining sub-role unfoldings, chains and
transitivity loops) and emits the `__ria__R__q…` marker clauses
`⋀C(x) → M₁(x)`, `S(x,y) ∧ M_{q'}(y) → M_q(x)` per move, `M_{q'}(x) →
M_q(x)` per ε-move, `Γ(x) ∧ M₀(x) → Δ(x)`; chains and transitivity axioms
are dropped, role inclusions stay as clauses. Model: an RBox is a list of
inclusions and chains (transitivity = `T ∘ T ⊑ T`); `Gen Rb R` are the role
words the RBox forces into `R`; `AccW` are the automaton's runs, a move over
`S` also reading a told sub-role of `S`.

* `closeR_model`: replacing every role by the paths of its words turns any
  model of the encoded clauses into a model of the clauses and of the RBox
  with the same concepts, provided every clause has an admitted shape
  (`AdmR`: body roles simple; a consumer whose automaton accepts every word
  of its role, with its marker clauses; a marker move over a role whose
  words the automaton reads between the move's states; a told inclusion).
  `entails_ria_iff`, `unsat_ria_iff`, `consistent_ria_iff`: **dropping
  chains and transitivity loses no answer** over concept names.
* `ria_marker_sound`: in every model of the RBox and of the consumer,
  reading `M_q` as "some accepting run from `q` along a path to a point
  with `⋀C`" makes every marker clause true and changes no other concept,
  provided the markers are fresh and the automaton accepts only words of
  `R`: **the encoding adds no wrong answer**.
* Non-vacuity: for probe `t1` (`Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`, `A ⊑
  ∃t.∃t.C`), KM's automaton (copied from `km ofn`: moves `2 -r-> 3`, `4 -t->
  5`, ε `0→2, 3→1, 2→4, 5→3, 5→4`) meets both language conditions
  (`rA_gen`, `rA_sound`), every clause is admitted (`rO_adm`), and the
  encoded clauses alone entail `A ⊑ D` (`nv_ria_entails`); `nv_ria_sound`.

Not proved here: that `build` meets the two language conditions in general
(done in section 4.16: soundness for every RBox, completeness under a rank);
universals over chain targets
(`chain_consumer_automaton_clauses`), the combination with the `__trans__`
and `∀` markers of section 4.12 in one closure, and inverse letters.
Probes against HermiT (`tools/cb_differential/chain_probes/p1`–`p9`: chains,
a chain into its own first role, nested chains, a universal over a chain
target, an inverse of a chain target, a transitive role under a
non-transitive super-role with a universal, an inverse in a `≤ 1`
restriction, a `≥ 2` / `≤ 1` clash with complex fillers): route `cb_plain1`
of the binary of 171324c2 and HermiT 1.4 agree on all nine.

### 4.16 KM's automaton builder (`CBAlg/FrontRIABuild.lean`)

Added 2026-11-28 (sixth session). `bld` transcribes the Rust `build` of
`regular_role_automaton_clauses` (fuel in place of the stack recursion;
the inputs `BCfg`: the class `cls ρ` of roles told-equivalent to `ρ`, the
class's non-simple sub-roles outside it, its chains with member positions
written `ρ`, and its loop flag). `kmAut C n R` is the automaton for `R`.

* `bld_sound`: if every listed sub-role, chain and loop is backed by the
  RBox (`CfgOK`, e.g. `S ⊑* ρ` for a listed sub-role), every word accepted
  from `0` to `1` is a word of `R`. **For every RBox, regular or not, and
  every fuel.** Proof: each state gets the set of words that may have been
  read on arrival (state `a` of a call for `ρ`: the `u` with `u·Gen ρ`
  landing in the target's set; `b`: those followed by a word of `ρ`; `mid`:
  those that a word of `s` takes to `b`), and every edge respects it.
* `km_ria_sound`: with `ria_marker_sound` (section 4.15), the `__ria__`
  markers of KM's automaton add no wrong answer, for every RBox.
* `bld_comp`, `bld_moves`, `km_ria_lang`: if the configuration lists
  everything the RBox has (`CfgComp`: every told sub-role of a member is a
  member, unfolded, or simple; every chain into a member is listed or is a
  chain of two members with the loop flag) and the unfolding order has a
  rank that is constant on classes (so the stack cut never fires), and the
  fuel exceeds the rank of `R`, then the automaton accepts every word of
  `R` from `0` to `1`, and every move reads every word of its role between
  its states. These are exactly the consumer and marker-move conditions of
  `AdmR`, so `closeR_model` and `entails_ria_iff` apply to KM's automata.
* Non-vacuity and faithfulness: `bld_t1` (by `decide`: the builder's
  automaton for probe `t1` is exactly `NonVacuity.rA`, which was copied from
  `km ofn`), `nv_bld_sound`, `nv_km_ria_lang` (all three conditions on
  `t1`; `NonVacuity.rA_gen`, proved by hand, is now an instance).

**Counterexample found and fixed.** The stack cut made the old builder
incomplete for told-equivalent non-simple roles: for `R ⊑ S`, `S ⊑ R`,
`Trans(S)`, `P∘Q ⊑ R`, `A ⊑ ∃P.∃Q.∃P.∃Q.C`, `∃R.C ⊑ D`
(`tools/cb_differential/chain_probes/eqv1.ofn`; `eqv4.ofn` the same with
`EquivalentObjectProperties`), the automaton for `R` unfolded `S` as a
sub-role, stopped at `R` on the stack, and had no loop for `R`, so
`P Q P Q` was not accepted and the default CB route missed `A ⊑ D`. KM's
`ht_full` route finds it; **HermiT 1.4 also misses it** (and misses it for
the consumer `∃S.C`, `eqv3.ofn`, which KM's CB route got right), so HermiT is
not a valid oracle for equivalent transitive roles with chains. Fix
(preprocess.rs `build`, `equivalent_roles`): a role is unfolded together
with its class, and a chain position held by a member is recursive.
Regression test `equivalent_roles_unfold_together`
(tests/role_automaton_completeness.rs, six routes, also a negative case).
After the fix `eqv1`, `eqv3`, `eqv4`, `p1`–`p9` and the transitivity probes
`t1`–`t6` agree with `ht_full`.

Superseded in the seventh session (section 4.17): the Rust builder is now
the representative version of branch `goal/el-algorithm`, KM's regularity
check does **not** give the rank, and completeness is stated over the
builder's fail-closed flag instead. `bld` with singleton classes is that
builder; the class version modelled here stays proved but is no longer the
code.

### 4.17 Fail closed instead of a rank; one closure for all markers (`CBAlg/FrontRIARep.lean`, `CBAlg/FrontRIAAll.lean`)

Added 2026-11-28 (seventh session).

**KM's regularity check does not give the rank.** frontend/conformance/roles.rs
checks the OWL 2 order (section 11.2 of the structural specification): edges
from chain operands to the target, rejected only when such an edge closes a
cycle with the told hierarchy. The OWL 2 order is not tied to plain
inclusions, so `a∘b ⊑ x`, `x ⊑ c`, `c∘d ⊑ y`, `y ⊑ a` passes (HermiT rejects
it as irregular), while the unfolding of `x` reaches `a` (chain operand),
`y` (sub-role of `a`), `c` (chain operand of `y`) and `x` again (sub-role of
`c`). With the builder of the sixth session the CB route then **missed
`A ⊑ D` without a `DROPPED` mark** for `A ⊑ ∃a.∃b.∃d.∃b.C`, `∃x.C ⊑ D`
(`tools/cb_differential/chain_probes/c8.ofn`; binary of `67d76343`; the
word `a b d b` is in `L(x)`). This is example C8 of
docs/EL-ALGORITHM-PROOF.md, found independently on branch
`goal/el-algorithm`. `c8_no_rank` proves that no rank exists for it.

**Engine change (this branch, commit `f736a38d`).** preprocess.rs is now
byte-identical to `goal/el-algorithm`'s (fixes C8 and C10 there): the
builder runs over one representative per class of told-equivalent
non-simple roles (`rep`, the least name; the representative unfolds the
sub-roles and chains of every member, mapped to representatives; a chain
whose three roles fall in one class is transitivity), and **every** stack
cut sets the flag `recursive`, after which the consumer is not encoded and
counts as a dropped `RoleChainConsumer` axiom (the published answer carries
`DROPPED n`; routes `cb_plain1` and `ht_full` refuse). The same file also
makes `chain_consumer_automaton_clauses` fail closed on recursive and lossy
equivalent-role cut-offs. Our class-unfolding fix of the sixth session
(`67d76343`) is replaced by it; the regression test
`equivalent_roles_unfold_together` passes, as do el's new unit tests, the
485 `frontend::` unit tests and the role-chain integration tests. **A later
merge of the two branches is therefore clean for preprocess.rs** (both
sides end at the same text). After the change: `c8` reports `DROPPED 6`
and no subsumption; the chain, transitivity and universal probes agree with
`ht_full`; `univ_probes/u4.ofn` (equivalent transitive roles, a universal
over a chain target) now reports `DROPPED 1` while still listing the right
`A ⊑ E` (before: the same answer without the mark; HermiT 1.4 misses it).

**Coverage regression from the merged code (not a wrong answer; open, for
the merge).** On a common shape the new `chain_consumer_automaton_clauses`
fails closed where the sixth-session binary was complete: `Trans(t)`,
`r∘s ⊑ t`, `C1 ⊑ ∀t⁻.C4`, `A ⊑ ∃r.∃s.C1` (`univ_probes/u6.ofn`). HermiT and
the binary of `67d76343` give `A ⊑ C4`; the new binary prints `DROPPED 1`
and no subsumption (default route), and `cb_plain1` and `ht_full` refuse.
Reduced from `gen2.py` seed 6 (seeds 12 and 20 are refused in the same
way; all three were compared without difference before). Even the axiom
`∀t⁻.C4 ⊑ C1` alone triggers the drop, while `∀t.C4` does not. Likely
cause (not confirmed): the inverse copy of `t` that the frontend adds for
`t⁻` is told-equivalent to `t⁻` and carries the mirrored chain, so
`lossy_cut` sees two chained members of one class and sets `sub_cut`. The
fix belongs to `goal/el-algorithm` (or to the merge); it was not changed
here so that preprocess.rs stays identical on both branches.

**Lean** (`FrontRIARep`):

* `bld_comp_nc`, `bld_moves_nc`: if no call of the unfolding tree meets its
  stack and the fuel does not run out (`nc`, a Boolean recursion that
  follows the calls of `bld`), the automaton reads every word of its role
  and every move reads every word of its letter. No rank, no regularity
  hypothesis.
* `nc_of_rcut`: `rcut` is the Rust flag with fuel; with singleton classes,
  a stack without repetitions and fuel above the number of roles, the flag
  unset implies `nc` (the fuel cannot run out before a cut).
* `repCfg`, `repRb`, `RepOK`: the representative configuration read off any
  RBox (`c_sub_roles` filtered by the non-simple marks, `c_chains_into`,
  `c_trans`), the RBox of representatives, and what the Rust computation of
  representatives and marks guarantees (a representative is told-equivalent
  to its role and idempotent; the marks contain the chain targets and are
  closed upwards). `repCfg_ok` (`CfgOK` over the original RBox),
  `repCfg_comp` (`CfgComp` over the RBox of representatives).
* `km_rep_lang`: for every RBox and role `t`, if the flag is unset for
  `rep t`, KM's automaton accepts every word of `t`, every move reads every
  word of its letter, and every accepted word is a word of `t`: the three
  language conditions of `AdmR` and `ria_marker_sound`. Proof: completeness
  over the RBox of representatives (`gen_repRb`), carried back by
  `accW_repRb`; soundness by `bld_sound` over the original RBox.
* Witnesses: `eqv1_ok`, `eqv1_nc`, `eqv1_rcut`, `nv_km_rep_lang` (probe
  `eqv1` meets every hypothesis and `P Q P Q` is accepted); `c8_ok`,
  `c8_cut` (the flag is set on `c8`), `c8_no_rank`.

**One closure** (`FrontRIAAll`). `AdmAll` admits, beside `AdmR`, the
`__trans__` consumers of `transitivity_clauses` (`T(x,y) ∧ ⋀C(y) → P(x)`,
`T(x,y) ∧ P(y) → P(x)`, `Γ(x) ∧ P(x) → Δ(x)`; every letter of every word of
`T` a told sub-role of `T`), universals `Γ(x) ∧ R(x,y) ∧ ⋀D(y) → ⋁C(y)` with
the `forall_transitivity_clauses` markers (`Γ → M`, `M(x) ∧ L(x,y) → M(y)`,
`M(x) ∧ L(x,y) ∧ ⋀D(y) → ⋁C(y)` for `L ∈ Ls`; every word of `R` one letter
or with all letters below some `L`), and the propagation clauses.
`closeAll_model`: the RBox closure `closeR` of any model is a model of such a
clause set and of the RBox, with the same concepts; `entails_all_iff`,
`unsat_all_iff`, `consistent_all_iff`. So the three marker kinds together
lose no answer. Witness `uO` (`Trans(T)`, `T ⊑ R`, `A ⊑ ∀R.B` and
`∃T.(B ⊓ C) ⊑ E`, both encoded, `A ⊑ ∃T.C`): `uO_adm`, `nv_all_entails`
(`A ⊑ E`).

Not proved: the deterministic families of `chain_consumer_automaton_clauses`
(`__riaf__`, `__riab__`: universals over chain targets, backward consumers,
inverse letters, group roles `__riaz__`). They are built by subset
construction (`MarkerAutomaton`), and a DFA move over a non-simple letter
`S` need not read every word of `S` between its two states, so the move
condition fails and a closure argument must also reinterpret the markers.
Probes `univ_probes/u1`–`u5` (universal over `P∘T ⊑ R` with `Trans(T)`, a
left-recursive chain under a universal, an inverse chain letter `P⁻∘Q ⊑ R`
with `Trans(R)`, equivalent transitive roles, a universal over an inverse
chain target) agree with `ht_full` and, except `u4`, with HermiT. The
composition with `FrontQEnd` into one SRIQ theorem is also open: it needs
the source language with RBox axioms, the translation with the marker
clauses, and `AdmAll` for clauses with equality (number restrictions take
simple roles, so their clauses have simple bodies; equality heads are not
changed by `closeR`).

**Update (merge of `goal/frontend-automata`, 6148d591).** The consumer
builder of `chain_consumer_automaton_clauses` now works over letter
representatives exactly as `regular_role_automaton_clauses` does;
`lossy_cut` and `sub_cut` are gone. The coverage regression described above
(`u6`, `gen2.py` seeds 6, 12, 20 refused) is fixed: those inputs are
answered again, and only `c8` and `a3` are still refused (an unfolding that
meets its stack through a chain operand). Lean: `CBAlg/FrontRIAConsumer.lean`,
`km_consumer_lang` (whenever the flag is unset, the letter automaton accepts
exactly the letter words of its letter; no rank or regularity hypothesis)
and `km_consumer_sound`; details in docs/FRONTEND-AUTOMATA.md. The
paragraphs above about `lossy_cut` describe the binary before the merge.
Probes rerun on the merged binary (merge commit `0e536e20`, logs
`$HOME/tmp/cb-algorithm/probe10{a,b,c}.log`): `chain_probes`,
`trans_probes`, `univ_probes` 58 of 60 runs equal to `ht_full` on the default
route and `cb_plain1` (`u4`, `u6` now answered and equal), `c8` refused by
both routes; `sriq_probes` and `nominal_probes` equal wherever both routes
answer (`cb_plain1` refuses every input with individuals, `ht_full` refuses
`a1`); `abox_probes` `g1`–`g10` unchanged (section 4.20). No wrong answer.
`lake build ContextCalculus` completes on the merge.

### 4.18 SRIQ end to end (`CBAlg/FrontSRIQ.lean`, `CBAlg/NVSRIQ.lean`)

Added 2026-11-28 (eighth session). The composition planned at the end of
section 4.17.

**Closure with bridges and equality.** `AdmS` extends `AdmAll` with the
inverse bridges `U(x,y) → iv U(y,x)` of `link_inverse`: admitted when every
word of `U` mirrored is a word of `iv U` and every letter of such a word has
its bridge (`bridge_adm`: this holds for a `Mirror`ed RBox, one whose
inclusions and chains come with their inverses, `gen_mirror`).
`closeS_model`: the closure `closeR` of any model of an `AdmS` clause set is
a model of it and of the RBox with the same concepts. `closeR_modelE`: the
closure keeps every clause with equality whose body roles are simple, so
the number-restriction clauses stay true (`cardQ_simple`).

**Source and clause set.** `SModel I O X Rb`: `I` satisfies the ALCHI
axioms `O` (with `rsub` inclusions, inverse roles), the cardinality axioms
`X` and the RBox `Rb` over the named and inverse roles (inverse read as the
converse, `rI`). `kmS O rs X Mk`: `Front.tr`'s clauses and the marker
clauses `Mk` over fresh concept symbols (`CM = CSym ⊕ MK`), then the
cardinality clauses; no chain or transitivity axiom (preprocess.rs drops
them, `augment_with_chains`).

* `sriq_entails_iff`, `sriq_unsat_iff`, `sriq_consistent_iff`: `kmS` has
  exactly the source's answers if (a) every equality-free clause is
  admitted (`AdmS`) and the told inclusions are clauses, (b) the markers are
  definable in every model of `tr` and the RBox (`MarkSound`), (c) the roles
  of `≤`, `≥ ⊑` and `Functional` are simple (`CardSimple`), (d) every
  inverse role of the RBox has its bridges (`InvBridged`). Completeness
  direction `src_of_km` (closure, then the reduct of `FrontQ`), soundness
  direction `km_of_src` (Skolem expansion of `FrontQ`, then the markers).
* `km_gen_rust_entails_iff` (`_unsat_`, `_consistent_`): for **any** guarded
  clause set with equality meeting `IneqOK`, one run of `rustSetupE` on its
  interned symbols gives exactly its answers, for every pair. With
  `kmS_guarded`, `kmS_ineq` this gives `km_sriq_rust_entails_iff` (and
  `_unsat_`, `_consistent_`).

**KM's marker families** (`Enc`): a `__ria__` family (consumer `Γ ∧ R(x,y)
∧ ⋀C(y) → Δ` with an automaton, markers `(k, q)`), a `__trans__` family
(`transitivity_clauses`, marker `(k, 0)`), a `∀` family
(`forall_transitivity_clauses` for a transitive `T ⊑* R` and literals
`Ls`). `mkS encs` lists their clauses (`encCl`).

* `markSound_mkS`: if every family's clause is in `tr`, its automaton
  accepts only words of its role, and its `T` is transitive and between the
  literals and `R` (`EncOK`), the markers of all families are definable at
  once (one marker block per family; `ria_marker_sound`,
  `trans_marker_sound`, `forall_marker_sound` carried over by
  `model_congr`).
* `adm_frS`: if every clause of `tr` has simple body roles, is the clause
  of some family, a told inclusion or a bridge (`TrAdm`), the RBox is
  mirrored, and every family meets the completeness conditions of `AdmAll`
  (`EncAdm`), every equality-free clause is admitted. `mkS_guarded`: the
  marker clauses are guarded.
* `enc_ria_km`: a `__ria__` family with KM's automaton `kmAut (repCfg …)`
  meets both its conditions whenever the builder's flag is unset
  (`km_rep_lang`).
* **`km_sriq_enc_entails_iff`** (`_unsat_iff`, `_consistent_iff`): the end
  to end theorem, from the source with its RBox to the published answers of
  one engine run, under `Covers`, `NegCover`, `TrAdm`, `EncOK ∧ EncAdm`,
  `Mirror`, the told inclusions, `CardSimple`, `InvBridged`.
* Non-vacuity (`NVSRIQ`): classes `A C D`, roles `t r s`; `A ⊑ ∃t.∃t.C`,
  `∃r.C ⊑ D`, `t ⊑ r`, `t⁻ ⊑ r⁻`, `Trans(t)` and `Trans(t⁻)`,
  `Functional(s)`, bridges for all three roles; `__trans__` families for
  the two consumers over `t`, a `__ria__` family with KM's automaton for
  `r` (`sNc` by `decide +kernel`). Every hypothesis holds (`s_trAdm`
  enumerates all 19 clauses of `tr`), `A ⊑ D` holds in the source
  (`s_entails`), so `nv_sriq_entails`: the saturated query context of `A`
  holds the empty clause or `→ D(x)`. Faithfulness: for the same ontology
  (`tools/cb_differential/sriq_probes/nv1.ofn`) `km ofn` emits `__trans__`
  families for the two consumers over `t` and a `__ria__` family for `r`, as
  `sEncs` does, and its automaton is the Lean builder's (`sAut_eq`, by
  `decide +kernel`). KM rewrites `t⁻ ⊑ r⁻` to `t ⊑ r` and emits no bridges
  when inverse roles occur only in the RBox; the model keeps the inverse
  inclusion and the bridges, which changes no answer.

Admitted language and what is not covered. Admitted: every input whose
clauses meet `TrAdm` with families of the three kinds and whose builder
flag is unset, which covers existential consumers over super-roles of
transitive roles and over chain targets, universals over super-roles of
transitive roles whose words have all letters below the literals, role
inclusions with inverses, inverse roles of non-simple roles when the RBox is
mirrored. Not covered: the deterministic families of
`chain_consumer_automaton_clauses` (`__riaf__`, `__riab__`: universals over
chain targets, backward consumers, inverse chain letters; section 4.17),
`transitive_chain_compose_clauses` and `role_automaton_reachability_clauses`
(other derived families, not in the clause set modelled here), and number
restrictions with inverse roles or complex fillers (section 6). `TrAdm`,
`Mirror` and the choice of family per consumer are hypotheses checked per
ontology; that KM's preprocessing picks exactly these families (and mirrors
chains through `__inv__` roles) is a refinement statement about
preprocess.rs that is not proved. HermiT and `ht_full` were not re-probed
for this theorem in this session; the earlier probes of sections 4.15–4.17
cover these shapes.

### 4.19 Number restrictions with inverse roles and complex fillers (`CBAlg/FrontQG.lean`, `CBAlg/FrontSRIQG.lean`)

Added 2026-11-28 (eighth session). Item 2 of the plan (cardinality
remainder).

* `CAxG`: `A ⊑ ≥ n r.C`, `A ⊑ ≤ n r.C`, `≥ n r.C ⊑ A`, `Functional(r)` with
  concepts `A`, `C` in negation normal form and a role `r` that may be
  inverse (`InverseFunctional(s)` is `Functional(s⁻)`). `trQG`: `Front.tr`'s
  clauses, the definer clauses of every concept of a cardinality axiom
  (`axDefs`), FrontCard's clauses over the definers `qn A`, `qn C` and the
  role symbol `rsym r` (the `__inv__` copy for an inverse role, with its
  bridges).
* `trQG_entails_iff`, `trQG_unsat_iff`, `trQG_consistent_iff`: the clause
  set has exactly the source's answers, given bridges for the inverted roles
  (`CovG`) and the `∀` introduction for the concepts of the cardinality
  axioms (`NegG`; definers then mean their concepts in both directions,
  `red_ext`). Skolem direction: witnesses chosen for complex fillers
  (`witG`, `skQG`).
* `km_qg_rust_entails_iff` (`_unsat_`, `_consistent_`): one run of the
  engine's instance; `trQG_guarded`, `trQG_ineq`.
* `FrontSRIQG`: the same with the RBox and KM's marker families,
  `km_sriqg_enc_entails_iff` (`_unsat_`, `_consistent_`), under
  `CardSimpleG` (the roles of `≤`, `≥ ⊑`, `Functional` simple; SROIQ's
  condition) and with families allowed to encode consumers among the
  definer clauses of the cardinality concepts (`EncOK (trG …)`). For this,
  `MarkSound`, `EncOK`, `markSound_mkS` and `adm_frB` take an arbitrary base
  clause list.
* Non-vacuity (`NVSRIQ`): `nv_qg_unsat` (`A ⊑ ≥ 2 s⁻.(B ⊓ C)`,
  `A ⊑ ≤ 1 s⁻.B`: `A` unsatisfiable, so the run derives the empty clause);
  `nv_sriqg_unsat` (`Trans(t)`, `∃t.B ⊑ C`, `A ⊑ ≥ 1 s⁻.(∃t.∃t.B)`,
  `A ⊑ ≤ 0 s⁻.C`, the filler's consumer over `t` encoded by a `__trans__`
  family: `A` unsatisfiable).

KM introduces one more definer for the restriction itself
(`Q_A → Q_{≥ n r.C}`); `trQG` skips that renaming step, which changes no
answer over class names but means the clause set is not literally KM's.

The `x ≈ y` predecessor trigger is not needed in the modelled fragment:
`shapeE_of` (section 4.13) proves `ShapeE` for every run, whose field `eqF`
says that no equation of any context clause mentions `x` (both sides are
`y` or Skolem terms, the larger a Skolem term), so `x ≈ y` never occurs; it
arises only with `R(x,x)` atoms (Self, reflexive roles), which the model's
cores and clauses exclude (`noSelf`). Still open: Self and reflexive roles
themselves (with that trigger), and KM's native cardinality options.

Probes (`tools/cb_differential/sriq_probes/`, binary of `f736a38d`, default
route and `cb_plain1` against `ht_full`, and HermiT 1.4): `s1`–`s7` (chains,
transitivity, inverses of transitive roles, a functional role, `≥`/`≤`
next to a transitive role) and `q1`–`q7` (`≥`/`≤` over inverse roles with
complex fillers, inverse functionality, a complex filler holding a
transitive consumer, `≥ 2 s.(B ⊔ C) ⊑ D`, a functional super-role with a
`≥ 1 s⁻` under a universal): all fourteen agree with `ht_full` on both
routes and with HermiT. ABox probes `a1`–`a3` (two predecessors of one
individual under an inverse-functional role, two successors under a
functional role, a two-cycle with a universal): the default and `nominals`
routes report inconsistency as HermiT does (`ht_full` refuses `a1`,
`cb_plain1` refuses all three because it drops ABox axioms).


### 4.20 The ground context for an ABox (`CBAlg/Forest.lean`, `Ground.lean`, `GroundProc.lean`, `FrontABox.lean`, `GroundKM.lean`, `NVGround.lean`)

Added 2026-11-28 (ninth session). Item 1 of the work plan, for the part that
needs no TBox nominals.

**Why the ABox case is separate.** With `KM_NOMINALS=1` the frontend keeps
`ClassAssertion(C, a)` as the ground fact `→ Q_C(a)` (with the definer
clauses of `C`) and `ObjectPropertyAssertion(R, a, b)` as `→ R(a, b)`
(parse.rs `Axiom::ConceptAssertion`, `Axiom::RoleAssertion`). When no TBox
clause mentions an individual, the ordinary contexts never see a ground
atom: their clauses come from Hyper on individual-free clauses with
`σ(x) = x`, from Pred, and from the ground context's Succ hypotheses over
`x` and `y`. So r-Succ, r-Pred, Join and Nom never fire, and the only new
part is the ground context `v_r` itself.

**Model of the ground context** (`Ground.lean`). Ground terms `o`, `f_k(o)`;
ground atoms `B(t)`, `R(s, t)`; `instG o σ` instantiates an ontology clause
with `σ(x) = o` and the neighbour variables sent to individuals or to
`f_k(o)`. `ClosedGr`: closure of the ground context modulo subsumption
under the ABox units, Hyper (`hyperResG`), Succ for a maximal atom over
`f_i(o)` with `σ = {x ↦ f_i(o), y ↦ o}` (a covering clause `CoverG`, as
`SuccCovers`), the offer of a maximal `B(o)` to every successor of `o`
(engine.rs `individual_labels_every_edge`), Pred from a successor back
(`predResG`, `upG`) and the successor's core facts. `ShapeGr`: no bodies in
the ground context (nothing is sent into it), no empty clause, and an
injective rank extending the ground order.

**Forest model** (`Forest.lean`). Generic in the root data: one root per
individual with values `J0 o` (the ground context's candidate model read
from `x ↦ o`) and role atoms `RI` between individuals; below each root the
unfolding of ordinary contexts, started from the successors of `f_i(o)`.
`ForestOK` asks the Pred, Succ and successor-existence conditions of a parent
at the roots (`iface0`, `deliv0`, `alive0`) and `ClosedG` for the ordinary
contexts; `forest_model`: the forest is a model of the ontology once every
local instance at a root holds (`rootInst`). Below the roots the proof is
`Completeness.model_sat` with the root given; at a root, a guarded clause
reaches only the root's children and other roots (`rootF_guard`), and its
atoms evaluate as the ground atoms of `instG` (`holdsO_root_iff`,
`rval_viewG`).

**Completeness and readouts** (`Ground.lean`). `forestOK_of` proves
`ForestOK` from `ClosedGr` (`jr_iface`: Pred makes a successor's interface
clauses true; `jr_deliver`: Succ covers and the offer give the successor its
supports; `jr_inst`: Hyper makes every ground instance true).
`ground_complete`: a closed state whose ground context lacks the empty
clause has a model of the TBox and the ABox. Rule soundness:
`abox_valid`, `hyperG_valid`, `predG_valid`. `ground_consistent_iff`:
consistency iff no empty clause. `entailsA_iff`: with an ABox and a guarded,
individual-free TBox, `A ⊑ B` holds iff the ontology is inconsistent or the
TBox alone entails it (disjoint union of models, `sumI_model`).

**Procedure** (`GroundProc.lean`). The state is the ground clause set and the
ordinary clause sets; one round adds to the ground context the ABox units,
Hyper and Pred resolvents, and to the ordinary contexts `Procedure.round`
plus the ground context's Succ hypotheses and offers. Successors of `f_i(o)`
are chosen by a strategy from the fact triggers and all triggers.
`gsaturate_fixed` (termination within `gbound` rounds), `closedGr_of_fixed`,
`closedG_of_fixed`, `ginv_run`, `gvalid_run`; `gsat_consistent_iff`,
`gsat_entails_iff`, `gsat_unsat_iff`, `gsat_entailsA_iff`: one run gives
consistency with the ABox and every subsumption with the ABox.

**The engine's run** (`GroundKM.lean`). `kmG`: the central strategy for the
ordinary contexts and for the successors of the `f_i(o)`, the engine's
literal order `rustLt` in the ordinary contexts, the offer on, and any strict
partial order in the ground context (every such order has an injective rank
extending it, `ground_rank`; the engine's term-major order on ground atoms is
one). `km_ground_consistent_iff`, `km_ground_entailsA_iff`.

**End to end** (`FrontABox.lean`, `GroundKM.lean`). `trT` (`Front.tr` and the
definer clauses of the asserted concepts) and `trA` (the facts); with an
inverse role in an assertion the fact is over the inverse copy, which the
bridges make equivalent to KM's `r(b, a)`. `abox_consistent_iff`,
`abox_entails_iff`, `km_abox_entails_iff`; after interning the symbols of the
clauses and the facts (`finT`, `finA`, `consistentA_map`, `entailsA_map`):
**`km_abox_run_consistent`**, **`km_abox_run_entails`** — for an ALCHI
ontology with an ABox whose inverted roles are bridged and whose left-hand
sides get the `∀` introduction, consistency and every subsumption between
class names are read off one run exactly.

**Non-vacuity** (`NVGround.lean`). `nv_ground_bot`: KM's clauses for
`A ⊑ ∃r.B`, `B ⊑ ⊥` with ABox `A(a)`: the ontology is inconsistent, so the
saturated ground context of the engine's run holds the empty clause (which
can only come by Pred from the successor of `f(a)`); `nv_ground_consistent`:
the same clauses without the ABox give no empty clause; `nv_abox_run`: the
source-level theorem applies to `A ⊑ ⊥` with `A(a)`.

What the model does not cover: TBox nominals (`{o}`, `hasValue`, DL7, DL8),
equality and number restrictions in the ground context (merging of
individuals, Nom), negative role assertions and individual (in)equality
assertions, RBox chains and transitivity together with the ABox (the probes
include one), the offer switched off in ordinary contexts (the engine turns
it off when no clause reads a role backwards; the theorems are for runs with
it on), and the engine's ABox shortcuts (the `abox_consistency` precheck and
the router's skip of a strictly positive ABox, docs/NOMINALS-CB.md).

Probes (`tools/cb_differential/abox_probes/g1`–`g10`, binary of `f736a38d`,
default and `nominals` routes against `ht_full`, and HermiT 1.4): a label of
an individual reached back through an inverse universal on its successor,
role assertions read by existentials and universals, an inverse role
assertion, a consistent ABox next to TBox subsumptions (classification
unchanged), a transitive role chain of assertions, a disjunctive assertion,
two levels of successors below an individual. All ten agree with `ht_full`
and HermiT (seven inconsistent, three consistent with the same
subsumptions); on `g2` the `nominals` route declines (exit 3, "positive EL
ABox consistency certificate declined") and the default route answers. No
wrong answer.

### 4.21 The engine's ABox shortcuts (`CBAlg/AboxSep.lean`, `NVAboxSep.lean`)

Added 2026-11-28 (tenth session). Item 4 of the work plan.

KM does not always run an ABox through the ground context. Three places
answer without it: the router's `positive_abox_tbox_separable` certificate
(frontend/profile.rs; the ABox is dropped, the ontology reported consistent
and the TBox classification published), the router's
`atomic_class_abox_construct` (one class-name assertion per individual; the
TBox is classified and the ontology reported inconsistent iff an asserted
class is unsatisfiable), and the precheck `frontend/abox_consistency.rs`
(a told clash makes KM report inconsistency at once). The source here is
`FrontSRIQG`'s (`SModelG`: ALCHI axioms, `CAxG` number restrictions, an RBox
of inclusions and chains) with an ABox of class assertions (any concept),
role assertions (named or inverse) and identity assertions (`SModelGA`).

* `sigI`, `sigI_model`: the disjoint union of any family of models is a
  model (the language has no nominal; `≤`, `≥`, functionality and chains
  only look at one component).
* `sep_entails_iff`, `sep_unsat_iff`: with any ABox and identity
  assertions, `A ⊑ B` (and `A ⊑ ⊥`) holds iff the ontology with the ABox is
  inconsistent or the TBox alone entails it (union of an ABox model and a
  TBox countermodel).
* `class_consistent_iff`: with no role assertions (identity assertions only
  `DifferentIndividuals` of two names), consistent iff for every individual
  its asserted concepts are satisfiable together (one component per
  individual); `atomic_consistent_iff`: with one class name per individual,
  iff no asserted class is unsatisfiable.
* `pos_modelA`, `pos_consistentA`, `pos_entails_iff`, `pos_unsat_iff`: when
  every right-hand side and every asserted concept is free of `⊥` and
  negated names in NNF (`PosC`), and the number restrictions are `≥ n r.C ⊑ A`
  with positive `A` or functionality, the full interpretation on any set of
  identity classes (`κ : Ind → E`, `SameIndividual` pairs equal,
  `DifferentIndividuals` pairs distinct) is a model; with functionality `E`
  has one element. This is the router's certificate: complements, `⊥`,
  disjointness and cardinalities excluded, functionality only when no
  identity assertion is present (`nominal_individual` false), and the
  union-find check `identity_constraints_consistent` is the class map.
* `precheck_sound`: the precheck's memberships (`Mem`: asserted class
  names, told named edges through union antecedents and intersection
  consequents, named domains and ranges of asserted roles, `SameIndividual`)
  and disjoint pairs (`Disj`: `A ⊑ ¬B`, `A ⊑ ⊥`, `DisjointClasses` as
  `A ⊓ B ⊑ ⊥`) give only real inconsistencies.
* With the engine's TBox run (`EncHyp`, the hypotheses of
  `km_sriqg_enc_entails_iff`): `km_abox_sep_entails`,
  **`km_pos_abox_entails`**, `km_pos_abox_unsat`,
  **`km_atomic_abox_consistent`**.
* Non-vacuity: `nv_pos_abox` (`A ⊑ ∃r.B`, `∃r.B ⊑ C`, ABox `A(a)`, `r(a,a)`:
  consistent, and the run derives `A ⊑ C`), `nv_atomic_abox` (the SRIQG
  instance of `NVSRIQ` with `A(a)`: inconsistent, from the run),
  `nv_precheck`.

Not modelled: the negative-role-assertion part of the precheck (it needs
nominals: KM encodes `¬R(a,b)` as `{a}(x) ∧ R(x,y) ∧ {b}(y) → ⊥`), Self,
reflexive and symmetric roles and data properties inside the positive
certificate (all are true in the full model and kept by disjoint unions,
but not in the Lean language), the other router families
(`native_bridge_abox_eligible`, the typed-object bridge, the EL
materialisation) which hand the ABox to other procedures.

### 4.22 An RBox with an ABox through the ground context (`CBAlg/GroundSRI.lean`)

Added 2026-11-28 (tenth session). Part of item 2 of the work plan.

KM's clause set for an RBox without number restrictions is equality-free
(`FrontSRIQ.frS`: `Front.tr`'s clauses and the `__ria__`, `__trans__`, `∀`
marker families; chains and transitivity dropped), so the ground context of
section 4.20 applies to it unchanged. `trAS`: the facts `→ A(a)` and
`→ R(a, b)` over KM's symbols. `src_of_kmA`: from a model of the clauses and
the facts, the RBox closure `closeR` is a model of the source and the ABox
(it keeps every concept and only adds role pairs, so the facts stay true);
`kmA_of_src`: a source model extends by the definable markers.
`sri_abox_consistent_iff`, `sri_abox_entails_iff`; generic interning of any
clause list and facts (`finLG`, `finAG`, `kmGRun`); **`km_sri_abox_run_consistent`**,
**`km_sri_abox_run_entails`**: for ALCHI axioms with a mirrored RBox of
chains and transitivity and an ABox of class-name and role assertions,
under the same marker conditions as section 4.18, the ontology is
consistent iff the saturated ground context lacks the empty clause, and
`A ⊑ B` holds iff the ground context holds the empty clause or the query
context of `A` holds the empty clause or `→ B(x)`. Non-vacuity:
`nv_sri_abox` (probe `t1` of `NVSRIQ` with `t(a,b)`, `t(b,c)`, `C(c)`, `A(a)`:
the run reports `A ⊑ D`).

Not covered: number restrictions or identity assertions with the ABox (they
need equality and Nom in the ground context), complex class assertions
(KM's definer for the asserted concept; a fresh name `N ⊑ C` with `N(a)` is
the same in the source, but the clause-level identity with KM's encoding is
not proved).

Probes (`tools/cb_differential/abox_probes/s1`–`s8` for the shortcuts:
functional role with a positive ABox, functional plus `DifferentIndividuals`,
reflexive and transitive roles, an atomic class ABox with an unsatisfiable
class, disjoint asserted classes on different individuals, `SameIndividual`
against `DifferentIndividuals`, Self with a data assertion, domain and
range; `r1`–`r3` for chains, transitivity and inverse chains with role
assertions), current binary: all agree with HermiT 1.4 and `ht_full` on the
default route; the `nominals` route declines `s4` and `r2` (exit 3,
positive EL ABox certificate) and agrees on the rest. No wrong answer.

### 4.23 Nominals of negative polarity, negative role assertions, `DifferentIndividuals` (`CBAlg/NomNeg.lean`, `NVNomNeg.lean`)

Added 2026-11-28 (eleventh session). Items 1 and 3 of the work plan, for
the part that needs no equality.

**KM's encoding** (normalise.rs `q` and `define` for `Concept::Nominal`,
preprocess.rs `nominal_defining_clauses`, `guarded_negative_role_assertions`,
under `KM_NOMINALS`). A nominal `{o}` is the class name `__nom__o` with no
defining clauses of its own; for every such name KM adds DL7 `→ __nom__o(o)`
and DL8 `__nom__o(x) → x ≈ o`. `NegativeObjectPropertyAssertion(R, a, b)`
becomes the guard `__nom__a(x) ∧ R(x, y) ∧ __nom__b(y) → ⊥` with the same
DL7/DL8 pairs for its proxies; `DifferentIndividuals(a, b)` becomes the
ground constraint `a ≈ b → ⊥`.

**Why negative polarity is the easy half.** When every nominal occurs only
negatively in NNF (left-hand sides: `∃r.{o} ⊑ A`, `{o} ⊑ C`, `hasValue` on
the left; `¬{o}` on a right-hand side, e.g. `A ⊑ ∀r.¬{o}`; class assertions
without positive nominals; the guards), no TBox clause has `__nom__o` in its
head. Every head in an ordinary context comes from an ontology head (Hyper),
a successor's head (Pred), a predecessor's head (Succ, the offer), so no
ordinary context ever holds `__nom__o(x)`, and the ground context holds
`__nom__o(t)` only for `t = o` (DL7). DL8 then fires only in the ground
context, at `o`, with head `o ≈ o`, which the engine drops as a tautology
(engine.rs, `s == s in head -> tautology`). No equation is ever derived, so
the constraints `a ≈ b → ⊥` never fire. The engine's run on KM's clauses is
therefore its run on the clauses without DL8 and without the inequality
constraints, which are individual-free: the ground context of section 4.20
applies unchanged. This step is an argument about the engine; since the twelfth
session it is a Lean theorem over a clause language with equality atoms
(`DL8Inert.der_drop`, section 4.24), given the shapes of the rules.

**Proved** (`NomNeg.lean`). Source: ALCHI axioms, class assertions of any
concept, role assertions over named or inverse roles (`FrontABox`), negative
role assertions over named roles, `DifferentIndividuals` pairs of distinct
names, and nominals `{o}`, `o ∈ S`, written as the class name `nom o`
(`nom` injective). `DModelN`: a model of all of it in which `nom o` denotes
exactly `{ind o}`. `SrcNeg`: every `nom o` occurs only negatively in the
NNF of every axiom (`AxNeg`) and of every class assertion, and the
individuals of the negative assertions are in `S`.

* `ext_shrink`, `model_shrink`: shrinking names that occur only negatively
  keeps every concept, every axiom and every class assertion true.
* `nomN_of_clauses`: a model of KM's clauses without DL8 (`trTN`: `trT` and
  the guards) and the facts with DL7 (`trAN`) becomes, with every `nom o`
  shrunk to `{o}` (`shrink`), a model with the nominal semantics; the guard
  at `x = a`, `y = b` gives `¬R(a, b)`. `clauses_of_nomN`: the converse by
  the Skolem expansion.
* `nom_consistent_iff`, `nom_entails_iff` (for class names that are not
  nominals): the clauses without DL8 have exactly the nominal answers.
* `copyI`, `copy_modelN`: one fresh element per individual, a copy of its
  value (a p-morphic preimage; the nominal names denote the fresh
  elements): a model in which distinct individuals denote distinct
  elements. `diff_consistent_iff`, `diff_entails_iff`:
  `DifferentIndividuals` changes no answer.
* **`km_nom_run_consistent`**, **`km_nom_run_entails`**,
  `km_nomD_run_consistent`, `km_nomD_run_entails`: after interning,
  consistency and every subsumption between non-nominal class names are
  read off one run of the engine with the ground context (central strategy,
  engine order in the ordinary contexts, any strict order in the ground
  context), exactly as in section 4.20.
* Non-vacuity (`NVNomNeg.lean`): `nv_nom_bot` (`∃r.{o} ⊑ ⊥` with `r(a, o)`:
  the run's ground context holds the empty clause), `nv_nom_free` (with
  `r(a, a)` it does not), `nv_neg_bot` (`r(a, o)` and `¬r(a, o)`: the guard
  gives the empty clause), `nv_diff_free` (`DifferentIndividuals(a, o)`
  next to `nv_nom_free`).

**A modelling note for this section and section 4.22.** With
`KM_NOMINALS` and a non-empty ABox, preprocess.rs keeps the raw chain and
transitivity clauses (`keep_chains`, so that ground negative assertions see
every entailed edge) next to the marker families. Those clauses are sound
and are not guarded; the Lean run of section 4.22 omits them. The readouts
there stay exact for the engine's final state by the following argument
(not mechanised): the closure conditions of `ClosedGr`/`ClosedG` are per
clause, so a state closed for a larger clause set is closed for the smaller
one, and `ground_complete` applies to any closed state; the extra clauses
only add valid conclusions. Negative role assertions together with chains
or transitivity are covered since the twelfth session (section 4.24,
`NomSRI`: through the guard's automaton family, not the raw clauses).

**Not covered.** Positive nominals (`A ⊑ ∃r.{o}`, `A ⊑ {o}`, enumerations
on the right, `hasValue` on the right): DL8 fires in ordinary contexts and
needs `x ≈ o`, r-Succ, r-Pred, Join and Nom. `SameIndividual` (an equation
in the ground context). Number restrictions or functional roles with an
ABox. Negative role assertions over inverse roles. Nominals as query
classes (`nom o` as `A` or `B`).

**Probes** (`tools/cb_differential/nomneg_probes/nn1`–`nn18`, binary built from
the branch head, engine unchanged since `eb8751f3`, default and `nominals` routes against `ht_full` and HermiT 1.4;
log `$HOME/tmp/cb-algorithm/nomneg-probes.log`): `∃r.{o} ⊑ ⊥` with a role
assertion into `o` and without, `{o} ⊑ C` with a disjoint asserted class,
negative assertions with super- and sub-roles, `hasValue` on the left,
`∃r⁻.{a}` on the left, `∀r.¬{o}`, a negative nominal next to an
existential, `DifferentIndividuals` with negative nominals, and, outside
the theorem, a negative assertion with a positive nominal (`nn6`),
`SameIndividual` (`nn18`), transitivity and a chain with a negative
assertion (`nn10`, `nn13`, `nn15`). The default and `nominals` routes agree
with HermiT on all eighteen. **`ht_full` gives a wrong answer on `nn10` and
`nn13`**: `Trans(r)`, `r(a,b)`, `r(b,c)`, `¬r(a,c)` (and the chain
version `r∘s ⊑ t`, `r(a,b)`, `s(b,c)`, `¬t(a,c)`) are inconsistent (HermiT,
CB), `ht_full` reports them consistent, also with `KM_NOMINALS=1` and with
the Konclude bridge off. Not fixed (the HT route is outside this proof);
recorded here as a counterexample to `ht_full`.

### 4.24 Negative assertions with an RBox, DL8 with equality, `SameIndividual` (`CBAlg/NomSRI.lean`, `NVNomSRI.lean`, `DL8Inert.lean`, `SameInd.lean`, `NVSameInd.lean`)

Added 2026-11-28 (twelfth session). Items 1 (last part) and 2 of the work
plan.

**Negative role assertions with chains and transitivity** (`NomSRI`). The
guard `__nom__a(x) ∧ t(x,y) ∧ __nom__b(y) → ⊥` is literally
`consumer [nom a] [nom b] [] t` (`guard_consumer`), the clause shape the
`__ria__`/`__trans__` families encode, and preprocess.rs runs
`chain_consumer_automaton_clauses` on the guards (`ChainConsumerPass::Abox`).
So the clause set is `frB Tc (mkS encs)` with `Tc = Front.tr ++ guards`
(`tcN`), the facts are the ABox and DL7 (`trASN`), DL8 is dropped. Source
(`SModelN`): ALCHI axioms with nominals only negatively, a mirrored RBox of
chains and transitivity, class-name and role assertions, negative
assertions over any named role, read in the RBox-closed model.
`src_of_kmN` (RBox closure of a model of the clauses, then shrinking the
nominal names: the guard reads the closed roles, so `¬t(a,b)` holds with
every entailed edge), `kmN_of_src` (Skolem expansion; the guards hold;
markers definable for `Tc`), `nsri_consistent_iff`, `nsri_entails_iff`,
**`km_nsri_run_consistent`**, **`km_nsri_run_entails`** (the engine's run
with the ground context, hypotheses as in section 4.22 with `Tc` for
`Front.tr`: every clause of `Tc`, guards included, admitted by `TrAdm`, so a
guard over a non-simple role needs its family). Non-vacuity (`NVNomSRI`):
probe `nn10` (`Trans(r)`, `r(a,b)`, `r(b,c)`, `¬r(a,c)`, guard with a
`__trans__` family): the run's ground context holds the empty clause
(`nv_nsri_bot`); without `r(b,c)` it does not (`nv_nsri_free`);
`nv_nsri_entails`.

The raw chain and transitivity clauses that preprocess.rs keeps in this
mode (`keep_chains`) are not x-centred, so they are outside the Lean clause
language; the theorems are for the run without them. They change no
readout of the engine's final state, by an argument that is not
mechanised: they are true in every RBox-closed model, so every conclusion
they help derive is valid for the source (soundness of the readouts), and
the closure conditions are per clause, so a state closed for the larger
clause set is closed for the smaller one, to which `ground_complete`
applies (completeness). The probes `nn19`–`nn24` (loops of depth one to
three through anonymous elements below an individual: chains
`r∘s∘s⁻∘r⁻ ⊑ t`, `r∘s∘q∘q⁻∘s⁻∘r⁻ ⊑ t`, transitivity with inverse
sub-roles, a loop continuing to a second individual) show the automaton
family doing the work the raw clauses cannot (they see one level below an
individual).

**DL8 is inert, with equality in the model** (`DL8Inert`). A clause
language with atoms `C(t)`, `R(s,t)`, `s ≈ t` over any terms with
individuals; every rule is described by its conclusion (`Inf`): head atoms
of premises under a term map that fixes individuals (Core, Succ, the offer,
r-Succ, Pred, r-Pred, Join cases 1–2), an instantiated ontology clause with
every body atom matched by a premise head and the whole head kept (Hyper in
any context, ground facts), a rule needing a head equation in a premise
(Eq, Factor, Join case 3, the merge rules), Nom (an ontology head equation
whose instance does not end in an individual, as engine.rs fires it on
`y ≈ y`, `y ≈ f(o)`); kept clauses have no `s ≈ s` in the head (`Kept`).
If every ontology clause other than DL8 has only allowed head atoms (no
equation, `__nom__o(t)` only at `t = o`; `OntOK`), then every kept clause
satisfies the same (`der_inv`), no kept clause has a head equation
(`der_no_eq`), DL8 never contributes (its body `__nom__o(σx)` is matched
only at `σx = o`, giving `o ≈ o`, dropped; `dl8_dead`), clauses with an
equation in the body (`a ≈ b → ⊥`) never fire, and every kept clause has
a derivation without DL8 and without them (`der_drop`). Instance
(`nv_der_B`, `nv_inert`): DL7, DL8, `r(a,o)`, `r(x,z) ∧ __nom__o(z) → B(x)`
derive `B(a)` without DL8. What is not mechanised: that the engine's rules
have these shapes (by reading engine.rs; the list above).

**`SameIndividual`** (`SameInd`). engine.rs
`merge_asserted_ground_equalities` merges the unit ground equations by
union-find and renames every individual to its class's least member before
saturation. With a quotient map (`QuotOK`: `SameIndividual` pairs share a
representative, every individual is linked to its own by a chain of
pairs), the ontology with its ABox and identity assertions has exactly the
answers of the renamed ABox and renamed `DifferentIndividuals` pairs, for
the whole source language of section 4.21 (number restrictions included):
`quot_consistent_iff`, `quot_entails_iff`. With an RBox and only
`SameIndividual` pairs, composed with section 4.22:
**`km_same_run_consistent`**, **`km_same_run_entails`**. Non-vacuity:
`nv_quot` (a collapsed `DifferentIndividuals` pair is inconsistent),
`nv_same_run` (probe `t1` with `t(a,b)`, `t(b',c)`, `SameIndividual(b,b')`).

**Probes** (binary `km10`, CB routes `default` and `nominals`, `ht_full`,
HermiT 1.4; logs `$HOME/tmp/cb-algorithm/p12`–`p14`): `nomneg_probes/nn19`–`nn24`
(negative assertions against chain or transitive edges through anonymous
loops; all inconsistent per HermiT): **CB agrees on all six, `ht_full` is
wrong on all six**. `posnom_probes/pn1`–`pn12` (positive nominals: two
existentials into one nominal, `A ⊑ {o}` twice with a disjointness,
`hasValue` with an inverse universal at the nominal, an enumeration
against asserted complements, a conditional nominal label through a
conjunction, a disjunctive filler at a nominal, a class assertion of a
nominal, transitivity through a nominal, inverse-functional into a
nominal, two levels of nominal fillers): all twelve agree with HermiT and
`ht_full`. `same_probes/si1`–`si5` (`SameIndividual` with transitivity and
a universal assertion, with a chain and a negative assertion, functional
roles, a `SameIndividual`/`DifferentIndividuals` cycle, merged labels):
CB agrees with HermiT on all five; **`ht_full` reports `si1` and `si2`
consistent** (HermiT and CB: inconsistent).

### 4.25 `DifferentIndividuals` with an RBox, raw chain clauses, the union, merging nominals (`CBAlg/NomSRIDiff.lean`, `RawChains.lean`, `Composed.lean`, `PosNomMerge.lean`, `NVNomSRIDiff.lean`, `NVComposed.lean`, `NVPosNom.lean`)

Added 2026-11-28 (thirteenth session). Items 2 and 3 of the work plan, and
the semantic half of item 1.

**`DifferentIndividuals` with an RBox** (`NomSRIDiff`). `NomNeg.copyI` pulls
the roles back along the projection `pr`; an inclusion or chain that holds
in the original holds in the copy (`rmodel_copy`), so the copy of a model
of `NomSRI`'s source is a model in which distinct individuals denote
distinct elements (`copy_modelS`). `nsriD_consistent_iff`,
`nsriD_entails_iff`: the pairs change no answer; **`km_nsriD_run_consistent`**,
**`km_nsriD_run_entails`**: the run of section 4.24 reads them off (KM's
constraints `a ≈ b → ⊥` are not in the Lean run; they never fire,
`DL8Inert.der_drop`). Not covered: number restrictions with the pairs (the
copy duplicates successors, so an at-most fails in it).

**Raw chain and transitivity clauses** (`RawChains`). `km ofn` on `nn10`
shows the kept clause `r(x,z1) ∧ r(y,x) → r(y,z1)`; reasoner.rs accepts it
(both body roles touch `x`), so the engine fires it, also on individuals.
Its head joins two neighbours, so it is outside the Lean clause language.
Proved, for any property `P` of interpretations such that every model of
the clauses has a `P`-model with the same concepts and the facts
(`PClosure`): a closed state (`ClosedGr`, `ClosedG`, the shapes) whose
clauses are true in every `P`-model (`ValidGP`, `ValidP`) has the exact
readouts (`stateP_entails_iff`, `stateP_unsat_iff`, **`groundP_consistent_iff`**,
**`groundP_entailsA_iff`**). With `P` the RBox, `closeR` is such a closure
for every clause set the marker encoding admits (`rbox_closure`), and the
raw clause fired on `P`-valid role units gives a `P`-valid unit
(`rawG_valid`); conclusions of the Lean rules are valid, hence `P`-valid
(`validGP_of`). What stays an argument in words: that the engine's final
state, projected to the clauses without atoms outside the Lean language, is
closed for the Lean clause set (a rule instance whose premises are in the
projection has its conclusion, or a subsuming clause, in the state, and a
clause that subsumes a projected one is projected). Non-vacuity on `nn10`
(`nv_raw_closure`, `nv_raw_unit`: the raw clause on `r(a,b)`, `r(b,c)`
gives `r(a,c)`).

**One statement over the union** (`Composed`). `Src`: TBox, number
restrictions, RBox, ABox, the individuals used as nominals, negative role
assertions, `DifferentIndividuals`; `FModel` is the one source semantics.
`route`: the CB TBox run when there is no individual anywhere
(`TBoxOnly`), the `nominals` ground run otherwise (the router's rule,
docs/NOMINALS-CB.md). `kmConsistent`, `kmEntails`: KM's readout of the
chosen run (the TBox run with the engine's order and the central strategy,
`rustSetupE`; the ground run `kmGRun`). **`km_composed_consistent`**,
**`km_composed_entails`**: exact on every source whose route's hypotheses
hold (`TBoxHyp`: those of `km_sriqg_enc_*`; `GroundHyp`: those of
`km_nsriD_run_*`, with no number restrictions). Non-vacuity: the SRIQG
instance of `NVSRIQ` on the TBox route (`nv_composed_tbox`: the readout
gives `0 ⊑ 1`), `nn10` with three `DifferentIndividuals` pairs on the
ground route (`nv_composed_ground`: inconsistent, and the readout says so).
Not in the union: positive nominals, number restrictions with an ABox,
`SameIndividual` (proved separately, section 4.24), the ABox shortcuts of
section 4.21 (their readouts are TBox runs; a third route would add them),
Self, data properties.

**Positive nominals: the merging step** (`PosNomMerge`). The quotient of a
model by an equivalence that preserves every concept is a model in which
every element keeps its concepts (`gext_quot`, `quot_model`; ALCHI axioms
with role inclusions and inverses). For nominals of any polarity, a model
of the clauses without DL8 (nominal names as plain names, DL7, KM's guards
for negative assertions; `Model8`) in which all elements of each nominal
name have the same concepts (`Uniform`) becomes a model with the nominal
semantics by merging each nominal name into one element (`merge_modelN`);
conversely a nominal model is such a model (`model8_of_N`).
**`posnom_consistent_iff`**, **`posnom_entails_iff`**: the ontology with
nominals has exactly the answers of the DL8-free semantics over uniform
models. Non-vacuity on the `nom1` witness (`A ⊑ ∃r.({o} ⊓ B)`,
`A ⊑ ∃r.({o} ⊓ C)`, `B ⊓ C ⊑ E`, `∃r.E ⊑ G`): `A ⊑ G` holds
(`nv_nom1_entails`, `nv_nom1_8`), and a non-uniform model of the DL8-free
clauses refutes it (`nv_nom1_nonuniform`), so uniformity is the whole
content of DL8 here. **What is still missing for positive nominals**: the
engine-side model construction, i.e. from a closed state with r-Succ,
r-Pred and Join, a model of the DL8-free clauses in which every element
whose context derives `x ≈ o` has exactly the concepts of `o`. It needs the
context clause language with individual terms (section 6, item 11 (a)–(b));
`merge_modelN` is step (c). Not covered by the merging lemma: chains (the
quotient of a chain-closed model need not be chain-closed; `closeR` after
merging changes concepts), number restrictions (merging changes counts; Nom
is the calculus's answer).

**Probes** (`tools/cb_differential/diffr_probes/`, binary `km10`, engine
unchanged; log `$HOME/tmp/cb-algorithm/p15.log`): `dr1` (transitivity,
`DifferentIndividuals(a,b,c)`, `¬r(c,a)`: consistent), `dr2` (chain
`r∘s ⊑ t`, `DifferentIndividuals`, `¬t(a,c)`: inconsistent), `dr3`
(transitivity with `∀r.¬{c}` and `DifferentIndividuals(a,c)`:
inconsistent), `dr4` (consistent, with subsumptions), `pn13` (the `nom1`
pattern with a transitive role: `A ⊑ G`), `pn14` (`A ⊑ {o}`, `B ⊑ {o}` with
asserted members: `A ≡ B`). CB (default and `nominals`) agrees with HermiT
on all six; **`ht_full` reports `dr2` consistent** (HermiT and CB:
inconsistent), the same failure class as `nn13`.

### 4.26 Positive nominals by labels; `SameIndividual` and the shortcut in the union (`CBAlg/PosNomShallow.lean`, `ComposedI.lean`, `NVPosNomS.lean`, `NVComposedI.lean`)

Added 2026-11-28 (fourteenth session). Items 1 (partly) and 3 of the work
plan.

**Names suffice for KM's normal form** (`PosNomShallow`). `IsBool`: a
Boolean combination of names; `UpC`: positive combinations of Boolean
concepts and existentials; `ShallowAx`: `C ⊑ E` with `C` Boolean and `E`
in `UpC` or `∀R.F` (`F` Boolean), or `∃R.F ⊑ E` (`F` Boolean, `E` in
`UpC`), or a role inclusion. These are the shapes KM's definers produce. A
quotient by an equivalence that preserves concept names (`PresA`) keeps
Boolean concepts exactly (`gext_quot_bool`), keeps `UpC` concepts upwards
(`gext_quot_up`), and is a model of shallow axioms (`quot_modelS`; the
`∀` head uses that the Boolean body holds at every member, the `∃` body
that it holds at one member). With `AUniform` (all elements of each
`nom o` have the same names), merging gives the nominal semantics
(`merge_modelNS`, class assertions in `UpC`), so
**`posnomS_consistent_iff`**, **`posnomS_entails_iff`**: for shallow
axioms, nominals of any polarity have exactly the answers of the DL8-free
clauses over name-uniform models. Non-vacuity: `nom1` is shallow
(`nv_nom1_shallow`, `nv_nom1_8A`); its countermodel is not name-uniform
(`nv_nom1_not_aUniform`); name-uniformity is strictly weaker than
uniformity (`nv_aUniform_strict`). Not covered: `∀` in a body, two `∀` or
`∀` with other disjuncts in a head (the members may satisfy different
disjuncts), chains, number restrictions.

**What the engine does with a positive nominal** (read from engine.rs,
checked on `pn1` with `km ofn`). `A ⊑ ∃r.({o} ⊓ B)` is clausified with a
definer `Q_1` (`Q_1 → B`, `Q_1 → __nom__o`), DL7 `→ __nom__o(o)` and DL8
`__nom__o(x) → x ≈ o`. The successor context of `f_Q_0(x)` derives
`→ x ≈ o`; Pred carries it as `f(x) ≈ o` (engine.rs, the Pr extension,
`PredClause`), the predecessor's Eq rule rewrites `f(x)` to `o` in its
clauses, so `r(x, f(x))` and `Q_1(f(x))` become the ground atoms `r(x, o)`,
`Q_1(o)`, which r-Succ pushes as hypotheses to the ground context; its
conclusions return by r-Pred. So in the paper's model the successor along
`f` **is** `o` (redirection), not a separate element merged later. Three
engine departures from the paper that the engine-side proof must cover:
(i) **merge hypotheses** (`merge_hypotheses`): a query context whose
element may be `o` (a body-free `⊤ → Δ ∨ x ≈ o`) pushes `K(o) → K(o)` for
its core `K` to the ground context; the paper gives query clauses their
own contexts instead; (ii) **forced domain singleton**
(`forced_domain_singleton`, `⊤ ⊑ {o}`); (iii) Nom with `K + K''`
additional nominals (docs/NOMINALS-CB.md). The single-firing soundness of
Join (both cases), the r-Succ tautology, r-Pred and Nom is proved at the
level of KM's integer terms in `lean/ContextCalculus/Nominals.lean`
(`join_sound`, `join3_sound`, `rsucc_taut_sound`, `rpred_label_sound`,
`nom_sound`, `nom_cover`); termination is an argument in words, not a theorem here: the terms are those of
the input plus at most `KM_NOM_BUDGET` additional nominals, so the clause
universe is finite. The completeness half, a model of the DL8-free clauses
in which every element whose context derives `x ≈ o` has the label of `o`
(now enough by `posnomS_*`), is **not** done: it needs the context clause
language with individual terms and the redirection of Skolem successors
that the ground context's candidate model must agree with.

**`SameIndividual` and the shortcut in the union** (`ComposedI`). `SrcI`:
a `Src` with `SameIndividual` pairs; `FModelI`: `FModel` with the pairs.
`renS ρ`: rename the ABox, the negative assertions and the
`DifferentIndividuals` pairs; `RepOK ρ`: pairs share a representative,
every individual is linked to its representative by pairs, and every
nominal individual is its own representative. `fconsistentI_iff`,
`fentailsI_iff`: the renamed source has the same answers. `PosOK`: no
nominal individuals, negative assertions or `DifferentIndividuals`, a
positive TBox (`PosAx`), at-least restrictions with positive left sides
(`PosX False`), positive class assertions; then the source is consistent
(`pos_fconsistentI`) and its subsumptions are the TBox's
(`pos_fentailsI`). `routeI`: TBox run when no individual and no pair
occurs, the shortcut under `PosOK`, the ground run of `renS ρ s` otherwise.
**`km_composedI_consistent`**, **`km_composedI_entails`**: exact readouts
of the chosen route under that route's hypotheses (`TBoxHyp`, `GroundHyp`
of `Composed`, on the renamed source). Model details: with only
`SameIndividual` pairs the renamed source has no individual and the Lean
pipeline reads the TBox run where KM runs the ground context (both exact);
a `DifferentIndividuals` pair collapsed by the renaming is excluded by
`GroundHyp.diff` (KM emits the empty clause; not modelled); two nominal
individuals in one `SameIndividual` class are excluded by `RepOK.fixS`
(probe `pn20` covers that case against HermiT only). Non-vacuity:
`nv_composedI_skip` (`A(a)`, `r(a, b)`, `SameIndividual(a, b)`, map
`b ↦ a`: the shortcut, consistent), `nv_composedI_tbox` (the SRIQG
instance through the extended statement gives `0 ⊑ 1`).

**Probes** (binary `target-fast`, engine unchanged; logs
`$HOME/tmp/cb-algorithm/p16/probes.log`, `p17/probes.log`):
`posnom_probes/pn15` (a disjunction at `o` resolved by a second nominal
successor: `K ⊑ W`), `pn16` (an inverse existential at `o`: `K ⊑ V`, not
`B ⊑ V`), `pn17` (enumeration `{o} ⊔ {p}`), `pn18` (ABox member forced into
`{o} ⊓ B` and `{o} ⊓ ¬B`: inconsistent), `pn19` (transitivity through `o`),
`pn20` (`SameIndividual(o, p)` with the `nom1` pattern split over `o` and
`p`: `A ⊑ G`); `same_probes/cs1`–`cs4` (`SameIndividual` with a positive
ABox, with a functional role, against `DifferentIndividuals`, with
transitivity). The default route and `nominals` agree with HermiT on all
ten where they answer; `nominals` refuses `cs1` and `cs4` (`positive EL
ABox consistency certificate declined`); `ht_full` agrees on all.

### 4.27 Positive nominals from a closed state; identity cases (`CBAlg/PosNomForest.lean`, `PosNomRun.lean`, `SameNom.lean`, `NVPosNomForest.lean`, `NVSameNom.lean`)

Added 2026-11-28 (fifteenth session). Items 1 (partly), 3 and the
deviations (ii) and (iii) of section 4.26.

**The engine-side model, reduced to one condition** (`PosNomForest`). In
the forest of `Forest.lean` a child's concept atoms `B(x)` are interface
atoms fixed by the parent's `B(f_i(x))` (`childF_iff`), so an element of
`nom o` has the parent's view of its successor as its names. `SyncOK st ord
J0 T nom S` says: (root) a root `o'` in `nom o` has the names of `o`;
(rootSucc) if `J0 o'` makes `nom o(f_i(x))` true, its `B(f_i(x))` are the
names of `o`; (ctx) the same for every model `J` that is `Good` for a
context in `T`. **`forest_names`**, **`forest_aUni`**: under `ForestOK` and
`SyncOK`, every element of `nom o` has the names of `o`, so the forest model
is name-uniform (`AUniC`). `sync_ctx_of_clauses`: (ctx) holds when every
context holds the sync clauses `nom o(f_i) → B(f_i)` (for `B(o)` true in the
ground model) and `nom o(f_i) ∧ B(f_i) → ⊥` (otherwise); these are the Lean
image of what the engine's Eq rewrite `f(x) ↦ o` and Join with the ground
context's facts produce. **`ground_complete_uni`**: `ground_complete` with a
name-uniform model. The validity hypothesis of the readout is weakened to
`ValidN` (true in the Skolem expansion of every model with the nominal
semantics; implied by DL8-free validity, `validN_of_validG`), which admits
the clauses the engine derives with `f(x) ≈ o`. **`posnom_ground_consistent_iff`**:
for shallow axioms (`ShallowAx`), `UpC` class assertions, no negative role
assertions, a closed ground state on KM's clauses `trT`, `trAN` (DL7, no
DL8) with `SyncOK`: `DConsistentN ↔ ⊥ ∉ g.S`. `entailsN_iff_fresh`:
`A ⊑ B` iff the source with `(A ⊓ ¬B)(q)`, `q` fresh, is inconsistent; so
**`posnom_ground_entails_iff`** reads `A ⊑ B` from a ground run on the
extended ABox. This is the Lean route; KM answers class queries from query
contexts and adds merge hypotheses `K(o) → K(o)` (deviation (i)); a theorem
for that route is not done. `PosNomRun.gsat_consistentU_iff`: the same for
one saturated run of `GroundProc` (`gsaturate`, every closure condition
discharged except `SyncOK`), over name-uniform clause models
(`ConsistentAU`); `consistentAU_iff_N` identifies those with the nominal
semantics.

What is still assumed: `SyncOK` itself. The Lean model has no equality in
the ground context and no individual terms in ordinary contexts, so it
cannot derive it, and it does not follow from closure: `nv_sync_fails`
(facts `{o₀}(o₁)`, `B(o₁)`, the pattern of `ClassAssertion({o}, a)`) is a
closed state violating it. The engine handles that case with Eq (`o₁ ≈ o₀`)
in the ground context, which is item 2 of the plan (number restrictions,
equality and Nom in the ground context) and is not modelled.

**Termination with the nominal budget.** `GroundProc.gsaturate_fixed` holds
for every finite type of individuals, hence for the input individuals plus
a finite block of additional nominals (`KM_NOM_BUDGET`); the clause universe
is finite and the run reaches a fixed point after `gbound` rounds. The Nom
rule itself is not in the Lean run; its single firings (with `K + K''`
additional nominals, deviation (iii)) are sound by `Nominals.nom_sound`,
`nom_cover`.

**Identity assertions** (`SameNom`). `collapsed_diff_inconsistent`,
`collapsed_diff_entails`: if the representative map collapses a
`DifferentIndividuals` pair, the source has no model (KM's empty clause is
exact). `RepN` drops `RepOK.fixS`: a nominal's representative is a nominal
and representatives are fixed. `renN`: the renamed source with the
representatives as the nominals and `nom p ≡ nom (ρ p)` for the others
(the engine's renaming turns DL7 and DL8 of `p` into `→ nom p(o)`,
`nom p(x) → x ≈ o`). **`fconsistentN_iff`**, **`fentailsN_iff`**: exact.
The equivalences are positive occurrences of nominal names, so the renamed
source falls under the positive-nominal statement above, not under the
negative-polarity ground route of `Composed`. **One-element domain**
(deviation (ii)): `Forced` is the engine's Horn closure from `⊤`; if the
Horn clauses and the merge clause `B₁(x) ∧ … → x ≈ o` are valid for the
source and the closure contains the merge body, every element of every
model is `ind o` (`forced_singleton`), so the units `a ≈ o` the engine adds
are entailed and adding them as `SameIndividual` pairs changes no answer
(`singleton_consistent_iff`, `singleton_entails_iff`).

**Non-vacuity.** `nv_ground_uni`: a closed ground state with two roots in
`nom 0` meets every hypothesis of `ground_complete_uni`, including
`SyncOK.root` with a second element. `nv_sync_fails` (above). `nv_collapsed`
(`SameIndividual(a, b)`, `DifferentIndividuals(a, b)`); `nv_repN`,
`nv_not_repOK`, `nv_merged_entails` (`SameIndividual(o₀, o₁)` with
`{o₀} ⊑ B` gives `{o₁} ⊑ B`; `RepOK` fails, `RepN` holds); `nv_singleton`
(`⊤ ⊑ A`, `A ⊑ {o}`, `A(a)`: `a = o` in every model).

**Probes** (`tools/cb_differential/samenom_probes/sn1`–`sn8`, binary
`target-fast`, engine unchanged, log `$HOME/tmp/cb-algorithm/p18/probes.log`):
merged nominals with an existential (`sn1`, `sn8`), `⊤ ⊑ {o}` with an ABox
(`sn2`), collapsed `DifferentIndividuals` between named and nominal
individuals (`sn3`, `sn6`), `{o}(a)` with a nominal consumer (`sn4`, the
`nv_sync_fails` pattern), a functional role merging an ABox successor into
a nominal (`sn5`), `⊤ ⊑ {o, p}` with `DifferentIndividuals` (`sn7`). The
default and `nominals` routes agree with `ht_full` and HermiT on all eight.

### 4.28 Individual terms in ordinary contexts; redirection instead of `SyncOK` (`CBAlg/SyncEq.lean`)

Added 2026-11-28 (sixteenth session). Item 1 of the work plan, partly.

**The extended language.** `XA`: the atoms `LA` of an ordinary context
plus ground concept atoms `B(o)`, role atoms `r(x, o)`, `r(o, x)` and
equalities `f_i(x) ≈ o`. `rwA ρ`: the Eq rewrite of every position
`f_i(x)` with `ρ i = some o` to `o` (the engine's order has `f(x) ≻ o`, so
Eq rewrites only this way). `eqDL8 nom ρ c`: the clause the engine derives
from a context clause `c` by Pred of DL8 (`nom o(f_i(x)) → f_i(x) ≈ o`,
KM's `Pr` extension) and one Eq step per rewritten position, the equality
resolved against the DL8 clause: `⋀ nom (ρ i)(f_i(x)) ∧ ρ(body) →
ρ(head)`. `EqDL8Cl`: the extended clause set `SE` of the context subsumes
`eqDL8 nom ρ c` for every clause `c` and every `ρ`. `AgreeX J J0 V`: the
extended valuation `V` agrees with the candidate model `J` on `LA` atoms
and with the ground context's model `J0` on `B(o)`.

**`redir_sat`**: under `EqDL8Cl`, `AgreeX` and `V` satisfying `SE`, for
every `ρ` that redirects only successors that `J` puts into the nominal
(`RedirOK`), the valuation `a ↦ V (rwA ρ a)` satisfies every clause of the
context. `redir_conc`: in particular a unit `→ B(f_i)` gives `B(o)` in the
ground model when `f_i(x)` is in `{o}`.

**`SyncOK` does not follow** (`nv_sync_not_derivable`). One context with
clauses `→ {o}(f)` and `→ B(f) ∨ C(f)`, order `C(f) ≺ B(f)`; the
candidate model picks `B(f)`; the ground context's model has `{o}(o)` and
`C(o)`, not `B(o)`; `SE` holds the context's clauses and their Eq/DL8
images `{o}(f) → {o}(o)`, `{o}(f) → B(o) ∨ C(o)`; `V` (the candidate model
plus the ground model) satisfies `SE`. All hypotheses of `redir_sat` hold
(`nv_redir`: the redirected valuation reads `C`, not `B`, at the
successor), but `SyncOK.ctx` fails at `B`. The successor element of the
forest of `PosNomForest` therefore need not have the names of `o` in any
engine state; what the rules give is that the clauses hold when the
successor **is** `o`. (`SyncOK.rootSucc` fails the same way at a root's
successor, argued from the same clauses in the ground context but not
formalised, and `SyncOK.root` by `nv_sync_fails`.) The instance is one
context with its candidate model, closed under the modelled Eq/DL8 rules;
it is not embedded in a full `ClosedG` state (Succ would add a successor
context for `f`, whose clauses do not touch the names at issue). The readouts of
section 4.27 stay correct as conditional theorems, but their hypothesis
is not met by the engine's states in general; they apply where no
candidate model puts a successor into a nominal with a choice that the
ground context makes differently (for example Horn ontologies whose
ground context derives the same names; not formalised).

**Ground agreement from residues** (`agree_of_residue`). If the bodies of
the extended clauses have no ground atoms (true for Sequoia contexts,
whose bodies are over `x` and the predecessor `y`) and every extended clause whose body holds
either has a true non-ground head atom or has its ground head part in the
ground context (modulo subsumption), then the extended valuation with the
ground atoms read in the ground context's candidate model `Jr` satisfies
every extended clause. The residue condition is what the paper's r-Succ
(the hypotheses `A → A` pushed by realised contexts) and r-Pred must
establish; with the hypothesis-free `Jr` of `Ground.lean` it is false in
general (a realised context `A` with `A ⊑ ∃r.({o} ⊓ B)` needs `B(o)`,
which the ground context derives only from the hypothesis), so the ground
context's model must be chosen against the hypotheses of the realised
contexts. Not done.

**What a completeness proof needs from here** (in order): (R1) the local
redirection, done (`redir_sat`); (R2) ground agreement: a ground model that
satisfies the residues of every realised context, from r-Succ and r-Pred
(the paper's construction of the model of `v_r`); (R3) the predecessor side
at `o`: Hyper at `x` with `y = o` over ground facts (`∃r.F ⊑ E` with `F(o)`
true in the ground context; Join with r-Pred'ed facts) and the inverse
side (`r(y, o)` hypotheses, `B(y)` conclusions); (R4) a forest whose
successors in `{o}` are the root `o` (redirected edges) and its model
proof. Then name-uniformity is not needed: the redirected model has the
nominal semantics directly.

**Non-vacuity.** `nv_redir`, `nv_redir_conc` (the instance above),
`nv_agree_residue` (the ground state of `NVPosNomForest` holds the residue
`→ {o₀}(o₀)`).

**Probes** (`tools/cb_differential/sync_probes/sy1`–`sy8`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, log `$HOME/tmp/cb-algorithm/s16/probes.log`): a nominal reached
through an ABox individual's successor (`sy1`: inconsistent; `sy2`, `sy3`
with a disjunction), the same without an ABox (`sy4`), with an inverse role
(`sy5`), the pattern of `nv_sync_not_derivable` (`sy6`: `A ⊑ ∃r.({o} ⊓ (B ⊔
C))`, `C(o)`, so `A ⊑ ∃r.C` and not `o ∈ B`), names of `o` read through
the successor (`sy7`: `A ⊑ ∃r.(C ⊓ B)`), and a nominal two steps down
(`sy8`). Default and `nominals` routes agree with `ht_full` and HermiT 1.4
on all eight.

### 4.29 The redirected model; the local obligations from closure (`CBAlg/Redirect.lean`, `RedirectLoc.lean`, `RedirectInv.lean`, `NVRedirect.lean`, `NVRedirectInv.lean`)

Added 2026-11-28 (seventeenth session). Plan steps R4 (done, over an
abstract realisation), R3 (reduced to closure conditions), R2 (reduced, not
discharged).

**The model** (`Redirect`). A realisation (`Real`) is a type of elements
with, for each element, an extended valuation `V e` over the atoms `XA` of
section 4.28, a redirection `ρ e` (`f_i ↦ o`), children `next e i`, the
individuals `ind o`, and a ground model `gc`, `gr`. The interpretation
`Real.interp`: `B` holds at `e` iff `V e (B(x))`; `f_i(e)` is `ind o` when
`ρ e i = some o` and `next e i` otherwise; `R(a, b)` holds iff the parent's
`R(x, f_i(x))` / `R(f_i(x), x)` says so towards a non-redirected child, or the
non-individual end has the ground role atom `R(x, o)` / `R(o, x)`.
**`redirect_model`**: for clauses of shape `RShape` (guarded, one
neighbour variable, one body role atom, no Skolem head next to a neighbour:
KM's normal form without number restrictions, the ∀, ∃-left, role-inclusion
and existential clauses) and a realisation meeting `RealOK`, the
interpretation is a model of the clauses, `{o}` denotes exactly `ind o`, and
the individuals carry the ground model. No name-uniformity is used; the
successor in `{o}` **is** `o`. `RealOK` lists the obligations:

| field | content | from the engine's rules |
|---|---|---|
| `gnd`, `rootC`, `rootRo`, `rootRi` | every element reads ground atoms in the ground model; individuals carry it | R2, open |
| `ifc` | a child's `x`/`y` atoms are the parent's view | Succ/Pred, as in `Forest.lean` |
| `nomExact`, `nonRoot` | the ground model merges no individuals; no non-individual element is in a nominal | open (Eq between individuals; merge clauses of query contexts) |
| `loc` | instances with the centre at the element, the neighbour at `y`, a non-redirected `f_i(x)` or an individual | `loc_of_closed` + `locO_of_closed` |
| `inv` | instances with the centre at an individual and the neighbour at the element | `inv_of_closed` |

**`loc` from closure** (`RedirectLoc`). `inst_sat_redir`: Hyper closure and
the supports of a `Good` model `J` give every instance with an interface
body in any valuation `W` that satisfies the context's clauses and agrees with
`J` on interface atoms, if interface atoms lie below successor atoms in the
order (true for calc.rs `lteq`, which compares terms first, `f(x) ≻ x ≻ y`).
With `W = V ∘ rwA ρ` (which satisfies the clauses by `redir_sat`) this gives
the neighbour-free instances read at `o` (`A(x) → B(f(x)) ∨ C(f(x))` with
`f(x)` redirected). `loc_of`, **`loc_of_closed`**: `RealOK.loc` at an element
realised by a closed context with a `Good` model, from `ClosedG`,
`EqDL8Cl`, `AgreeX`, `V ⊨ SE`, and the individual-neighbour instances.

**`inv` and the individual-neighbour instances from closure**
(`RedirectInv`). `hyper_sat_gen`: generic hyperresolution over any atom type
with a set of free atoms kept in the resolvent's body. `InvCl`: the extended
clauses of a context subsume the resolvent of every inverse instance (centre
`o`, neighbour the element) against supporting premises, ground body atoms
kept (the composite of r-Succ of `R(x, o)` / `R(o, x)`, Hyper in the ground
context with the centre at `o`, and r-Pred, which copies ground body atoms
verbatim). **`inv_of_closed`**: `InvCl`, `V ⊨ SE` and supports of the true
non-ground atoms give `RealOK.inv`. `LocOCl`, **`locO_of_closed`**: the same
for Hyper in the context with `z ↦ o` (engine.rs `unify` binds a neighbour
variable to any term of a maximal head atom, individuals included); here
ground body atoms need premises (Join, r-Pred with `n = 0`).

**What is still assumed, in plain words.** (a) Ground agreement (R2): every
element's extended valuation reads ground atoms as the ground model does,
and every true ground atom an element uses has a supporting clause in its
context. The paper gets this by deciding all ground atoms from the query
context's model (`Γ_o = Ω ∩ R_c`) and pushing ground heads up by Pred
(ground atoms are predecessor triggers), with r-Pred (`n = 0`) copying root
clauses into every context; KM restricts the copy by the announcement guard
and the demand-gated offers (docs/NOMINALS-CB.md sections 9, 14), whose
completeness is argued there, not proved. (b) The combined closure steps
`InvCl` and `LocOCl` are statements about the extended clause set; the
engine reaches them through r-Succ (with condition (*) and the coverage
check `rsucc_covered`), so a refinement proof that it does is open.
(c) An instantiation of `Real` with the forest of a closed state (elements =
non-redirected paths of `Forest.lean`, `V` = local model plus ground model)
is not written: it needs (a). (d) Eq between individuals and `nonRoot` for
query contexts with merge clauses (deviation (i) of section 4.26).

**Non-vacuity.** `nv_redirect_model` (`NVRedirect`): the `sy6` pattern
(`A ⊑ ∃r.({o} ⊓ (B ⊔ C))`, `C(o)`) with `{o} ⊑ ∀r⁻.D`; the element's own
valuation chooses `B` at the successor (so `SyncOK` fails), every hypothesis
of `redirect_model` holds, the successor is `o` (in `C`, not in `B`), and the
element is in `D` through `RealOK.inv`. `nv_inv_closed` (`NVRedirectInv`):
the same element's extended clauses (units, `{o}(o) → D(x)`, `A(o) → ⊥`)
meet `InvCl`, and `inv_of_closed` derives the inverse obligation.

**Probes** (`tools/cb_differential/redirect_probes/rd1`–`rd8`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, log `$HOME/tmp/cb-algorithm/s17/probes.log`): `∀r⁻.(B ⊔ C)` at a
nominal reached by an existential (`rd1`), a ground fact read by the sender
through `∃r.F ⊑ E` (`rd2`, the `LocOCl` step), two senders constraining the
same nominal (`rd3`), disjunctive names at the nominal with inverse
universals (`rd4`), two ABox senders forcing contradictory names at `o`
(`rd5`, inconsistent), an inverse through a role inclusion (`rd6`), a nominal
two steps down with a double inverse universal (`rd7`), and a ground
successor in a nominal (`rd8`, the redirection at an individual). Default and
`nominals` routes agree with `ht_full` and HermiT 1.4 on all eight.

### 4.30 Ground agreement down a tree; the inverse obligation from the separate rules (`CBAlg/GroundAgree.lean`, `GroundRules.lean`, `NVGroundAgree.lean`, `NVGroundRules.lean`)

Added 2026-11-28 (eighteenth session). Plan step R2 (reduced to the root
and to `deliver` over extended atoms) and work item 2 for `InvCl`.

**The paper's choice of ground atoms.** arXiv:1805.01396, appendix C.2–C.3:
`Ω` is the set of ground atoms, `Γ_o = Ω ∩ R_c` those true in the model
fragment of the query element `c`, and condition L4 asks every other model
fragment to take `Γ_t ∩ Ω = Γ_o`, `Δ_t ∩ Ω = Ω \ Γ_o`: the ground atoms are
hypotheses (true) or part of the refuted head (false) of every element below
`c`, fixed from above like the predecessor's atoms. The Lean statement does
the same with the candidate model over an interface (`Exchange.ItrueOver`).

* `local_satG`, `produced_suppG`: `Completeness.local_sat` and
  `produced_supp` for any atom type.
* `upX i` (the Pred substitution `{y ↦ x, x ↦ f_i(x)}` on extended atoms,
  ground atoms unchanged), `IfcX` (interface of a successor: function-free
  local atoms and ground atoms), `childVal i Vp` (the interface read in the
  parent), `GoodX` (satisfies the clauses, supports the true non-ground
  atoms).
* `PredGCl`: Pred with ground atoms. For every interface clause of the child
  and every choice of premises in the parent for the non-ground atoms of its
  body and of the child's core, the parent subsumes the resolvent, ground
  body atoms copied verbatim and ground head atoms kept (Pred and r-Pred of
  the paper's Table 2; ground atoms are predecessor triggers).
* **`ifc_of_pred`**: under `PredGCl` and a `GoodX` parent whose valuation
  makes the child's core true, every interface clause of the child holds
  under `childVal`.
* **`ground_step`**: the child's candidate model over `childVal` satisfies
  the child's clauses, agrees with the parent on the interface (so on every
  ground atom), and is `GoodX`, given the order conditions (`LowerSet` of the
  interface, heads ordered by the rank), bodies in the interface, and supports
  of the child's true non-ground interface atoms (`hifcSupp`, the `deliver`
  step of `Completeness.lean`, not re-proved over extended atoms).
* **`ground_tree`**, **`ground_forest`**: by induction on depth, every element
  of a forest whose non-root valuations are these candidate models and whose
  roots are `GoodX` and read `G` is `GoodX` and reads `G`. For the query
  context `G` is its own model's ground part. This discharges `RealOK.gnd` and
  the hypotheses `V ⊨ SE` and (for non-ground atoms) the supports of
  `loc_of_closed`, `inv_of_closed`.
* **`locOG_of_closed`**: `locO_of_closed` where a true ground body atom of an
  individual-neighbour instance needs either a support or only a hypothesis
  `B(o) → B(o)` in the context (KM's offers of individual labels,
  docs/NOMINALS-CB.md sections 13–14). Hyper with that hypothesis as premise
  keeps `B(o)` in the conclusion's body, so the composite equals the one with
  `B(o)` free. Supports are needed of non-ground atoms only, which
  `ground_forest` gives.

**The rules behind `InvCl`** (`GroundRules`). The ground context's clauses
are written in the sender's coordinates (`Sr`, its `y` as the sender's
`x`).

* `StarOK eqA S c a`: condition (*) of r-Succ for the premise `c` with
  trigger `a` (no clause with body inside `c`'s body and head inside `c`'s
  other head atoms plus equality literals; `eqA` stands for `x ≈ o`, `y ≈ o`,
  `x ≈ y`, which the extended language `XA` does not yet have).
  **`star_of_supp`**: a support meets (*) when the valuation makes no
  equality literal true, i.e. at an element that is not merged with an
  individual or its predecessor (the merged case is the query-context route
  with merge hypotheses, open).
* `RSuccCl` (r-Succ: a maximal trigger `B(x)`, `R(x, o)`, `R(o, x)` of a
  clause meeting (*) has its hypothesis in `Sr`), `HyperCl` (Hyper in the
  ground context for an instance, ground atoms kept), `RPredCl` (r-Pred back
  against premises meeting (*), ground body atoms verbatim).
* **`invCl_of_rules`**: the three closures give `InvCl`'s composite for
  premises meeting (*). **`inv_of_rules`**: `RealOK.inv` at a `GoodX`
  element with no true equality literal from `RSuccCl`, `HyperCl`, `RPredCl`.
  `hyper_sat_supp` is `hyper_sat_gen` with the closure used only for
  supports.

**What is still assumed, in plain words.** (a) The root side: the ground
context's own clauses must hold in `G` (the individuals carry `G`). The
paper copies every ground clause of the ground context into the query
context (r-Pred, `n = 0`), so the query model satisfies it. KM copies only
clauses over individuals the receiver announced (and, under R3, ground
equalities with one announced side); its argument is the projection
property of section 9 of docs/NOMINALS-CB.md (`exchange_refutation_complete`:
the announced-interface atoms form a lower set under R2), which is proved
for the propositional exchange and not lifted to this setting. (b) Below the
root, supports of true non-ground interface atoms (`deliver` over `XA`).
(c) Interface atoms lowest in each successor's order (the paper's O2; KM's
R2 regime and the Sequoia order, not checked in Lean). (d) In the ground
context's Hyper, ground body atoms are kept, which is Hyper with hypothesis
premises `B(o) → B(o)`; ground premises with bodies are not modelled.
(e) `LocOCl` is the engine's Hyper with `z ↦ o` directly (engine.rs `unify`);
the demand gate decides whether the hypothesis `B(o) → B(o)` that
`locOG_of_closed` asks for is present, which is argued in
docs/NOMINALS-CB.md section 14.2, not proved. (f) The realisation of section
4.29 from the forest of a closed state is still not written; (a)–(c) are
what it needs for `gnd`.

**Non-vacuity.** `nv_ground_step`, `nv_ground_forest` (`NVGroundAgree`):
the root holds `→ B(o)` and `B(o) → B(x)`, the child the r-Pred copy
`B(o) → B(y)` with a ground body atom; every hypothesis holds and the
child's candidate model reads `B(o)` true and makes `B(y)` true.
`nv_locOG`, `nv_locOG_body`: `∃r.F ⊑ E` at an element with `r(x, o)`, the
offered hypothesis `F(o) → F(o)` and the Hyper conclusion `F(o) → E(x)`;
the instance body holds and `locOG_of_closed` gives `E(x)`.
`nv_inv_rules` (`NVGroundRules`): the element of `NVRedirectInv` with the
ground context's clauses (r-Succ hypotheses of `A(x)`, `D(x)`, `r(x, o)`,
the Hyper conclusion `{o}(o) ∧ r(x, o) → D(x)`, `A(o) → ⊥`); r-Succ, Hyper
and r-Pred closure hold and `inv_of_rules` gives `RealOK.inv`.

**Probes** (`tools/cb_differential/ground_probes/g1`–`g12`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, log `$HOME/tmp/cb-algorithm/s18/probes_all.log`), each aimed at
KM's restrictions of the paper's rules: `B(o)` true only under a query's
hypothesis and read through `∃S⁻.{o}` by a successor of the query (`g1`), a
sibling's successor (`g2`), with a disjunction (`g3`); a cross-individual
ground disjunction `{o} ⊑ B ⊔ ∃T.({p} ⊓ C)` with only `o` announced (`g4`);
a label of `p` derived from `o`'s (`g5`); the label read at a successor of
`o` in the ground context (`g6`) and two steps down (`g12`); a role
inclusion and a chain in the reader (`g7`); a merged element `Q2 ⊑ {o}`
(`g8`, also the negative `Q3 ⋢ W`), `Q2 ⊑ {o, p}` (`g9`, `g10`), and an
inverse universal at a merged element (`g11`). Default and `nominals` routes
agree with `ht_full` and HermiT 1.4 on all twelve; no answer changed by the
announcement guard or the demand gate was found.

### 4.31 The root side of ground agreement (`CBAlg/GroundRoot.lean`, `NVGroundRoot.lean`)

Added 2026-11-28 (nineteenth session). Work item 1 (the root side of R2)
and parts of item 2 (the order condition).

**What KM delivers.** The paper (proof-completeness.tex, Lemma 12) copies
every ground clause of the ground context into the query context (r-Pred
with `n = 0`). KM's r-Pred scan for a ground sender (engine.rs, the
`ground_sender && !cc_mentions_x(c)` branch) delivers a ground clause to a
receiver `u` only if (i) `u` announced every individual of the clause (an
edge `(u, o)` per individual; additional nominals count as announced) and
(ii) every body atom is *discharged*: it is in the pushed set of one of
`u`'s edges, i.e. `u` itself offered that hypothesis. Ground body atoms of
ground-context clauses come only from hypotheses (merge hypotheses `K(o)`,
docs/NOMINALS-CB.md section 10.1, and the verbatim `C_i` of Pred from the
ground context's successors), and the root edges carry central labels only
(section 13.3 there), so a query that makes `B(o)` true does not push it.

**The lift.** `Ann A inds` is the announced interface; `ann_down`: under R2
(calc.rs `pred_lteq`: a ground atom lies below another only if its
individuals are among the other's) it is downward closed. `KMDeliver` is
(i) and (ii) as a delivery property; `PushOK` says that every announced
ground atom true in the receiver's model that occurs in a ground-clause body
was pushed by the receiver. `JoinCl`: the ground clauses are closed under
Join cases 1 and 2 (engine.rs `join_with_evidence`: a ground body atom
resolved against a clause with it maximal in the head, every context), which
implies `ClosedMaximal` (`closedMaximal_of_join`).

* **`root_ground`** (and `root_ground_rank` with an explicit rank): under
  `JoinCl` for a strict partial order with R2 (finite atoms), `KMDeliver`,
  `PushOK`, and a receiver model `J` of its clauses, some model `G` of all
  ground clauses agrees with `J` on the announced interface. This is
  `Exchange.based_model_correct` with the interface of
  `exchange_refutation_complete`; the order of the receiver is irrelevant.
  `root_ground_paper`: the paper's delivery needs no `PushOK`.
  `root_groundX`: the same for the ground concept atoms `B(o)` of `XA`.
* **`rootV_good`**: the root valuation with its ground atoms replaced by `G`
  (`rootV`) still satisfies the root's clauses and supports its true
  non-ground atoms, if those clauses mention announced individuals only.
* **`root_forest`**: `ground_forest` with the root `rootV G J`: every element
  of a tree with one query root satisfies its clauses with supports and
  reads `G`. Together with `root_groundX`, the individuals can carry a `G`
  that satisfies the ground context's ground clauses, which was assumption
  (a) of section 4.30.

**`PushOK` cannot be dropped** (`nv_push_needed`): ground clauses
`→ B(o) ∨ D(p)`, `D(p) → ⊥`, `C(o) → ⊥`, `→ B(o)`; a receiver that
announced `o`, pushed nothing and holds `→ B(o)`, `→ C(o)` meets `KMDeliver`
(the clause `C(o) → ⊥` is not discharged) and has a model, but no model of
the ground clauses agrees with it on `o`. Whether a closed KM state can be in
that position is what the probes below aim at: the receiver must make a
merge-hypothesis atom `K(o)` true that only another context pushed, while the
ground context derives from `K(o)` something the receiver needs and no
successor of the receiver can derive itself. **No such input was found**
(20 probes). The reason, read from the engine but not proved: the element
that carries `K` at `o` in the receiver's tree is a successor merged into
`o` (`→ x ≈ o`), and it derives the consequences of `K(o)` locally through
the ground clauses delivered to it (announced through its merge
subscription) with Hyper binding neighbours to individuals; the receiver
then gets them by Pred. So `PushOK` is an open obligation of the
formalisation, not a known incompleteness.

**The order condition (item 2), finding.** `ground_step` asks the interface
`IfcX` (function-free local atoms and ground concept atoms) to be a lower set
of each successor's order. calc.rs orders atoms term-major with
`y < x < individuals < Skolem terms` (term ids: `Y = X − 1`, individuals
`X + 1 …`, `FTERM_BASE` above), a concept below a role on the same largest
term, and R2 removes comparisons among ground atoms only. So `r(x, o)` lies
below `B(o')` when `o < o'` (term ids), and `IfcX` is **not** a lower set:
a successor clause `→ r(x, o) ∨ B(o')` has the interface atom `B(o')`
maximal. KM does not lose the clause: its Pred pool takes every clause with a
function-free head (`pred_pool_eligible`), so the clause goes to the parent
as `r(f(x), o) ∨ B(o')`, i.e. KM treats `r(x, o)` and `r(o, x)` as interface
atoms of a successor. The Lean interface must therefore include them, with
the parent's view `r(f_i(x), o)`, `r(o, f_i(x))`, which `XA` cannot express
(it has `r(x, o)` but no Skolem–individual role atoms). With that extension
every non-interface atom has a Skolem term (or is an equality `f_i(x) ≈ o`,
which calc.rs puts above every predicate atom on a smaller term), and the
term-major order makes the interface a lower set. Not done here: the `XA`
extension (done in section 4.32, `XB`, `ifcB_lower`). Probes `rt17`–`rt20` target the clause shape (disjunctions of
`∃r.{o₁}` or `∃r⁻.{o₁}` against a label of `o₂`, both declaration orders)
and agree with HermiT.

**Non-vacuity.** `nv_root_ground`: the instance above with the receiver
`{→ B(o)}` meets every hypothesis of `root_ground` (`join_SG` by `decide`),
with a ground clause over an unannounced individual and an undelivered clause
whose body was not pushed.

**Probes** (`tools/cb_differential/root_probes/rt1`–`rt20`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, logs `$HOME/tmp/cb-algorithm/s19/probes*.log`): a merged element
`Q ⊑ ∃r.({o} ⊓ W)` with `W ⊑ {o}` (merge hypothesis pushed by `W`'s query
only) and ground reasoning from `W(o)` through ABox facts (`rt1`,
`rt2`), without `W ⊑ {o}` (`rt3`), read at a sibling successor (`rt4`), with
an anonymous filler instead of `W` (`rt5`–`rt7`, `rt9`, `rt10`), across a
second individual (`rt6`–`rt8`, `rt11`–`rt16`: `W ⊑ ∀s.¬C`, `s(o, q)`,
`q : C ⊔ D`, read back by `∃s.D ⊑ M` or by `Q ⊑ ∃t.{q}`), two role steps
(`rt13`), an inverse (`rt14`), one level deeper (`rt15`), and the order
shape above (`rt17`–`rt20`). Default and `nominals` routes agree with
`ht_full` and HermiT 1.4 on all twenty.

### 4.32 KM's interface with Skolem–individual role atoms; the realisation and the end-to-end model (`CBAlg/GroundSk.lean`, `GroundReal.lean`, `NVGroundSk.lean`, `NVGroundReal.lean`)

Added 2026-11-28 (twentieth session). Work items 2 and 5 of the plan, in
hypothesis form; item 1 (`PushOK`) probed, not proved.

**The extended atoms** (`GroundSk`). `XB` is `XA` plus `so R i o`
(`R(f_i(x), o)`) and `si R i o` (`R(o, f_i(x))`), the parent's view of a
successor's `R(x, o)`, `R(o, x)`. `upB i` is the Pred substitution
(`R(x, o) ↦ R(f_i(x), o)`, `R(o, x) ↦ R(o, f_i(x))`, ground atoms fixed);
`IfcB`, KM's interface of a successor, adds `R(x, o)`, `R(o, x)` to `IfcX`
(engine.rs `pred_pool_eligible`). `SkB`: the largest term is a Skolem term
(`IfcB a ↔ ¬ SkB a`, `ifcB_iff`).

* **`ifcB_lower`**: `IfcB` is a lower set of every `TermMajor` rank (atoms
  over `f_i(x)` above all others; calc.rs `lteq` compares the largest terms
  first and `FTERM_BASE` lies above every individual). `lvB`,
  `termMajor_of_lv`: calc.rs's term level (`y < x < 2 + ix o < N`); a rank
  strictly monotone in it is `TermMajor`. **`ifcX_not_lower`**: the old
  `IfcX` is a lower set of no such rank once `ix o < ix o'` (`R(x, o)` below
  `B(o')`), which was the finding of section 4.31. So condition (c) of
  section 4.30 holds for KM's order once the interface is `IfcB`.
* Generic versions over any atom type: `GoodG`, `PredGClG`,
  `ifc_of_predG`, **`ground_stepG`**, **`ground_forestG`** (every element good,
  reads `G` on ground atoms, agrees with its parent on the interface),
  `rootG_good`.
* **`ground_forestB`**, **`root_forestB`**: the same over `XB` with a
  `TermMajor` rank per child; the parent agreement includes
  `R(x, o) ↔ R(f_i(x), o)`.
* **`real_gnd_ifc`**: for a realisation whose valuations are `XB` valuations
  read on `XA` and whose non-redirected existing successors are forest
  children, the `RealOK` fields `gnd` and `ifc`.

**Delivery** (`GroundReal`). `CoversG`, `DeliverCl`: Succ's covering clause
(`SuccCovers` of `Basic.lean`) or the r-Succ hypothesis `a → a`, over any
atom type, for every non-ground child interface atom whose parent view is
maximal in a parent clause. **`deliverG`**: then a true non-ground child
interface atom with a true non-ground parent view is supported (the
`deliver` step, `hifcSupp` of sections 4.30–4.31). **`ground_forestD`**:
`ground_forestG` with `hifcSupp` replaced by `DeliverCl`. For `x`/`y` atoms
`DeliverCl` is what `ClosedG.succ`/`rsucc` give (`Completeness.deliver`); for
`R(x, o)` the engine has **no** Succ rule (calc.rs `is_succ_trigger`
excludes `R(f(x), o)`), so the covering clause must be one of the child's own
clauses (for `→ r(x, o) ∨ B(o')` with `B(o')` maximal, the clause Join with
the ground context derives). `nv_no_supp_c1`: the first clause alone does not
support `r(x, o)`.

**The realisation obligations and the composed model** (`GroundReal`).

* **`loc_of_clB`**: `RealOK.loc` from `LocClB` (Hyper at the element over
  `XB` for every neighbour target the engine binds, ground body atoms kept)
  and `GoodG`.
* **`inv_of_rulesB`**: `RealOK.inv` from `RSuccCl`, ground `HyperCl`,
  `RPredCl` over `XB` (as `inv_of_rules`).
* **`realOK_of_forest`**: every field of `RealOK`; **`forest_model`**,
  **`forest_sat`**: with `redirect_model`, a model of the clauses with
  `{o}^I = {o}` in which the query element is in `Q`.
* **`posnom_model`**: one statement from the forest to the model: roots good
  and reading `G`, children the candidate models over their parent's view,
  `TermMajor` ranks, Pred with ground atoms (`PredGClG`), delivery
  (`DeliverCl`), the local closures, and the structural fields. No
  `SyncOK`, no name-uniformity.

**The hypotheses that stay, in plain words** (each one a statement about the
engine's final state that is not derived from engine.rs in Lean):
(H1) the root side: the query root is good and reads a `G` that satisfies the
ground context's clauses (from `root_groundX` under `JoinCl`, `KMDeliver` and
`PushOK`); (H2) the closure conditions over `XB`: `PredGClG`, `DeliverCl`
(for `R(x, o)` through the child's own clauses), `LocClB`, `RSuccCl`,
`HyperCl` in the ground context, `RPredCl` — the refinement of engine.rs's
Pred, Succ, Hyper (with `z ↦ o`), r-Succ (with (*), the coverage check),
r-Pred (with the announcement guard) and the demand gate to these is open
(work item 4); (H3) no true equality literal (`hneq`: no element merged
with an individual or its predecessor; the merged case is deviation (i));
(H4) the structural fields: individuals carry `G` and the ground roles
(`rootC`, `rootRo`, `rootRi`), `nomExact` (the ground model merges no
individuals; needs Eq in the ground context), `nonRoot` (no non-individual
element in a nominal: true for children by redirection, a hypothesis for
the query root), `childNR`, `indInj`; (H5) `RShape` (no number
restrictions). So the readout for positive nominals no longer needs `SyncOK`;
it is conditional on (H1)–(H5), of which (H2) and `PushOK` in (H1) are
closure properties expected of every closed KM state and (H3)–(H4) are
restrictions of the fragment.

**`PushOK` (item 1).** Not proved. Probes `sk1`–`sk14` below aim at the
child-side form of the issue (a ground atom maximal over `r(x, o)` in a
successor, forced false by the ABox, by the query, or by the ground
context); no answer differs.

**Non-vacuity.** `nv_root_forestB` (`NVGroundSk`): a child with
`→ r(x, o) ∨ B(o')`, `→ r(x, o)`, a parent with the Pred images and
`B(o') → ⊥`, a term-major rank; every hypothesis of `root_forestB` holds, the
child reads `r(x, o)` true and `B(o')` false, and the old interface is not a
lower set (`nv_old_not_lower`). `nv_deliverCl`, `nv_deliver`: the same child
meets `DeliverCl` and `deliverG` derives its support of `r(x, o)`.
`nv_realOK`, `nv_forest_sat`, `nv_posnom_model` (`NVGroundReal`): the clause
`A(x) → D(x)`, one individual in `{o}`, a query element with `A`; Hyper,
r-Succ, ground Hyper and r-Pred closures hold, and `posnom_model` gives a
model with `{o}^I = {o}` and the query element in `A`.

**Probes** (`tools/cb_differential/sk_probes/sk1`–`sk14`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, logs `$HOME/tmp/cb-algorithm/s20/probes*.log`): `E ⊑ ∃r.{o} ⊔
∃t.({p} ⊓ B)` below an existential with `{o} ⊑ ∀r⁻.D`, both declaration
orders of `o`, `p`, read back through `∃s.(D ⊔ K)` (`sk1`, `sk2`), named
supers (`sk3`, `sk4`), the inverse form (`sk5`, `sk6`), a ground-only use of
`B(p)` (`sk7`), `¬B(p)` as an ABox fact (`sk8`), `¬B(p)` forced by the query
`A ⊑ ∃u.({p} ⊓ ¬B)` one and two levels up (`sk9`–`sk14`). Default and
`nominals` routes agree with `ht_full` and HermiT 1.4 on all fourteen; the
`nominals` route on `sk7` takes 69 s (over the 60 s probe limit), same
answer.

### 4.33 `PushOK` from KM's r-Succ rule; delivery from Pred provenance; ground premises with bodies (`CBAlg/GroundPush.lean`, `GroundHyper.lean`, `NVGroundPush.lean`, `NVGroundHyper.lean`, additions to `GroundReal.lean`)

Added 2026-11-28 (twenty-first session). Work items 1, 2 (delivery) and 3.

**`PushOK` is not what KM does** (finding). KM's r-Succ scan (engine.rs, the
`root_succ_form` branch of the Succ scan) pushes every maximal ground atom
`a` of a receiver clause `c` to the ground context unless (*) blocks it
(`rsucc_blocked`) or the exchange cut covers it (`rsucc_covered`,
docs/PER-CONTEXT-ORDERING.md section 14.2: a ground clause `e` with `a`
maximal, head inside `c`'s head, body pushed and inside `c`'s body). In the
covered case `a` can be true in the receiver, occur in a ground-clause body,
and not be pushed, so `PushOK` fails on such states (`nv_root_ground_rsucc`:
the receiver holds `→ B(o)` verbatim, the ground context `B(o) → C(o)`).
The consequences of `a` reach the receiver through Join with `e`, under
`e`'s pushed body.

* `CutCover`, `PushCut`: a true announced body atom is pushed, or covered by a
  ground clause whose body is pushed and true and whose other head atoms are
  false. `pushCut_of_pushOK`: weaker than `PushOK`.
* **`iface_sat_cut`**: `JoinCl`, `KMDeliver` and `PushCut` give that the
  receiver's model satisfies every announced ground clause (induction on the
  number of unpushed body atoms: Join with a cover replaces one unpushed atom
  by pushed ones). **`root_ground_cut_rank`**, **`root_ground_cut`**: the root
  side of section 4.31 with `PushCut`.
* `RSuccPushCl`: the r-Succ rule as a closure condition on the final state
  (each announced maximal ground atom of a receiver clause is pushed, blocked
  by (*), or covered). **`pushCut_of_rsucc`**: `PushCut` from `RSuccPushCl`,
  supports of the receiver's true announced ground atoms (as the receiver's
  candidate model has, `produced_suppG`), and no true equality literal.
  **`root_ground_rsucc`**, **`root_groundX_rsucc`**: the root side with
  `PushOK` replaced by these.
* `nv_root_ground_rsucc`: every hypothesis holds on a covered state where
  `PushOK` fails. `nv_rsucc_needed`: on the instance of `nv_push_needed`
  (no model of the ground clauses agrees with the receiver) `RSuccPushCl`
  fails, so the engine rule is what excludes it.

What stays for item 1, in plain words: (i) that the final state meets
`RSuccPushCl` although the cut is decided when the clause is scanned and the
covering clause may later be replaced by a stronger one (not argued in Lean);
(ii) merge hypotheses `K(o)` as cover bodies (the bridge case of
`rsucc_covered`) are not modelled, which is inside restriction (H3);
(iii) the receiver's valuation must support its true ground atoms, true for
the candidate model of the query context but not part of `posnom_model`'s
`hroot` (which asks supports of non-ground atoms only).

**Delivery from Pred provenance** (`GroundReal`). `CoversG` now lets a body
atom of the covering clause be read directly in the parent clause's body
(the ground body atoms Pred copies verbatim); `deliverG` is proved for the
weaker form. `PredOrig`: the parent clause with `R(f_i(x), o)` maximal weakens
the Pred image of a child clause `d` in which `R(x, o)` is maximal, with
premises whose atoms lie below `R(f_i(x), o)`. **`coversG_of_pred`**,
**`deliverCl_of_pred`**: `PredOrig` gives `DeliverCl` (`upB_injOn`: the Pred
substitution is injective on KM's interface). `nv_deliverCl_pred`: the
instance of section 4.32, where `d` is the child's `→ r(x, o)` that Join with
the ground context derives. Open: that every parent clause with
`R(f_i(x), o)` maximal has this provenance in a closed KM state (Pred is the
only rule that creates `R(f_i(x), o)`, calc.rs `is_succ_trigger`, but the
child clause with `R(x, o)` *maximal* exists only after the ground atoms
above it in the child were refuted; section 4.32's `nv_no_supp_c1`).

**Ground premises with bodies** (`GroundHyper`, item 3). `HyperFull`: Hyper
in the ground context with every body atom of the instance resolved,
ground atoms against ground clauses with any body (engine.rs Hyper with
`z ↦ o`; no hypothesis `B(o) → B(o)` needed). `GSupp`: a ground support of
a true ground atom in the ground context. **`inv_full`**: at an element that
is good for its clauses and makes no equality literal true, r-Succ,
`HyperFull` and r-Pred give the inverse instance, provided each true ground
body atom has a ground support (its body and other head atoms travel back
through r-Pred as ground atoms and are decided by the ground model).
**`inv_of_rulesB_full`**, **`realOK_of_forest_full`**,
**`posnom_model_full`**: `RealOK.inv`, `realOK_of_forest` and `posnom_model`
with `HyperFull` and `GSupp` in place of `HyperCl IsGB`. `hyperCl_of_full`:
`HyperFull` plus hypothesis clauses gives the old `HyperCl`, so the old
condition is the case of pushed atoms. `nv_inv_full`, `nv_not_hyperCl`: an
unpushed `B(o)` with the ground clause `C(o) → B(o)`; `inv_full` applies and
`HyperCl` fails. `GSupp` holds for the ground model of `root_ground_cut`
on the atoms it produces; on the announced atoms it holds when they were
pushed (the hypothesis clause) or covered (the covering clause), which
`RSuccPushCl` gives; this link is not written in Lean.

**Probes** (`tools/cb_differential/push_probes/pp1`–`pp9`, binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km`, engine
unchanged, log `$HOME/tmp/cb-algorithm/s21/probes*.log`, against HermiT
1.4.6 through `oracle/Oracle.class`): a ground atom `B(o)` that the ground
context derives only under the query's pushed `C(o)` through a second
individual (`C ⊑ ∀s.E`, `s(o, p)`, `∃s.E ⊑ B`), read back by an inverse
universal at `o` (`pp1`, `pp2` both declaration orders), through a
disjunction (`pp3`; control `pp4` with one branch missing, no subsumption),
an ABox label delivered verbatim and read through a second individual
(`pp5`), one level below the query (`pp6`), refuted by the query's own
`∃t.({p} ⊓ ¬K)` (`pp7`), under a disjunction at the query (`pp8`), and
across two individuals in both directions (`pp9`). Default, `nominals` and
`ht_full` routes agree with HermiT on all nine. Not checked: whether the
exchange cut actually skipped a push on these runs (`KM_DIAG_CUT` prints
only the pushes it did not skip).

### 4.34 A model of KM's saturation loop with subsumption deletion; ground supports from r-Succ; the counter-model readout (`CBAlg/EngineLoop.lean`, `NVEngineLoop.lean`)

Added 2026-11-28 (twenty-second session). Work items 1 (one engine model for
the remaining hypotheses), 2 (readout, one direction).

**The loop.** Each context's clause set is a sequence of states; a step keeps
the set, inserts a clause, or deletes a clause that another clause of the set
subsumes (`LoopStep`). **`mono_of_steps`**: every clause ever present is
subsumed by a clause of every later state (`Mono`). Every closure condition of
`posnom_model_full` that is stated "the conclusion is subsumed in the final
state" (`LocClB`, `HyperFull`, `RPredCl`, `PredGClG`) is therefore preserved
by subsumption deletion: if the inference was performed at some time, its
conclusion is subsumed at the end (`subX_mono`). Two conditions are decided
at scan time and needed an argument:

* **(*) and the r-Succ hypothesis.** **`starOK_of_later`**: a (*)-blocker
  at scan time leaves a blocker in every later state, so (*) at the end
  implies (*) at scan time. `RSuccCl` asks for the hypothesis `a → a` *as a
  member* of the ground context, which subsumption deletion does not keep
  (`nv_rsuccCl_lost`: `→ a` deletes `a → a`). `RSuccClS` asks for it up to
  subsumption; **`rsuccClS_of_run`** derives it from the scan-time decision.
  **`hyp_prem`**, **`inv_fullS`**: the inverse obligation still holds — a
  subsumer `→ a` is the Hyper premise, a subsumer with empty head (`a →`)
  is refuted through r-Pred and the sender's support of `a`.
  **`inv_of_rulesB_fullS`**, **`realOK_of_forest_fullS`**,
  **`posnom_model_fullS`**: the end-to-end model with `RSuccClS`.
* **The exchange cut after subsumption** (section 4.33, open item (i)).
  **`rsuccPushCl_of_run`**: the scan-time decision (pushed, blocked by (*),
  or covered by a ground clause `e`) gives `RSuccPushCl` at the end, for
  monotone pushes and with `KMDeliver` at the end. If `e` is later replaced
  by a strengthening `e'` that keeps the atom, `e'` is a cover; if `e'` drops
  it, `e'`'s body is pushed, r-Pred delivers `e'` to the receiver, and the
  delivered clause blocks the push. This is the informal argument of the
  comment on `rsucc_covered` in engine.rs, now a theorem.
  `nv_cover_replaced`: a run where the cover `C(o) → B(o)` is deleted for
  `C(o) →`.

**Ground supports** (section 4.33, the link `RSuccPushCl` ⇒ `GSupp`).
**`gsupp_of_hyp`**: a true pushed atom is supported by its hypothesis or by
the clause that subsumed it. **`gsupp_ann_of_rsucc`**: a true announced
atom that the receiver supports is pushed, cannot be blocked, or is covered
(the cover is the support). **`gsupp_all`**, **`root_ground_gsupp`**: the
ground model of `root_ground_cut` supports every true ground atom (produced
atoms through `produced_suppG`). **`gsupp_mapC`**, **`hgs_of_root`**: the
supports transfer to the element language (the ground context over
`Con × Ind` mapped by `embGB`), which is `posnom_model_full`'s `hgs`.
**`root_suppQ`** (item (iii) of section 4.33): the candidate model of a
context without interface (the query context) supports every true atom,
ground atoms included, which is the receiver hypothesis `hsuppQ`.

**Readout.** `EntailsNom`, `ConsistentNom` (models in which every nominal
is a singleton). **`posnom_readout`**: the conclusion of `posnom_model_fullS`
and a query valuation with `B(x)` false refute `O ⊨ Q ⊑ B` and show `O`
consistent; `nv_posnom_readout` on the instance of section 4.32. This is the
completeness direction of the two-way readout for KM's shallow normal form
with positive nominals, admitted language: `RShape` clauses (no number
restrictions, H5) and no true equality literal at any element (`hneq`, H3).
The soundness direction (a derived `Q → B` implies `EntailsNom`) needs the
soundness of the rules over `XB` (semantics of `B(o)`, `R(x, o)`,
`R(f_i(x), o)`, `f_i(x) ≈ o` relative to a context's core) and is **not**
done.

**Probes** (`tools/cb_differential/loop_probes/ls1`–`ls4`, same binary and
oracle as section 4.33, log `$HOME/tmp/cb-algorithm/s22/probes.log`): the
pushed `C(o)` already an ABox fact (`ls1`, hypothesis subsumed), refuted by
the ABox (`ls2`), a cover `{o} ⊓ C ⊑ B` whose body the ground context later
refutes (`ls3`; control `ls4`). Default, `nominals` and `ht_full` agree with
HermiT on all four. Not checked: whether the engine took the subsumed or
replaced-cover path on these runs (no diagnostic prints it).

What this does not cover: that engine.rs performs every inference whose
premises are in the final state at some time (fairness of the
`succ_hwm`/pool scheduling) — the loop model takes it as the run's
hypothesis (`hscan` and its analogues); the demand gate; `PredOrig`;
merge hypotheses as cover bodies (the bridge case of `rsucc_covered`, inside
H3).

### 4.35 Soundness over KM's extended atoms; the two-way readout (`CBAlg/SoundB.lean`, `NVSoundB.lean`)

Added 2026-11-28 (twenty-third session). Work item 1.

**Semantics** (`holdsB`). An atom of `XB` is read in a first-order model `I`
with Skolem functions, an assignment `w` of the individuals with
`{o}^I = {w o}` (`NomW`), and values `p` of `y`, `d` of `x`: `B(o)` is
`w o ∈ B^I`, `R(x, o)` is `(d, w o) ∈ R^I`, `R(o, x)` likewise,
`f_i(x) ≈ o` is `f_i^I(d) = w o`, `R(f_i(x), o)` and `R(o, f_i(x))` read the
successor `f_i^I(d)`; local atoms as in `holdsL`. A clause is **valid** for a
core `K` (`ValidB`) when it holds at every such `(I, w, p, d)` with `I` a
model of the ontology clauses and the core true. The ground context is the
context with the empty core.

**Rules are sound.** Every rule of the nominal mode in the Lean model is
`resA` (hyperresolution, free atoms kept in the body) against a side clause.
**`resA_validB`**: valid premises and a valid side clause give a valid
conclusion (any `free`); `validB_cut`, `validB_weaken` for binary steps. The
side clauses are valid:

* `inst_validB`: an ontology clause with the neighbour at `y`, at `f_i(x)` or
  at an individual (`z ↦ o`, the Hyper of `LocClB`); `instR_validB`: the same
  after the Eq rewrite `f_i(x) ↦ o` (`instX ρ`), with the equalities used in
  the body — so `LocClB`'s composed Hyper is sound once its equality
  premises `Γ → f_i(x) ≈ o` are resolved too;
* `eq_cn_validB`, `eq_out_validB`: congruence of `f_i(x) ≈ o` for
  `B(f_i(x))`, `R(x, f_i(x))`, `R(f_i(x), x)`; `nomEq_validB`: the Nom rule
  `{o}(f_i(x)) ↔ f_i(x) ≈ o`; `nomSelf_validB`: `→ {o}(o)`;
  `nomX_validB`: ground atoms read at an `x` in `{o}`;
* `inv_validB`: an ontology clause with the centre at `o` and the neighbour at
  the context's `x` (`invX`, the ground context's Hyper after r-Succ), for
  clauses without Skolem terms;
* **`pred_validB`**: a valid successor clause over `IfcB`, mapped by `upB i`
  with the successor's core in the body, is valid in every parent — the side
  clause of `PredGClG` (`holdsB_upB`: `upB i` is the parent's view of the
  child at `f_i^I(d)`, including `R(x, o) ↦ R(f_i(x), o)`);
* `validB_unit`, `validB_hyp`: core units, Succ and r-Succ hypotheses;
  `validB_mono`: a ground-context clause is valid in every context, so
  r-Pred, Join and `KMDeliver` are sound.

The conclusions of the closure conditions are therefore valid
(`predG_step_validB` for `PredGClG`, `rpred_step_validB` for `RPredCl`,
`hyperFull_step_validB` for `HyperFull`, `loc_step_validB` for `LocClB`'s
Hyper with the Eq rewrite and its equality premises).

**`run_validB`**: if every clause of a later state is kept or valid whenever
the earlier state is valid, all clauses of all states are valid; subsumption
deletion only removes clauses.

**Readout.** **`entailsNom_of_validB`**: a valid `Γ → Δ` in the context with
core `{Q(x)}`, `Γ ⊆ {Q(x)}`, `Δ ⊆ {B(x)}`, gives `EntailsNom O nom Q B`.
**`not_consistentNom_of_validB`**: a valid empty clause in the ground context
refutes `ConsistentNom` (needs one individual). **`posnom_entails_iff`**:
with the soundness invariant on the query context, the conclusion of
`posnom_model_fullS` and the query context's valuation good for its clauses,
the context holds such a clause iff `O ⊨ Q ⊑ B` (singleton nominals), under
KM's readout convention `hB` (a clause with `B(x)` maximal has `B(x)` as its
only head atom and its body in the core). **`posnom_consistent_iff`**: the
ground context lacks the empty clause iff `O` is consistent, given that a run
without it meets `posnom_model_fullS`. The admitted language is that of
`posnom_model_fullS`: `RShape` clauses (no number restrictions, H5), no true
equality literal at any element (H3); `inv_validB` adds: the clauses r-Succ
instantiates at an individual have no Skolem terms.

Non-vacuity: `nv_chain` derives `A ⊑ C` from `A ⊑ ∃r.{o}`, `{o} ⊑ B`,
`∃r.B ⊑ C` through `→ {o}(f(x))`, `→ f(x) ≈ o`, `→ R(x, o)`, the ground
`→ B(o)` and Hyper with `z ↦ o`, every step from the lemmas above;
`nv_entails_iff`, `nv_not_entails_iff`, `nv_consistent_iff` apply both iffs
to the instance of section 4.32 (`A ⊑ D` read off `→ D(x)`; `A ⊑ {o}` neither
derived nor entailed; consistent).

**Finding (modelling gap, not a counterexample).** `PredGClG` asks for the
Pred conclusion with every ground body atom copied verbatim. KM copies a
ground body atom only when the parent has no clause with that atom maximal
(`pred_from_neighbor`, `pred_local`: `copies_verbatim` only if the provider
list is empty); with a provider it resolves the atom like any other. The
verbatim conclusion is then not derived, and `PredGClG` can fail on KM's
final state. The resolved conclusion is still sound (`resA_validB` with
`free` = false on that atom); completeness then needs the provider to be
supported in the parent, which for ground atoms holds through r-Succ and
r-Pred (the provider is pushed or covered, and the ground clause comes back).
Not argued in Lean. Probes `sb3`–`sb5` exercise this case (below).

### 4.36 Fairness of KM's loop as an activation obligation (`CBAlg/Fair.lean`, `NVFair.lean`)

Added 2026-11-28 (twenty-third session). Work item 2.

KM does not enumerate inferences globally; each inference has a finite set of
**tokens** that make its premises available, and the engine performs it when
one of them becomes available. Tokens: a clause worked off in a context
(`saturate_inner` pops it from `todo`), a pool entry scanned by a receiver
(`propagate_inner` from `succ_hwm`, `pred_hwm`, `rsucc_hwm`, and the grown
`pushed` sets of `dirty_edges`), a Pred payload arriving
(`apply_pred_payload`, `neighbor_pred_seen`), and the creation of a context.
`FiresOnActivation`: an applicable inference whose tokens are all active
after step `k`, one of them newly, is performed at step `k` (its conclusion
is subsumed in the next state, counting `todo` and pending messages).

* **`fired_before`**: under that obligation, an inference whose tokens are
  all active at `n` was performed at some `k < n`. The proof is an induction
  on `n` and needs no queue discipline; tokens may be deactivated and
  reactivated (subsumption deletion, re-derivation).
* **`subsumed_at`**: with `Mono` (section 4.34) the conclusion is subsumed at
  `n`. At quiescence — empty `todo`, no message, every high-water mark at the
  end of its pool, which `KMEngine::snapshot`'s test asserts — the state is
  the worked-off set.
* **`hyperCl_of_fair`**: every `HyperCl` instance (and so `LocClB`,
  `HyperFull`, `RPredCl`, `PredGClG`, which share the `resA` shape) holds on
  the quiescent worked-off set. **`predArr_of_fair`**: a rule with a premise
  from another context (Pred, r-Pred); its two engine paths, the arrival
  joining worked-off premises (`pred_from_neighbor`) and a new worked-off
  premise joining stored arrivals (`pred_local` over
  `neighbor_pred_body_index`), are the two cases of the obligation.
* `NVFair`: a run that meets the obligation (`fair_run`,
  `nv_hyperCl_of_fair`); a loop that works off a premise without performing
  the inference ends in a state that is not closed (`nv_unfair`).

**Trusted in engine.rs** (the obligation, rule by rule; read, not proved):
Hyper, Eq and Factor on the given clause against the worked-off clauses
(`saturate_inner`); Pred arrival against the worked-off index and the late
premise against `neighbor_pred_body_index` (`pred_local` pins the occurrence
equal to the new maximal atom, the other occurrences range over all current
providers); Succ and r-Succ from the pool tails beyond `succ_hwm` and
`rsucc_hwm`; Pred sends on edges whose `pushed` set grew (`dirty_edges`,
`edge_seen`); the message loop of `run_for` runs until no message is left.
`KM_MSG_CAP` truncation and `stop_on_global_refutation` end the run without
quiescence; the former is reported (`message_truncated`), the latter only
fixes the inconsistent answer. Not modelled: duplicate-arrival skipping
(`neighbor_pred_seen`) is sound for fairness because a duplicate payload has
the same tokens.

**Diagnostic.** `KM_DIAG_LOOP=1` (off by default; the only engine change)
prints at the end of `run_for` the number of exchange-cut hits, how many of
the covering ground clauses were later deleted (the replaced-cover path), and
how many r-Succ hypotheses `h → h` are no longer in the ground context (the
deleted-hypothesis path, `nv_rsuccCl_lost`). The report appears only on
the `nominals` route (the default and `ht_full` routes printed none on these
probes).

**Probes** (`tools/cb_differential/sound_probes/sb1`–`sb7`, rebuilt binary
`/mnt/data1/leechuck/km-work/cb-algorithm-target/release/km` with
`KM_DIAG_LOOP`, oracle HermiT 1.4.6 through `oracle/Oracle.class`, logs
`$HOME/tmp/cb-algorithm/s23/probes*.log`): the chain of `nv_chain` (`sb1`;
control `sb2` with `B` on another individual), a ground body atom with a
provider in the parent read by a successor (`sb3`; control `sb4`; the atom
from the ABox, `sb5`), an inconsistency through `{o} ⊑ ∃r.{p}` (`sb6`), and
the Eq rewrite in a head (`sb7`). Default, `nominals` and `ht_full` agree with
HermiT on all seven, and on `ls1`–`ls4` and `pp1`–`pp9` rerun with the new
binary. `vs_hermit.py` read KM's `CONSISTENT 0` line (space-separated) as
consistent; fixed (split on whitespace), which only mattered for `sb6`, the
first inconsistent probe. Coverage from the report (nominals route, summed
over the engine runs of one classification): the exchange cut skipped pushes
on every probe except `sb6` (1–12 hits); deleted r-Succ hypotheses on `ls2`
(4), `ls3` (4), `sb6` (28 of 28); **a deleted cover on none** — the
replaced-cover path of `rsuccPushCl_of_run` is not exercised by any of the
27 probes.

### 4.37 KM's Pred and r-Pred with ground body atoms resolved when provided (`CBAlg/PredK.lean`, `NVPredK.lean`)

Added 2026-11-28 (twenty-fourth session). Work item 1.

**What KM does.** A Pred payload arriving in a context (engine.rs
`pred_from_neighbor`, `pred_local`, `apply_pred_payload`) resolves every
body atom against every clause of the receiver with that atom maximal; a
ground body atom `B(o)` is copied into the conclusion's body only when the
receiver has no such clause (`PredClause::copies_verbatim` is consulted only
when the provider list is empty). r-Pred payloads from the ground context go
through the same code, so `RPredCl IsGB` (ground body atoms always copied)
had the same gap as `PredGClG`.

**The closures with KM's choice.** `FreeK isG lt S a` (ground, and no clause
of the receiver `S` has `a` maximal) is the set of copied atoms.
`PredKCl` is Pred with `FreeK` (premises for every other body atom), and
KM's r-Pred is `RPredCl (FreeK IsGB lt S)`. In the final quiescent state of
a fair run both hold: a provider that exists at the end was resolved against
(the late-premise path of section 4.36); a ground atom without a provider at
the end either had none at arrival (copied) or had one that was later
deleted, and then the deleting clause has no `B(o)` maximal and so subsumes
the resolvent (argued, not in Lean).

**The new obligation.** A resolved ground atom needs a premise in the model
construction, so `ProvSupp`: every true ground atom that has a provider in a
context has a support there (a clause with it maximal, body true, other head
atoms false). Without it the construction fails
(`nv_provSupp_needed`: parent `{A(x) → B(o), A(x) → D(f(x))}`, child
`B(o) → D(x)`, `B(o)` true and `A(x)` false; `PredKCl` holds, the valuation
is good, the child's clause is false in the parent's view).
`provSupp_of_deliv`: `ProvSupp` holds if every such atom has a ground
support in the ground context (`GSupp`) that reaches the receiver up to
subsumption and the receiver's order on ground atoms is contained in the
ground context's. KM delivers a ground clause to a receiver only when every
body atom was pushed by the receiver (section 4.31), and KM's receiver then
resolves those atoms against its providers, so a full derivation of
`ProvSupp` from the engine needs an induction over the ground supports'
bodies; not done.

**Re-proved results.**

* **`ifc_of_predK`**: a child's interface clauses hold in the parent's view
  from `PredKCl`, the parent's goodness and its `ProvSupp`.
* **`ground_forestK`**: ground agreement down a tree (`ground_forestD` with
  `PredKCl` and `ProvSupp` of every element).
* **`inv_fullK`**: the inverse obligation with two sets of copied atoms (the
  instance's ground atoms, resolved in the ground context; and KM's `FreeK`
  for r-Pred back); **`inv_of_rulesB_fullK`**.
* **`posnom_model_fullK`**: the end-to-end model with `PredKCl`,
  `RPredCl (FreeK …)` and `ProvSupp` in place of `PredGClG` and
  `RPredCl IsGB`; every other hypothesis as in `posnom_model_fullS`.
* `predK_step_validB`, `rpredK_step_validB`: KM's conclusions are sound
  (`resA_validB` holds for any set of copied atoms).
* **`PosRun`, `PosRunOK`**: a run state and the 29 conditions
  `posnom_model_fullK` asks of it, as one structure. **`posRun_model`**,
  **`posRun_entails_iff`** (the two-way subsumption readout of section 4.35
  for a bundled run state whose query element is a root),
  **`posRun_consistent_iff`** (the consistency readout; its model-building
  premise is now "a run without the empty clause meets `PosRunOK` and has a
  query element"). **`hB_of_least`**: the head part of the readout
  convention `hB` follows from `B(x)` lying below every other head atom of
  the query context; the body part (clauses with `B(x)` maximal have their
  body in the core) stays a hypothesis. KM's readout (engine.rs
  `subsumptions`) takes worked-off clauses of a root context with empty body
  and the single head `B(x)`; the Lean readout also accepts the body `Q(x)`.

Non-vacuity (`NVPredK`): `nv_predK_not_predG` (KM's closure holds, the
verbatim one fails, on the parent `{A(x) → B(o), A(x) → D(f(x))}`),
`nv_provSupp_needed` (above), `nv_ifc_predK` (`→ B(o)` delivered: `ProvSupp`
by `provSupp_of_deliv`, and the child's clause holds),
`nv_posnom_model_fullK` (every hypothesis of `posnom_model_fullK` on the
instance of section 4.32 with `→ {o}(o)` added to both elements and the
ground context, so `ProvSupp`, `GSupp` and the copied `A(o)` of
`A(o) → D(o)` are exercised). `NVFrontPos.nv_posRunOK`,
`nv_posRun_entails`: the same instance as a bundled run state, `A ⊑ D` read
off and entailed.

Probes `sound_probes/sb8`–`sb12` (a ground atom provided in the parent by a
disjunction `→ E(x) ∨ B(o)` and made true by an ABox fact, `{o} ⊑ B`, a
ground disjunction, another individual's existential, or the other disjunct):
default, `nominals` and `ht_full` agree with HermiT; no counterexample to
completeness of the resolve-when-provided rule was found.
`cover_probes/cv1`–`cv8` (logs `$HOME/tmp/cb-algorithm/s24/probes2.log`,
`probes3.log`): a ground disjunction `{o} ⊑ B ⊔ C` used as the exchange-cut
cover in the query context and later strengthened to `→ B(o)` by a long
successor chain below `o` (`cv6`–`cv8`); `KM_DIAG_LOOP` reports 2–3 deleted
covers per run on `cv6`–`cv8`, so the replaced-cover path of
`rsuccPushCl_of_run` is exercised, and all three routes agree with HermiT.

### 4.38 A source-level frontend for positive nominals; the positive route as one statement (`CBAlg/FrontPos.lean`, `NVFrontPos.lean`)

Added 2026-11-28 (twenty-fourth session). Work item 3.

KM writes `{o}` as the class name `__nom__o`, `hasValue(R, o)` as `∃R.{o}`,
`ObjectOneOf(o₁ … oₙ)` as a union of nominals, and on the nominal route an
assertion `C(o)` as `{o} ⊑ C`, `R(o, p)` as `{o} ⊑ ∃R.{p}` (frontend and
preprocess.rs read, not changed). So a source with nominals of any polarity
is an ALCHI TBox in which `nom o` stands for `{o}` under `{o}^I = {ind o}`
(`SModelP`, `SEntailsP`, `SConsistentP`).

* **`pos_entails_iff`**, **`pos_consistent_iff`**: `Front.tr`'s clauses have
  exactly the source answers under the nominal semantics of section 4.34
  (`EntailsNom`, `ConsistentNom`). Skolem expansion and reduct as in
  `Front`; unlike `NomNeg` no shrinking is needed, because the nominal
  semantics is imposed on both sides.
* **`tr_rshape`**: every clause of `Front.tr` has the shape `RShape` of the
  model construction (ALCHI has no number restrictions).
* **`km_posnom_entails`**, **`km_posnom_consistent`**: the positive route as
  one statement. For a source of this fragment (`Covers`, `NegCover`) and a
  KM run state on its clauses meeting `PosRunOK`, whose query element for `A`
  is a root, holds only valid clauses and follows the readout convention:
  the query context holds `A(x) → B(x)` or `→ B(x)` iff the source entails
  `A ⊑ B`; the ground context lacks the empty clause iff the source is
  consistent (given that a run without it meets `PosRunOK`).

**Trusted** (not proved about engine.rs): that KM's final state meets
`PosRunOK` (the closure conditions, read rule by rule in sections 4.29–4.36,
with fairness from the activation rule of section 4.36), the soundness
invariant (every rule of the run is one of the rules of section 4.35), that
no `KM_MSG_CAP` truncation happened (reported as `message_truncated`), and
the readout convention's body part. `NVFrontPos.nv_pos_entails`: the source
`A ⊑ ∃r.{o}`, `∃r.{o} ⊑ B` entails `A ⊑ B`.

**With an SRIQ RBox** (`CBAlg/FrontPosS.lean`). `FrontSRIQ`'s model lemmas
`km_of_src` and `src_of_km` keep the class names fixed, so the nominal
semantics transfers: **`posS_entails_iff`**, **`posS_consistent_iff`** for
`frS intro O rs Mk` (no number restrictions, `X = []`) under the hypotheses
of `sriq_entails_iff`. **`rshape_map`** (renaming keeps `RShape`),
**`mkS_rshape`** (KM's marker clauses for role inclusions, chains,
transitivity and universal propagation have the shape), **`frS_rshape`**.
**`km_posnom_sroiq_entails`**, **`km_posnom_sroiq_consistent`**: the
positive route for SROIQ without Self and without number restrictions as one
statement, with the hypotheses of `km_sriq_enc_entails_iff` (encoding
admissibility, `EncOK`, `Mirror`, told inclusions, inverse bridges) and a
run state meeting `PosRunOK`.

Not covered: number restrictions with nominals (H5); true equality literals
(H3); Self; `DifferentIndividuals` and negative role assertions together with
positive nominals; the router of `Composed`/`ComposedI` does not yet
dispatch to this route; no `PosRunOK` instance over the source-level clause
types is constructed (non-vacuity of the bundle is shown on the
hand-written clauses of `NVPredK`).

### 4.39 `ProvSupp` from r-Pred; the readout from the rank; a source-level bundle; the router with the positive route (`CBAlg/ProvSuppK.lean`, `ReadoutK.lean`, `NVPosSrc.lean`, `ComposedP.lean` and their `NV*` files)

Added 2026-11-28 (twenty-fifth session). Work items 1–4 of section 6 item 23.

**`ProvSupp` from KM's r-Pred** (`ProvSuppK`). **`provSupp_of_rpred`**:
`ProvSupp` holds in a receiver whose clauses are satisfied, that is closed
under KM's r-Pred (`RPredCl (FreeK …)`), whose order treats ground atoms as
calc.rs does (R2: ground atoms pairwise incomparable, `hG1`; whatever lies
above one ground atom lies above every ground atom, `hG2`: term-major with
`x < individuals < Skolem terms`), and in which every true provided ground
atom either has a support in the receiver already or a ground support in the
ground context whose body atoms have smaller rank (`GSuppR`). The proof is
the induction over the bodies of the ground supports: the provided body
atoms get supports by induction, r-Pred resolves the ground support against
them, and the subsuming receiver clause is a support with the atom maximal.
**`gsuppR_of_produced`**: every atom the ground model produces
(`ItrueOver`) has such a support; **`provSupp_of_rpred_produced`**: the two
together for a receiver whose ground atoms are the ground model's, where the
ground model's interface (the receiver's announced atoms) is supported by
the receiver itself (`hsuppQ` of `root_ground_gsupp` at the query root).
Not derived: the first disjunct for a non-root element's announced atoms
(they are interface atoms, valued by the parent, and their supports come by
delivery). `NVProvSuppK.nv_provSupp_rpred`: the ground context
`{→ C(o), C(o) → B(o)}`, a receiver providing both atoms
(`A(x) → C(o)`, `A(x) → B(o)`) with the r-Pred results; the support of `B(o)`
needs the induction.

**The readout convention's body part** (`ReadoutK`). The body part cannot
hold for every clause: Hyper with a copied ground premise puts
`A(x) ∧ G(o) → B(x)` into the query context (probes
`readout_probes/rb1`–`rb8`: `G(o)` from an assertion, `{o} ⊑ G`, another
individual's `∀`, a disjunction with and without case split, through a
successor; all agree with HermiT on default, `nominals` and `ht_full`).
Only the clause that produces `B(x)` in the query context's candidate model
must have the form. **`readout_of_rank`**: in `ItrueOver rk SQ ⊥ J0` (the
query context has no interface), if every atom of smaller rank than `B(x)`
is the core atom `A(x)`, a true `B(x)` is produced by `A(x) → B(x)` or
`→ B(x)`. **`posnom_entails_iff_rank`**, **`posRun_entails_iff_rank`**,
**`km_posnom_entails_rank`**: the two-way readouts with `hB` replaced by
this rank condition and the query element's valuation being the candidate
model of its clauses (both head and body parts now come from one order
condition; `hB_of_least` is no longer needed). `NVReadoutK.nv_readout_rank`:
the query context above; the old body part fails, the new theorem applies.

**A bundle over the source-level clause types** (`NVPosSrc`).
`nv_posRunOK_src`: every field of `PosRunOK` for a run state over KM's
clause types (`FSym`, `CSym`, `RSym`) on `Front.tr` of the source `A ⊑ D`
with one individual whose nominal is the class `{o}` (`tr_src`: the
clausification is the one clause `A(x) → D(x)`); `nv_km_posnom_entails`:
`km_posnom_entails` on it reads off `A ⊑ D` and the source entails it. The
run state is the one of section 4.37 (two roots, no tree edges), so the tree
fields (`hV`, `hcl`, `hdel`, …) hold vacuously; a non-vacuous tree over the
source types is not built.

**The router** (`ComposedP`). `PosRoute s`: no `SameIndividual`,
negative assertions, `DifferentIndividuals`, number restrictions or ABox
left (KM's nominal route writes assertions as nominal axioms), every
individual a nominal, at least one individual. `routeP` is `routeI` with the
ground run replaced by the positive route on such sources;
**`routeP_pos`**: every positive-route source goes there.
**`fmodelI_posR`**, **`fentailsI_posR`**, **`fconsistentI_posR`**: there the
union's semantics is `SEntailsPS` / `SConsistentPS`.
**`km_composedP_entails`**, **`km_composedP_consistent`**: one statement for
the four routes (TBox, shortcut, ground, positive), each under its own
hypotheses; on the positive route KM's answer is the readout of a run state
(`PosTune`) meeting `PosHyp` (the hypotheses of `km_posnom_sroiq_entails`
and `PosRunOK`) and, for a query, `PosQHyp` (root, query atom, soundness,
readout convention). `NVComposedP.nv_routeP`: `A ⊑ ∃r.{o}`,
`∃r.{o} ⊑ B` is routed to the positive route and entails `A ⊑ B`.

Still trusted on the positive route: that KM's final state meets
`PosRunOK` (now with `ProvSupp` reducible to `provSupp_of_rpred`'s
hypotheses), the soundness invariant, no `KM_MSG_CAP` truncation, and the
readout's rank condition.

### 4.40 Self, reflexive and irreflexive roles; the loop atom with equality (`CBAlg/FrontSelf.lean`, `FrontSelfE.lean`, `NVFrontSelf.lean`, `NVFrontSelfE.lean`)

Added 2026-11-28 (twenty-sixth session). Work item 3 of the language plan.

KM's normaliser (read, not changed) writes `∃R.Self` as the atom `R(x, x)`:
`q(x) → R(x, x)` at a positive occurrence, `R(x, x) → q(x)` at a negative
one, a proxy `p(x) ↔ R(x, x)` under a complement;
`ReflexiveObjectProperty(R)` as `→ R(x, x)` and
`IrreflexiveObjectProperty(R)` as `R(x, x) → ⊥` (normalise.rs). KM refuses
Self on a non-simple role as invalid OWL 2 DL input (probes
`self_probes/sc1`–`sc3`, `sc5`–`sc8`: chain targets, transitive roles).
The engine's Hyper unifies a body atom `R(x, z)` or `R(z, x)` with `R(x, x)`
by `z ↦ x`.

**Loop elimination** (`FrontSelf`). Clauses with loop atoms (`SClause`,
atoms `SAt = OA ⊕ loop`) are mapped to `elimS O`: the loop `R(x, x)` becomes
the concept symbol `.inr R`, and every clause gets one instance for each set
`T` of its neighbour variables, with `z_j ↦ x` for `j ∈ T` (`instS`). These
are the conclusions the engine's Hyper with `z ↦ x` produces.

* **`elimS_entails_iff`**, **`elimS_unsat_iff`**, **`elimS_consistent_iff`**:
  `O` and `elimS O` have the same answers. One direction reads the loop
  symbol as the loops (`selfI`); the other builds a two-copy model
  (`unS`): Skolem successors change the copy, so they are never their own
  source, and the loops of a role are exactly the elements with the loop
  symbol; the instance for the variables that denote the element itself
  then evaluates like the clause.
* **`elimS_guarded`**: guardedness is kept, so every CB theorem applies.
* **`trX_entails_iff`**, `trX_unsat_iff`, `trX_consistent_iff`: an ALCHI
  ontology with Self axioms `A ⊑ ∃R.Self`, `∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`,
  `Reflexive(R)`, `Irreflexive(R)` (`SelfAx`, `R` named or inverse, with
  bridges for inverse ones) has exactly the answers of `Front.tr` plus KM's
  loop clauses.
* **`km_self_entails_iff`**, **`km_self_unsat_iff`**,
  **`km_self_consistent_iff`**: end to end, the readouts of the central run
  with the engine order on the interned loop-free clause set are exactly the
  DL answers.

**With equality** (`FrontSelfE`). The two-copy model does not keep
equations. Roles are split by a set `Lr` of loop roles: an edge of a role
outside `Lr` always changes the copy, so the neighbours counted under it lie
in one copy and an equation between them is one between first components; a
role in `Lr` keeps its loops. `LoopOK Lr`: every variable of a head equation
or inequation, and of a role atom over a role outside `Lr`, has a body guard
over a role outside `Lr`, and loop atoms in heads are over `Lr`; in OWL
terms, **no counted role has loops**. No variable of an equation is sent to
`x` (`elimSE`).

* **`elimSE_entailsE_iff`**, `elimSE_unsatE_iff`, `elimSE_consistentE_iff`:
  the answers coincide under `LoopOK`.
* **`elimSE_guardedE`**, **`elimSE_ineqOK`**: `GuardedE` and `IneqOK` (the
  inequation-creation condition, here `IneqOKS`) are kept.
* **`km_selfE_entails_iff`**, `km_selfE_unsat_iff`,
  `km_selfE_consistent_iff`: one run of the engine instance with equality
  (`km_gen_rust_*` of section 4.18) on `elimSE O` gives the answers of `O`.

**Non-vacuity.** `NVFrontSelf.nv_self_entails` (`Reflexive(r)`,
`A ⊑ ∀r.B`; probe `sf8`), `nv_self_unsat` (`A ⊑ ∃r.Self`,
`Irreflexive(r)`; `sf3`), `nv_self_inv` (`∃r⁻.Self ⊑ B`; `sf6`):
the readout holds on the real run. `NVFrontSelfE.nv_selfE_entails`: a loop
role `r` with `A ⊑ ∀r.C` and a functional role `s` with a successor; every
hypothesis holds with `Lr = {r}` and the run reads off `A ⊑ C`;
`nv_selfE_inj`: injective `fr`, `rid` exist.

**Trusted.** That KM's run on the clauses with loop atoms has the answers of
a run on `elimS O`: the engine derives with `z ↦ x` exactly the instances'
conclusions (a correspondence of runs, argued from engine.rs's Hyper, not
proved; the earlier fix of a lost self-loop instance, engine.rs near
`hyper_pairs_a_self_loop_head_with_itself`, is the kind of bug this would
hide). KM's proxy for a negative Self is replaced by the axiom
`A ⊑ ¬∃R.Self` over a class name (a conservative renaming).

**Not covered.** Number restrictions on a role with loops (probes `sf10`,
`sf11`, `sf14`: `Self(r)` with `Functional(r)`, `Reflexive(r)` with
`InverseFunctional(r)`; they need `x ≈ z` instances, the paper's `x ≈ y`
predecessor trigger, which the equality clause language `OClauseE` lacks:
its equations are between neighbour and Skolem terms only); Self through the
SRIQ marker encoding (`FrontSRIQ`'s `src_of_km` closes roles under the RBox;
for simple Self roles the closure adds no loops, but this is not proved);
Self in `ComposedP`'s source type and router; Self with nominals on the
positive route (probe `sf9` agrees).

**Data properties** (item 4, no Lean change). The CB route receives data
properties as roles and data ranges as concept names (`__dt__…`) with the
oracle's clauses (docs/DATATYPES.md); every such clause is an ordinary
concept, role or equality clause, so the CB theorems already state the
answers of this abstraction. Whether the abstraction has the OWL datatype
answers is the business of the datatype modules (`TwoSortedDL`,
`DataValueProjection`, `DataValueSingletonElision`; the oracle decisions and
the generator are not proved there either). The singleton clause
`v(z₁) ∧ v(z₂) → z₁ ≈ z₂` is not guarded, so a kept singleton puts the
input outside every CB theorem here. Probes `data_probes/dp1`–`dp6`
(facets, functional data property with two values, `≥ 3` booleans, a
sub-data-property read through a nominal, disjoint ranges) agree with
HermiT on the default and `nominals` routes (`ht_full` refuses `dp4`).

### 4.41 Self through the SRIQ encoding; the router with Self; Hyper on loop atoms; value singletons (`CBAlg/FrontSRIQX.lean`, `ComposedX.lean`, `HyperSelf.lean`, `DataSing.lean`, `NVFrontSRIQX.lean`, `NVComposedX.lean`)

Added 2026-11-29 (twenty-seventh session). Work items 1, 5 and 6 of the
language plan of section 6, item 25.

**Self through the SRIQ encoding** (`FrontSRIQX`). The source is
`FrontSRIQG`'s (ALCHI, number restrictions with inverse roles and complex
fillers, an RBox with chains and transitivity) plus Self axioms
(`SelfAx`: `A ⊑ ∃R.Self`, `∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`, `Reflexive(R)`,
`Irreflexive(R)`) on simple roles with bridges for inverse ones
(`SelfOK`). KM's clause set with loop atoms is `kmSGX` = `kmSG` lifted plus
the loop clauses `selfClG`; the loop atoms are then eliminated as in
`FrontSelfE` (`elimGX`).

* `sriqgx_entails_iff`, `_unsat_iff`, `_consistent_iff`: the clause set with
  loop atoms has exactly the source answers. The RBox closure `closeR` keeps
  the loop clauses because a simple role's closure is the role itself
  (`role_closeR_simple`), so the loops of the closed model are those of the
  clause model.
* **`km_sriqgx_entails_iff`**, `km_sriqgx_unsat_iff`,
  `km_sriqgx_consistent_iff`: one run of the engine instance with equality
  on `elimGX` gives the source answers, under the clause-level loop-role
  condition `LoopOK Lr` for some `Lr`.
* The condition holds on its own in two cases: **without number
  restrictions** with every role a loop role (`loopOK_noCard`;
  `km_srix_entails_iff`, `km_srix_unsat_iff`), and **with number
  restrictions when every Self axiom is negative** with no loop role
  (`loopOK_negX`; `km_sriqgx_neg_entails_iff`, `_unsat_iff`).
* Positive Self together with number restrictions needs `LoopOK` as a
  hypothesis. (Done in the twenty-eighth session, section 4.42:
  `km_sriqgx_src_entails_iff`.) The plan was: `Lr` must
  contain the roles of positive Self axioms, be closed upward under the told
  inclusions and under inverses, and contain no counted role; what remains
  is the case analysis that `Front.tr`, the definers and KM's marker clauses
  have head role atoms over a variable only in inclusion and bridge clauses.

**The router with Self** (`ComposedX`). `SrcX` is `ComposedP`'s source with
a list of Self axioms. `routeX`: no Self axiom, `routeP`; Self axioms and no
individual and no `SameIndividual`, the Self run (`.self`); Self axioms with
individuals, **declined**. `km_composedX_entails`, `km_composedX_consistent`:
for every source that the router does not decline, the source answer iff
KM's published answer of the picked route, under that route's hypotheses
(`SelfHyp` for the Self route, the earlier ones otherwise).

**Hyper on loop atoms** (`HyperSelf`, item 6). engine.rs `unify` binds
`z ↦ x` when a body atom `R(x, z)`, `R(z, x)` or `C(z)` meets `R(x, x)` or
`C(x)`. `LAX` adds the loop to the context atoms, `instE τ` is the engine's
instantiation (`τ j = none` for `x`), `trX` renames the loop to the concept
atom `(.inr R)(x)` and is injective (`trX_injective`).

* `instE_inst`, `hyper_fwd`: the engine's instance of a clause under `τ`,
  renamed, is the model's instance (`inst`) of the loop-free instance clause
  with the variables `τ` sends to `x`, which is in `elimS O`.
* `hyper_bwd`: every model instance of a clause of `elimS O` is the renamed
  engine instance of a clause of `O`.
* `hyperE_fwd`, `hyperE_bwd`: the same for `elimSE` and substitutions that
  send no variable of an equation to `x`.

So the Hyper inferences of the two runs have the same premises and
conclusions up to the renaming. **Still argued, not proved**: that the other
rules treat `R(x, x)` and `(.inr R)(x)` alike (they never look inside an
`x`-atom), and the run invariant that under `LoopOK Lr` no loop of a role
outside `Lr` is derived (argued in the module text: a head loop over such a
role needs a body loop over such a role).

**Value singletons** (`DataSing`, item 5). KM's singleton clause
`v(z₀) ∧ v(z₁) → z₀ ≈ z₁` says that `v` has at most one element; that is
`v(x) → N_v(x)` for a fresh nominal concept `N_v` under the nominal
semantics (every nominal concept denotes exactly one element; `N_v` is the
element of `v` if there is one, any element otherwise).
`sing_entails_iff`, `sing_unsat_iff`, `sing_consistent_iff`: an
equality-free clause set with the singleton clauses has exactly the answers
of the encoded clause set (`encSing`). `sing_rshape`: the encoding keeps the
positive route's shape, so `km_sing_entails_iff` reads the answers off a run
state on `encSing` that meets the positive route's conditions
(`PosRunOK`). This is a shape-compatible encoding, not a statement about
what KM's routing does with such inputs: whether KM's CB route rewrites or
declines a kept singleton is not checked here (section 4.42: it does
neither, the clause is kept as it is), so until the frontend
performs this rewrite a kept singleton on the CB route still falls outside
the theorems. Equality next to
the singletons (functional data properties) is outside the positive route.

**Non-vacuity.** `NVFrontSRIQX.nv_srix_entails`: `∃t.B ⊑ C`, `Trans(t)`
with KM's `__trans__` family, `Reflexive(r)`, `∃r.Self ⊑ C`; every
hypothesis holds and the run reads off `A ⊑ C`. `nv_sriqgx_neg_unsat`: the
instance of `nv_sriqg_unsat` (`≥ 1 s⁻.F₁`, `≤ 0 s⁻.C`, transitivity) with
`Irreflexive(s)`; the run puts the empty clause into the query context of
`A`. `NVComposedX.nv_routeX`, `nv_selfHyp`, `nv_fentailsX`: the first
instance as a source of the union goes to the Self route, meets `SelfHyp`,
and entails `A ⊑ C`. `HyperSelf.nv_hyperSelf`: `A(x) ∧ r(x, z₀) → C(z₀)`
matched with `z₀ ↦ x`. `DataSing.nv_sing`, `nv_sing_merge`: the singleton
of `v` changes an answer (`→ r(x, f(x))`, `→ v(f(x))`, `→ B(f(x))`,
`C ⊑ v` give `C ⊑ B` only with the singleton), on both sides.

**Probes** (`tools/cb_differential/sriqx_probes/x1`–`x8`,
`s27_probes/d1`–`d3`, `n1`, `n2`, `h1`–`h4`, routes default, `nominals`,
`ht_full`): Self through a sub-role, a chain `s∘s ⊑ t`, a transitive
super-role, inverses, a counted super-role of a Self role, a negative Self
against a sub-role's loop; value singletons (`≥ 2 dp.{1}`, two values of a
functional data property, `∀dp.{2}` against `dp:1`); Self in an ABox
(`r(o, o)`); number restrictions with nominals (functional role into a
nominal, inverse-functional role into a nominal with an ABox, `≥ 2` at a
nominal with a functional role, `≤ 1 r⁻` at a nominal). All agree with
HermiT 1.4.

### 4.42 The loop-role condition from the source; value singletons on the CB route (`CBAlg/FrontSRIQXL.lean`, `ComposedXL.lean`, `NVFrontSRIQXL.lean`)

Added 2026-11-29 (twenty-eighth session). Work items 1 (second half) and 5
of the language plan of section 6, item 26.

**The source-level loop-role condition** (`FrontSRIQXL`). `LoopSrc Lr O rs
X Xs` for a set `Lr` of role symbols:

* `self`: the role of every positive Self axiom (`A ⊑ ∃R.Self`,
  `Reflexive(R)`) is in `Lr`;
* `up`: for every told inclusion `R ⊑ S` of `O`, `R ∈ Lr` implies `S ∈ Lr`;
* `inv`: for every role `r` with bridges (`rs`), `r ∈ Lr` iff `r⁻ ∈ Lr`;
* `card`: the role of every `≤ n R.C`, `≥ n R.C ⊑ A` and `Functional(R)` is
  outside `Lr` (`≥ n` on the right-hand side counts nothing: its
  inequations are between Skolem terms).

The least such `Lr` is the closure of the positive Self roles under told
super-roles and inverses; so the condition says that no counted role is a
told super-role (or the inverse of one) of a positive Self role.

* `headUp_trG`: in `Front.tr`, the definers and the definers of the
  cardinality axioms, a head role atom over a neighbour variable occurs only
  in an inclusion clause `R(x,z) → S(x,z)` and in a bridge, and is guarded by
  the body role, which is outside `Lr` when the head role is (`up`, `inv`).
  `noVar_defs`: the definer clauses have role heads only over Skolem terms
  (induction over the concept).
* `noVar_mkS`: KM's `__ria__`, `__trans__` and `∀` marker clauses have only
  concept atoms in their heads.
* `loopOK_cardG`: the equations of `≤ n`, `≥ n ⊑ A` and functionality are
  over variables guarded by the counted role (`card`); `≥ n` on the right
  has no equation variables.
* **`loopOK_src`**: `LoopSrc Lr` gives `LoopOK Lr` for every clause of
  `kmSGX` (the loop clauses: loop heads only for positive Self axioms,
  `self`).
* **`km_sriqgx_src_entails_iff`**, `km_sriqgx_src_unsat_iff`,
  `km_sriqgx_src_consistent_iff`: `FrontSRIQX`'s end-to-end theorems with
  `LoopSrc` in place of `LoopOK`.

**In the router** (`ComposedXL`). `SelfHypS` is `SelfHyp` with
`∃ Lr, LoopSrc Lr …` in place of the clause-level field; `selfHyp_of_src`
turns one into the other, so **`km_composedXL_entails`** and
`km_composedXL_consistent` are `km_composedX_entails` and `_consistent`
with source-level hypotheses on the Self route.

**Non-vacuity** (`NVFrontSRIQXL`). `Reflexive(r)`, `A ⊑ ∀r.C`,
`Functional(s)`, `Lr = {r}`: `nv_sriqgx_src_entails` (every hypothesis
holds and the run reads off `A ⊑ C`); as a source of the union,
`nv_routeXL` (the router picks the Self route), `nv_selfHypS`,
`nv_fentailsXL`.

**Value singletons on the CB route** (item 5, by reading, no Lean change).
The frontend keeps the singleton clause `v(y₀) ∧ v(y₁) → y₀ ≈ y₁` for every
value that `value_fully_decided` (frontend/datatypes.rs) does not settle,
and for every value when the source can force two data successors apart
(`≥ n` with `n ≥ 2` over a data property, `DisjointDataProperties`,
`HasKey`, DL-safe rules; `literal_profiles::distinct_data_successors_forced`).
The CB route's clause reader (reasoner.rs, the normal-form check before
`OntologyClause::new`) drops only clauses with a body role atom off the
central variable or a body equality between an individual and a neighbour;
a body of two concept atoms on neighbour variables passes. So KM's CB route
**neither** performs `DataSing`'s nominal encoding **nor** declines a kept
singleton: the clause goes to the engine as it is, and Hyper instantiates it
only with terms of one context (two Skolem successors, a successor and the
predecessor, and `x` through `z ↦ x`). The consequences are:

* soundness is unaffected (`hyperE_valid` holds for every clause);
* completeness is not covered: the clause is not guarded, so every theorem
  of this document excludes it, and the instantiation never merges data
  nodes of two different elements. For decided values this loses nothing in
  the probes (data nodes are leaves whose labels are fixed by the value's
  decided memberships), but for a value with an undecided membership two
  subjects could give one value contradictory labels, which only a global
  merge refutes. No probe has shown a wrong answer; none was built for
  undecided values (opaque literals).
* `DataSing` therefore remains an encoding that the frontend does not use;
  closing the gap needs either that encoding in the frontend (a nominal
  concept per kept value on the positive route) or a proof that the local
  instantiation is complete for leaf data nodes with decided memberships.

**Probes** (`tools/cb_differential/s28_probes/l1`–`l7`; routes default,
`nominals`, `ht_full`, and `cb_plain1` for `l1`–`l5`, `l7`): a reflexive
role next to a functional one (inside the condition); `Reflexive(r)`,
`r ⊑ s`, `≤ 1 s` (unsatisfiable `A`); Self on an inverse-functional role;
Self through a sub-role of a functional role with a chain `s∘s ⊑ t`;
`≤ 1 s.B` over a super-role of a Self role; `≥ 2 s` counting a loop; Self
with functionality in an ABox. The ones outside the condition (`l2`–`l5`,
`l7`) are answered correctly too, so the engine handles `x ≈ z` correctly
on them; all agree with HermiT 1.4.

### 4.43 Value singletons: the CB route declines what it cannot guard (`CBAlg/DataSingRoute.lean`)

Added 2026-11-29 (twenty-ninth session). Work item 1 of section 6, item 28.

**Counterexample.** `tools/cb_differential/s29_probes/v2`: `A ⊑ ∃r.B ⊓ ∃s.C`,
`B ⊑ ∃dp.{"été"} ⊓ ∀dp.xsd:Name`, `C ⊑ ∃dp.{"été"} ⊓ ∀dp.¬xsd:Name`. KM's
datatype oracle cannot decide whether the string `"été"` is an `xsd:Name`
(non-ASCII), so the frontend keeps the singleton clause of the value; the
two data nodes lie in two contexts, Hyper never matches the clause across
them, and the CB route published `CONSISTENT 1`, `DROPPED 0` without
`A ⊑ ⊥`. HermiT and KM's `ht_full` find `A ⊑ ⊥` (HermiT also `C ⊑ ⊥`,
which every KM route misses: the membership is undecided for KM's oracle,
a datatype gap outside this document). Values whose memberships are all
decided lose nothing in the probes (`v5`, `s27_probes/d1`–`d3`,
`data_probes/dp1`–`dp6`).

**Engine change.**

* reasoner.rs `guarded_neighbours`: the CB clause reader drops, and counts,
  every clause with a neighbour variable that no body role atom joins to
  `x`; a kept singleton is such a clause, so the CB answer carries
  `DROPPED ≥ 1` and is never published as complete.
* frontend/mod.rs: the singleton elision of docs/DATATYPES.md ("Value
  singletons", proved in `DataValueSingletonElision.lean` without reference
  to data assertions) now applies to every input, not only to inputs with
  data-property assertions. On the 150 corpus inputs that the CB race or the
  bridge publishes, 21 kept singleton clauses before; 2 keep them after
  (ore_ont_178 and 9635, both published by the bridge), all others have none.
* orchestrate/race.rs: the merge of a partial EL answer with the CB residue
  run took the EL worker's `dropped` count and lost the residue engine's;
  it now keeps the larger one (both the racing and the sequential merge).
  Without this, `v4` published `DROPPED 0` with the singleton dropped.

Effect: `v1`, `v2`, `v4` now publish `DROPPED 1` or `2` (honest, no silent
missing answer). `v4` (two data successors of one element with the same
undecided value and contradictory labels) was answered correctly before by
the local instantiation and is now only marked incomplete: the bridge
defers on it and the production route has no fallback to `ht_full`, which
answers it. The default route therefore loses that answer, openly.

**Lean** (`DataSingRoute`).

* `nbrGuardB`: the reader's check as a Boolean function on `OClauseE`.
* **`guardedE_iff`**: a clause is `GuardedE` iff its body has no Skolem term
  and it passes the check.
* `singCl_declined`, **`withSing_declined`**: the singleton clause fails the
  check, so a clause set with a kept singleton is declined.
* **`km_reader_entails_iff`**, `km_reader_unsat_iff`,
  `km_reader_consistent_iff`: for every clause set the reader accepts whole
  (`ReaderOK`), with Skolem-free bodies and `IneqOK`, one run of the engine
  instance with equality gives exactly the answers. So the guard hypothesis
  of the equality theorems is discharged by the route's own admission check.
* Non-vacuity: `nv_reader` (functionality passes, functionality with a
  singleton is declined); `DataSing.nv_sing_merge` shows that the singleton
  changes an answer, so declining it is necessary.

**Probes** (`s29_probes/v1`–`v5`, routes default, `nominals`, `ht_full`,
`cb_plain1`, against HermiT 1.4): see above; `v5` (a singleton range forced
from two elements, decided values) agrees everywhere.

**Differential and speed** (binary of 2703625f against the binary of
ecd2a002, 20 s limit, logs `$HOME/tmp/cb-algorithm/s29/diff-mix.log`,
`speed.log`). `gen_mix.py` seeds 0–149 (nominals, ABox, Self, data
properties), default route: 119 seeds answered by both binaries and by
`ht_full`, **0 differences** to `ht_full`, 0 differences between the two
binaries, no `DROPPED > 0`; 5 seeds answered only by the new binary (the old
one ran past 20 s), 3 by neither. Corpus: the 13 inputs that the CB route
publishes (`cb:inproc` in
results/benchmarks/2026-11-28-ht-engine-usage/default-592.tsv) and the 11
data-valued ones whose singletons are now elided: identical answers on all
24, total wall time 3.9 s against 5.2 s. Engine unit tests: 3,275 pass; the
21 known failures (hypertableau and CLI certificate tests that need an
external Lean checker) are unchanged; `incr_session`'s opaque-literal test
now expects `dropped 1` on its (exact) inconsistent answer.

**Not done.** The composed router theorems (`ComposedXL`) have no data
properties in their source language, so this result is stated for the
clause sets the reader accepts, not as a field of `SelfHypS`.

### 4.44 The run-level steps of the loop elimination (`CBAlg/HyperSelfRun.lean`)

Added 2026-11-29 (thirtieth session). Work item 1 of section 6, item 28 (the
draft of the twenty-ninth session, finished).

**Hyper.** `Foreign Lr`: a loop of a role outside the loop roles `Lr`.

* `instE_loop`: the engine's instance of an atom is a loop `R(x, x)` only
  for a Self atom of `R` or a role atom of `R` whose variable is sent to `x`.
* **`loop_head_guard`**: under `LoopOK Lr`, a foreign loop among the head
  instances needs a foreign loop among the body instances (the head atom's
  guard over a role outside `Lr` is matched against a loop of that role).
* **`eq_guard`**: an equation variable sent to `x` needs a foreign body loop.
* **`hyper_noForeign`**, **`hyperE_fwd_noForeign`**: if no body atom is
  matched against a foreign loop, the conclusion has none, no equation
  variable goes to `x`, and the inference is the model's Hyper on `elimSE O`.
* `nv_noForeign`: an inclusion `r(x, z) → s(x, z)` from a loop role to a
  counted role violates `LoopOK` and does derive the foreign loop; this is
  the case `LoopSrc.up` excludes.

**The other rules.** `EA` models KM's context atoms (a concept over a term,
a role between two terms, an equation; calc.rs `Pred`, `Lit`), `ren` renames
them into `EqGlobal`'s loop-free atoms (`R(t, t)` becomes `(.inr R)(t)`),
injectively (`ren_injective`).

* **`ren_up`**: Pred's substitution (engine.rs `backwards`) on an interface
  atom is `upA` after renaming; a child's loop `R(x, x)` becomes the parent's
  `R(f(x), f(x))`, which KM keeps as a head atom, renamed `(.inr R)(f(x))`.
* **`ren_down`**, **`ren_offer`**: Succ's substitution (`forwards`) on an
  atom over `f_i(x)` is `downA`; on a concept or loop over `x`, the offered
  atom over `y`.
* **`ren_rw`**: Eq's rewrite (calc.rs `Lit::rewrite`) of a context atom that
  is not a loop is `supR`'s rewrite. **`ren_rw_loop`**: on a loop KM rewrites
  one position, so `R(l, l)` becomes `R(r, l)` (not a context atom) and only a
  second rewrite gives `R(r, r)`, the renamed conclusion `(.inr R)(r)`.
* **`loop_of_up`**, **`loop_of_down`**, **`loop_of_rw`**: none of these rules
  makes a loop of `R` from an atom that is not a loop of `R`; Factor and Ineq
  touch only equations, which never mention `x`.

So every rule keeps the invariant, rule by rule. (Since the thirty-second
session both items below are proved, section 4.48: `LoopRun.der_inv` is the
induction over a whole run, `LoopRw.full_rw` the completion of the loop
rewrite.) **Not proved** at the time: the
induction over a whole run of the engine on `EA` clauses (there is no Lean
model of that run; the lemmas are its steps), and that the two-step rewrite
of a loop is always completed (the intermediate clause must stay eligible
for the second rewrite; probes `s30_probes/l8`–`l10`, where a successor
merged into its source turns its other roles into loops, agree with
HermiT).

### 4.45 Self together with individuals (`CBAlg/GroundSelf.lean`, `ComposedXA.lean`)

Added 2026-11-29 (thirtieth session). Work item 5 of the language plan,
for KM's ground route (a TBox without individuals, the ABox as ground facts
in the ground context, section 4.20).

**Clause level.** A TBox with loop atoms (`SClause`) and facts over
individuals; `renA` renames a role fact between one ground term and itself,
`r(o, o)`, into the loop concept `(.inr r)(o)`.

* **`elimA_consistent_iff`**, **`elimA_entails_iff`**: the TBox with loops
  and the facts have the answers of `elimS O` with the renamed facts. The
  model: a model `J` of the eliminated clauses is first pulled back to
  `D ⊕ Ind` (`pb`: each individual gets an element of its own with the
  labels of its value; equality-free clauses cannot tell), then doubled as
  in `FrontSelf`; individuals denote `(inr o, false)`. Distinct individuals
  are then distinct elements, so `r(o, p)` with `o ≠ p` is not a loop, and
  `r(o, o)` is the loop read off the loop symbol. (Without the pull-back the
  two copies would duplicate the individuals; that is why section 4.41 left
  Self with individuals out.)
* **`instGS_ren`**, **`hyperGS_fwd`**: the engine's ground Hyper with
  `x ↦ o` and a neighbour variable bound to `o` itself (matching the fact
  `r(o, o)`), renamed, is the ground instance of the loop-free instance
  clause with those variables sent to `x`.
* **`km_selfA_consistent_iff`**, **`km_selfA_entails_iff`**: one run of the
  engine instance with the ground context (`kmG`) on `elimS O` and the
  renamed facts gives the answers.

**Source level.** `trTX`: `FrontABox`'s clauses (`Front.tr` and the definer
clauses of the asserted concepts) lifted, plus `FrontSelf`'s loop clauses;
the facts are `trA`.

* `aboxX_consistent_iff`, `aboxX_entails_iff`: ALCHI axioms with Self axioms
  and an ABox have the answers of `trTX` and `trA` (the Skolem expansion and
  the reduct of `FrontABox` and `FrontSelf` together).
* **`km_aboxX_run_consistent`**, **`km_aboxX_run_entails`**: end to end, the
  run with the ground context on the interned `elimS (trTX …)` and the
  renamed facts.

**In the router** (`ComposedXA`). `routeXA` sends a source with Self axioms
and individuals to the new route `.selfA` when it has no number
restrictions, no RBox, no nominals, no negative role assertions, no
`DifferentIndividuals` and no `SameIndividual` (`SelfAOK`), and otherwise
where `routeX` sends it (`routeX_of_selfA`: the new route takes only
sources `routeX` declined). **`km_composedXA_entails`**,
**`km_composedXA_consistent`**: for every source the router does not
decline, the source answer iff KM's published answer of the picked route,
under that route's hypotheses (`SelfAHyp` for the new route: frontend
coverage, bridged inverse roles, a strict ground order).

**Non-vacuity.** `nv_selfA` (clause level: `∃r.Self ⊑ B`, `B ⊓ C ⊑ ⊥`,
`r(a, a)`, `C(a)`: inconsistent on both sides); `nv_aboxX_run` (source
level: `B ⊑ ⊥`, `∃r.Self ⊑ B`, `r(a, a)`: every hypothesis holds and the
run's ground context holds the empty clause); `nv_routeXA`, `nv_selfAHyp`
(the same source in the union: declined by `routeX`, taken by `routeXA`,
hypotheses met, inconsistent).

**Probes** (`tools/cb_differential/s30_probes/a1`–`a9`, routes default,
`nominals`, `ht_full`, `cb_plain1`, against HermiT 1.4): the loop fact with
`∃r.Self ⊑ B` against a disjointness, propagated through `∀s` to a second
individual, against `A ⊑ ¬∃r.Self`, an inverse Self, a reflexive role with
`∀r.C` against `¬C(a)`, a positive Self read by `∃r.A`, two individuals
`r(a, b)`, `r(b, a)` under `A ⊑ ¬∃r.Self` (consistent), an irreflexive role
with `r(a, b)` (consistent), and TBox subsumptions through a Self role with
an ABox. All agree on the default, `nominals` and `ht_full` routes;
`cb_plain1` refuses every input with an ABox (exit 3) except `a9`, where it
agrees.

**Not covered.** Self with individuals together with an RBox, number
restrictions, nominals (positive or negative), negative role assertions,
`DifferentIndividuals` or `SameIndividual` (the router still declines
those); the correspondence of the engine's whole ground run with loop atoms
to the run on the eliminated clauses (Hyper is `hyperGS_fwd`; the other
ground rules as in section 4.44, argued).

### 4.46 Number restrictions on roles with loops: the merge role (`CBAlg/FrontSelfQ.lean`, `FrontSRIQXQ.lean`, `ComposedXQ.lean`, `NVFrontSRIQXQ.lean`)

Added 2026-11-29 (thirty-first session). Item 2 of the language plan.

**Why `elimSE` needs the loop-role condition.** An instance of
`R(x,z₁) ∧ R(x,z₂) → z₁ ≈ z₂` with `z₁ ↦ x` has the head `x ≈ z₂`, an
equation between the centre and a neighbour, which `EqGlobal` does not admit
(`ShapeE.eqF`); dropping those instances loses answers (probe
`s30_probes/l8`).

**The merge role.** `elimQ O` (over concepts `Con ⊕ Rol`, roles
`Option Rol`, `none` the merge role `E`) contains, for every clause of `O`
and every set `T` of its neighbour variables, the instance with `T` sent to
`x` (`instQ`): loop atoms become the loop symbol `.inr R` as in `FrontSelf`;
an equation with one side sent to `x` becomes the head atom `E(x, t)` of its
other side `t` (`eqX`); an equation with both sides sent to `x` makes the
instance a tautology, which is left out (`trivT`). It also contains the
congruence clauses `E(x,z) ∧ B(z) → B(x)`, `E(x,z) ∧ R(x,z) → R_self(x)`,
`E(x,z) ∧ R(z,x) → R_self(x)` for the symbols of `O`, and
`E(x,z₁) ∧ E(x,z₂) → z₁ ≈ z₂`, `E(x,z) → E(z,x)`. No loop atom and no
equation with `x` remains.

* `selfQ_modelE`: a model of `O` with `E` read as identity and `R_self` as
  the loops of `R` is a model of `elimQ O`.
* `twoC_modelE`: two copies of the domain, Skolem successors and role edges
  between an element and itself go to the other copy, keep every guarded
  clause set with equality and leave no Skolem function with a fixed point.
* `red_smodelE`: from a model `J` of `elimQ O` without such fixed points,
  `red J` drops role edges into `E`-neighbours, reads the loop of `R` off
  `R_self`, and sends a Skolem successor that is an `E`-neighbour to the
  element itself; it is a model of `O`. For an instance with the variables
  `T` sent to the element, the other variables are not `E`-neighbours (their
  guards hold in `red J`), so every atom of `O`'s clause means in `red J`
  what its translation means in `J`; a collapsed Skolem term carries its
  concepts and roles to the element by the congruence clauses, and two
  collapsed Skolem terms are equal by functionality of `E`, so head
  inequations between Skolem terms survive.
* **`elimQ_entailsE_iff`**, **`elimQ_unsatE_iff`**,
  **`elimQ_consistentE_iff`**: `O` and `elimQ O` have the same answers, for
  every guarded `O` whose head inequations are between Skolem terms
  (`HneF`, KM's `≥ n R.C`); `elimQ_guardedE`, `elimQ_ineqOK`: the shape
  conditions of the equality procedure hold.
* **`km_selfQ_entails_iff`** (and `unsat`, `consistent`): one run of the
  engine instance with equality (`km_gen_rust_*`) on `elimQ O`.
* `kmSGX_hneF` (KM's clause set for SRIQ with Self meets `HneF`), and
  **`km_sriqgxq_entails_iff`**, **`km_sriqgxq_unsat_iff`**,
  **`km_sriqgxq_consistent_iff`**: SRIQ with Self, reflexive and
  irreflexive axioms on simple roles and number restrictions on simple
  roles, **without `LoopOK` or `LoopSrc`**.
* **`km_composedXQ_entails`**, **`km_composedXQ_consistent`**: the router of
  `ComposedXA` with the Self route answered by the run on the clause set
  with the merge role; its hypotheses `SelfHypQ` are `SelfHypS` without the
  loop roles.

**What this does not say about KM** (until the thirty-third session; since
then KM's CB engine runs on `elimQ` for these inputs, section 4.49). KM's
engine did not build `elimQ`: it ran on the clauses with loop atoms, sends `x ≈ y` to the predecessor and
rewrites with `f(x) ≈ x`. The theorems above are about the Lean model of the
engine's run on `elimQ`; that this run and KM's run publish the same answers
is supported by probes, not proved. Item 29's plan (merging a successor into
its node inside `EqGlobal`) would prove it for KM's run and stays open; the
alternative is to make the engine build `elimQ` itself for counted roles
with loops (an engine change, not made). Section 6, item 31 (thirty-second session)
states what the `EqGlobal` change involves and proposes the engine change.

**Non-vacuity** (`NVFrontSRIQXQ`): `Reflexive(r)`, `Functional(r)`,
`A ⊑ ∃r.C` (the shape of `l8`): no loop-role set exists
(`nv_not_loopSrc`), every hypothesis of `km_sriqgxq_entails_iff` holds and
the run reads off `A ⊑ C` (`nv_sriqgxq_entails`); as a source of the union it
goes to the Self route (`nv_routeXQ`), meets `SelfHypQ` (`nv_selfHypQ`) and
not `SelfHypS` (`nv_not_selfHypS`).

**Probes** (`tools/cb_differential/s31_probes/q1`–`q12`, log
`$HOME/tmp/cb-algorithm/s31/probes1.log`): inverse-functional Self roles
(`q1`, `q7`), `≤ 1 r` and `≤ 2 r` with a loop on `r` (`q2`, `q3`, `q12`),
functional Self roles with `∀`, disjointness, nested existentials and a
super-role (`q4`–`q6`, `q11`), `≤ 1 r.C` and `≥ 2 r.C` with a loop (`q8`,
`q9`), functional and inverse-functional together (`q10`). Default,
`nominals`, `ht_full` and `cb_plain1` agree with HermiT on all twelve.

### 4.47 Self with an ABox and an RBox (`CBAlg/GroundSelfSRI.lean`, `ComposedXR.lean`, `NVGroundSelfSRI.lean`)

Added 2026-11-29 (thirty-first session). Item 4 of the work list, the RBox
part.

`GroundSelf`'s clause-level theorems (`elimA_*`, `km_selfA_*`) hold for any
guarded clause set with loop atoms, so the RBox case is a frontend matter:
KM's clause set is `GroundSRI`'s `frS` (with the automaton and marker
families of `mkS`) and the loop clauses `selfClM` (those of
`FrontSRIQX.selfClG` without equations).

* `src_of_kmAX`, `kmAX_of_src`: the clause set with loop atoms and the ABox
  facts have the source's models; the RBox closure keeps the loops of a
  simple role (`role_closeR_simple`), so the Self axioms survive the
  closure.
* **`sriX_abox_consistent_iff`**, **`sriX_abox_entails_iff`**; and
  **`km_sriX_abox_run_consistent`**, **`km_sriX_abox_run_entails`**: one run
  of the engine with the ground context on the interned loop-free instances
  and the renamed facts gives consistency and every subsumption, for ALCHI
  axioms, an RBox (inclusions, inverses, chains, transitivity), Self axioms
  on simple roles and an ABox of class-name and role assertions.
* **`km_composedXR_entails`**, **`km_composedXR_consistent`**: the router
  `routeXR` sends a source with Self axioms and individuals and without
  number restrictions, nominals, negative role assertions or identity
  assertions (`SelfROK`) to this route when `ComposedXA`'s `.selfA` does not
  take it.

Not covered: Self with nominals, identity assertions, negative role
assertions, or number restrictions together with individuals (all need
equality or nominals in the ground context, H3/H5).

**Non-vacuity** (`NVGroundSelfSRI`): the SRIQ probe `t1` (`Trans(r)`,
`r ⊑ s`, KM's automaton) with `C ⊑ ¬∃u.Self` and the ABox `A(a)`,
`u(a, a)`; every hypothesis holds and the ground context holds the empty
clause (`nv_sriX_abox`); as a source of the union the old router declines
it, `routeXR` takes it (`nv_routeXR`), `nv_selfRHyp`,
`nv_usx_inconsistent`.

**Probes** (`s31_probes/r1`–`r7`, log `$HOME/tmp/cb-algorithm/s31/probes2.log`):
the witness (`r1`), Self through a sub-role and an inverse sub-role with a
loop assertion (`r2`, `r4`), Self with a chain (`r3`), a loop through a
transitive super-role (`r6`), no loop (`r5`), a consistent case (`r7`).
Default, `nominals` and `ht_full` agree with HermiT; `cb_plain1` refuses the
ABox inputs (exit 3, `unsupported: route cb_plain1 drops … ABox assertions`),
correctly.

### 4.48 KM's loop rewrite and the whole run on loop atoms (`CBAlg/LoopRw.lean`, `LoopRun.lean`, `NVLoopRw.lean`, `NVLoopRun.lean`; change to `EqPred.lean`)

Added 2026-11-29 (thirty-second session). Item 4 of the work list (the
whole-run induction and the two-step loop rewrite of section 4.44).

**KM's order and maximality** (`LoopRw`). `kle` transcribes calc.rs `lteq`
with the default flags for literals without individuals: equations by the
multiset extension of the term order, an (in)equation below a predicate
with a term at least its larger side, `pred_lteq_base` for predicates (atoms
over `y` at the bottom, concepts on one term incomparable, otherwise
term-major, role atoms with the same largest term lexicographic on
`(source, target, role)`, a concept below a role on the same largest term).
`KMax` is clause.rs `compute_max_head_mask`. `EqClosed` is closure modulo
subsumption under engine.rs `eq_from_pred`/`build_eq`: `l ≈ r` maximal in
`c₀`, `p` maximal in `c` with largest term `l`, conclusion with `p`'s first
occurrence of `l` (calc.rs `Lit::rewrite`) replaced by `r`.

* `above_l`, `exists_kmax`: in a head whose terms are at most a Skolem term
  `l`, a predicate literal over `l` is below no other kind of literal, and
  some predicate literal over `l` is maximal.
* **`full_rw`**: in a state closed under `EqClosed`, for every `c₀` with
  `l ≈ r` maximal and every `c` whose head terms are at most `l`, the clause
  with every occurrence of `l` in `c`'s head predicates replaced by `r`
  (plus `c₀`'s side literals) is subsumed (induction on the number of
  occurrences of `l`; each step rewrites the maximal predicate over `l`).
* `ren_fullRw`, **`km_supRF`**, **`km_closed_supR`**: after the renaming
  (`HyperSelfRun.ren`, the loop `R(t, t)` as the loop concept at `t`; `renC`,
  `renS` keep the clauses made of context atoms) this is `EqPred.supRF`, the
  rewrite of every predicate atom over `l`; so the renamed state of a KM
  state closed under its Eq satisfies the field `supR` of `EqPred.Closed`,
  for any rank whose maximal equations are KM's (`hcomp`) and whose maximal
  predicate over `s` bounds the clause's terms (`hbnd`), when no equation
  mentions `x` (the loop-role fragment).
* `bnd_of_isMax`, **`km_closed_supR_ord`**: the bound `hbnd` follows from
  the term-major conditions of `EqPred.OrdOK` (`pp`, `pe`), so for a rank
  meeting `OrdOK` only `hcomp` (the rank's maximal equations are KM's)
  remains a hypothesis.

**The change to `EqPred`.** `EqPred.Closed.supR` now asks for the one-atom
rewrite `supR` **or** the full rewrite `supRF`; `pred_model` is proved for
both (in the reducible case of the step a clause whose atoms over the term
are all rewritten has no atom over it left, and its true atom is either a
side literal of the equation clause or the rewrite of an atom of `c` with
the same value). `EqProc` gives the first disjunct, so every earlier theorem
is unchanged.

**Why the disjunction is needed** (`NVLoopRw`). `f(x) ≈ y` and
`→ R(f, f) ∨ S(f, x)`: `R(f, f)` is maximal; its first rewrite
`R(y, f) ∨ S(f, x)` has `S(f, x)` maximal (`(y, f) < (f, x)`), so KM goes on
with `R(y, f) ∨ S(y, x)` and then `R(y, y) ∨ S(y, x)`. These five clauses
are closed (`nv_closed`), every hypothesis of `km_supRF` holds and the
renamed state subsumes the full rewrite (`nv_supRF`), but not the one-atom
rewrite of the loop concept (`nv_not_supR`).

**The whole run** (`LoopRun`). `Der O init succ` is the set of context
clauses that KM's rules derive from initial clauses for a successor map,
with no order or strategy condition (so it contains every run of the
engine): Hyper with the engine's instance `instE τ` (a neighbour variable
may go to `x`), Pred of an interface clause with `bwd` and premises for its
body, Succ and the offer with `fwd`, KM's one-position Eq into any head
literal, Factor and Ineq. `LoopInv Lr`: every role atom whose terms are
equal or both differ from `x` (a loop, or an intermediate atom of a loop
rewrite) has a role in `Lr`, and no equation mentions `x`.

* **`der_inv`**: if every ontology clause meets `LoopOK Lr` and the initial
  clauses meet `LoopInv Lr`, every derived clause does.
* **`der_hyper_elimSE`**: so every Hyper inference in a derivation matches
  no foreign loop, its head has none, and it is the model's Hyper on the
  instance clause `instSE (xsE τ oc) oc ∈ elimSE O` (`hyperE_fwd`).

**Non-vacuity** (`NVLoopRun`): loop role `r`, counted role `s`
(`Functional(s)`), `A ⊑ ∃r.Self`, `∃r.B ⊑ C`; all three clauses meet
`LoopOK` (`nv_loopOK`), the run derives the loop and then `→ C(x)` by Hyper
with `z ↦ x` (`nv_der`), and that inference is the model's Hyper on
`elimSE` (`nv_hyper`).

**What this closes and what it does not.** With section 4.44 the
correspondence between KM's run on loop atoms and the model's run on
`elimSE` is now proved for Hyper (whole run) and for Eq into predicates
(closure level, including the two-step loop rewrite); Pred, Succ and the
offer are the atom-level lemmas of section 4.44 (`ren_up`, `ren_down`,
`ren_offer`), which commute with `ren` clause by clause. Not proved: that
the renamed KM state meets the other fields of `EqGlobal.ClosedE` (Eq into
equations, Factor, Succ, Pred) as stated there, which needs the
correspondence of KM's order with the rank of `EqRust` on the renamed atoms
(`hcomp` is a hypothesis here); and everything for counted roles
with loops (section 6, item 31).

**Probes** (`tools/cb_differential/s32_probes/m1`–`m8`, log
`$HOME/tmp/cb-algorithm/s32/probes1.log`): a successor merged into its
predecessor through `InverseFunctional(p)` (or `Functional(p⁻)`) that
carries `∃R.Self`, read by `∃R.Self ⊑ G` (`m1`), through a sub-role (`m2`),
in a disjunction (`m3`), against `Irreflexive(R)` (`m4`), read through an
inverse role from another successor (`m5`), with `∃R.(∃R.Self)` (`m6`),
without the merge (`m7`), with a conjunctive filler (`m8`). Default,
`nominals`, `ht_full` and `cb_plain1` agree with HermiT on all eight.

Probes for the open items H3 and H5 (`s32_probes/n1`–`n10`, log
`$HOME/tmp/cb-algorithm/s32/probes2.log`; outside every theorem): a
functional role into a nominal against a disjoint filler (`n1`), `{o}` with
at most one `r`-predecessor and two distinct predecessors (`n2`), an
inverse-functional role into a nominal merging two individuals (`n3`),
`≤ 1 r` with two asserted successors that are different or disjoint
(`n4`, `n5`), a functional role with an asserted successor against the
existential's filler (`n6`), `≥ 2 r.B` with `B ⊑ {o}` (`n7`), Self at a
nominal read through `≤ 1 r` (`n8`), `≤ 1 r` with an asserted loop
`r(a, a)` (`n9`), `≤ 1 r` with `hasValue` merging the existential's
successor into the nominal (`n10`). Default, `nominals` and `ht_full`
agree with HermiT on all ten; `cb_plain1` refuses nine of them (exit 3,
nominals or an ABox) and agrees on `n4`.

### 4.49 KM runs on the merge-role form; the remaining closure fields of the renamed state (`engine/src/selfq.rs`; `CBAlg/SelfQRust.lean`, `SelfQRoute.lean`, `LoopRwOrd.lean`, `LoopRwEq.lean`, `NVLoopRwOrd.lean`, `NVLoopRwEq.lean`)

Added 2026-11-29 (thirty-third session). Item 1 of the work list, by the
engine change proposed in section 6, item 31, and the `hcomp` item.

**The engine change.** A new pass `selfq::prepare` runs in `Reasoner::new`
(and `RetainedCbReasoner::new`), between the clausifier's JSON clauses and
the CB engine's reader; preprocess.rs is unchanged. It returns Lean's
`FrontSelfQ.elimQ` of the clause list when all of the following hold, and
leaves the input untouched otherwise:

1. some clause has a loop atom `R(x, x)`;
2. every clause lies in `elimQ`'s source language (`SClauseE` with `HneF`):
   terms are `x`, neighbour variables and `f(x)`; a role atom has `x` on one
   side or is a loop at `x`; a head equation has no `x` side and no
   individual; a body equation (the reader's head inequation) is between
   Skolem terms;
3. no loop-role set makes every clause meet `FrontSelfE.LoopOK`: the pass
   computes the least set closed under the Horn part of `LoopOK` (roles of
   Self heads; a role atom over a variable whose body guards are all loop
   roles) and tests `SelfQRoute.loopOKb` on every clause with it; the guard
   condition is antitone, so the least set decides existence;
4. no clause has more than 12 neighbour variables (`MAX_VARS`, a bound on the
   `2^k` instances; above it the pass declines and the old run is used);
5. neither `KM_NO_SELFQ` nor the certificate modes (`KM_CB_LIVE_STATE`,
   `KM_CB_LEAN_REQUIRED`, whose checker compares the run with the
   untransformed clauses) is set.

The retained (incremental) CB engine sends every insertion to a fresh
engine when its base has a loop atom or the insertion does
(`OrderingRouterChanged`), so the pass is always computed on the whole
clause set.

**Correspondence with Lean** (`selfq.rs` header):

| Lean (`FrontSelfQ`) | `selfq.rs` |
|---|---|
| `Con ⊕ Rol`, `.inr R` | concept names plus `__self__<k>__<role>` (fresh, internal, never published) |
| `Option Rol`, `none` | role names plus `__merge__` (fresh) |
| `svarsE oc`, `List.sublists` | `svars` (first occurrence, no repeats), `sublists` (same order) |
| `tQ`, `xT`, `eqX`, `keepQ`, `trivT`, `instQ` | `t_q`, `x_t`, the three cases of `inst_q`, `None` from `inst_q` |
| `congA`, `congC`, `congO`, `congI`, `congF`, `congS` | `cong_a`, `congruence` |
| `elimQ` (may repeat clauses) | `elim_q` (each congruence clause once; instances repeat only if Lean's do) |
| `LoopOK` | `loop_ok_exists` = `loopOKb` on the least loop-role set |

The differential check `SelfQRust.lean` is generated by the engine test
`selfq::tests::export_lean_differential` from KM's clauses of the 27 probes
on which the pass applies (`s28_probes/l2`–`l7`, `s30_probes/l8`–`l10`,
`s31_probes/q1`–`q12`, `s32_probes/n8`, `self_probes/sf10`, `sf11`, `sf14`,
`sriq_probes/x4`, `sriqx_probes/x7`): for each, the source clause set in Lean syntax
and the Rust output translated back, and `decide` proves that Lean's `elimQ`
of the first is the second as a set. A deliberately corrupted output
(`.inr` changed to `.inl` in one clause) fails the check. The Rust unit
tests (`selfq::tests`) check `l8` clause by clause, the `sublists` order, the
decline cases (a `LoopOK` input, an input with an individual or an `x ≈ y`
head) and fresh-name clashes.

**Lean: the choice is exact on both branches** (`SelfQRoute`).
`loopOK_of_b`: the Boolean test implies `LoopOK`.
**`km_selfRoute_entails_iff`**, **`km_selfRoute_unsat_iff`**,
**`km_selfRoute_consistent_iff`**: for every loop-role list `Lr`, if every
clause passes `loopOKb Lr` the run of the engine instance with equality on
`elimSE O` gives the answers of `O`, and otherwise the run on `elimQ O`
does; so for every guarded `O` with `HneF` and `IneqOKS`, whichever form
KM's pass hands to the engine, the theorems of sections 4.40 and 4.46 are
about that run. Non-vacuity: `nv_route_keep` (the witness of `NVLoopRun`
passes with `Lr = [r]`), `nv_route_merge` (the clauses of `l8` fail for
every `Lr`).

**Lean: `hcomp` removed** (`LoopRwOrd`). `hcomp_of_ord`: if a rank meets
`EqPred.OrdOK` and orders positive equations with the same larger side by
the smaller side (`EqSmall`, which is calc.rs `lteq`'s multiset comparison),
an equation that is maximal for the rank in a renamed clause is maximal for
KM's order in the clause (the cases of `kle` above an equation are a
predicate with a term at least its larger side, an equation or inequation
with a larger larger side, an inequation with the same larger side, and an
equation with the same larger side and a larger smaller side; the renaming
keeps the term of a loop). **`km_closed_supR_km`**: `km_closed_supR_ord`
without `hcomp`. `rlr_eqSmall`, **`km_closed_supR_rlr`**: `EqRust`'s rank
`rlr` meets `EqSmall`, so for that rank the predicate field holds with no
order hypothesis.

**Lean: the other fields of `EqPred.Closed`** (`LoopRwEq`). `EqEClosed`
transcribes engine.rs `build_eq` with an equation or inequation target and
`factor_with_evidence` as closure modulo subsumption (both premises
maximal for KM's order; `t ≉ t` dropped). `kmax_of_isMax`: the maximality
transfer for both polarities (with `EqSmallN` for inequations, and bodies
without equations, which holds for KM's context clauses).
**`km_closed_eq`**: the renamed state of a KM state closed under `EqEClosed`
meets `supP`, `supN` and `fact`. **`km_closed_rlr`**: with
`km_closed_supR_rlr`, the renamed state is `EqPred.Closed` for `rlr`, for
every KM state closed under its Eq rules and Factor whose head equations are
oriented and do not mention `x`.

**Non-vacuity**: `nv_rlr` (`NVLoopRwOrd`: in `NVLoopRw`'s closed state,
`f ≈ y` and `S(f, x)` are maximal for `rlr`, and `km_closed_supR_rlr` gives
a subsumed rewrite), `nv_eqE`, `nv_closed_rlr` (`NVLoopRwEq`: the same
state is closed under `EqEClosed` and its renaming is `EqPred.Closed` for
`rlr`).

**What this does and does not say about KM.** With the pass, the clause set
KM's CB engine saturates is, on the probes and by construction, `elimQ` of
KM's clauses whenever a counted role has loops, and the clause set with loop
atoms (covered by `km_selfE_*`) otherwise; so `km_selfQ_*`,
`km_sriqgxq_*` and `km_composedXQ_*` are now statements about the clause
set of KM's own run. They remain statements about the Lean model of the
engine's saturation (`saturateE` with `rustSetupE`), as every end-to-end
theorem of this document is; that engine.rs performs that saturation is the
engine-state work owned by `goal/cb-refine`. The renamed-state results
(`km_closed_rlr`) concern KM's run on loop atoms (inputs where the pass
declines), and cover the `EqPred` fields; the `EqGlobal.ClosedE` fields
for Succ and Pred against `EqRust`'s rank are not proved.

**Tests** (logs in `$HOME/tmp/cb-algorithm/s33/`). `cargo test --release
--no-fail-fast` (`ctest_raw.log`): library 3,281 pass, 21 fail — the same
21 checker-dependent tests as before (hypertableau and CLI certificate
tests); 8 integration tests fail (data-property tests in
`constant_data_rule_normalization`, `data_properties_cli`,
`data_range_corners`, `empty_and_universal_data_ranges`,
`integer_data_rule_normalization`, `integral_datatype_difference`), and the
same 8 fail with the pass switched off (`KM_NO_SELFQ=1`), so they are not
caused by it (they were caused by commit 2703625f, section 4.50, "Tests"). Probes (`probes_new.log`, `probes_plain.log`): all 100 Self
probes (every probe file with `ObjectHasSelf`, reflexive or irreflexive
axioms, plus `s30`–`s32`; three more are invalid OWL 2 DL and refused by
HermiT and KM alike) agree with HermiT 1.4 on `default`, `nominals` and
`ht_full`; the pass applies on 6 `default`, 25 `nominals` and 27
`cb_plain1` runs; on `cb_plain1` 77 agree and the other 23 are refusals
(exit 3, ABox or nominals), as before.

**Cost.** KM's clause for `≤ n R` has `n + 1` neighbour variables, but every
pair of them carries a head equation, so every set `T` with two variables is
a tautology (`trivT`) and the clause gives `n + 2` instances, not `2^(n+1)`;
the exponential case is a clause with many neighbour variables and no
equations between them, which KM's normal form does not produce (the bound
`MAX_VARS = 12` declines the pass above it). Probes `s33_probes/k1`–`k7`
(`A ⊑ ∃r.Self`, `A ⊑ ≤ n r` for `n = 1..7`, `A ⊑ ∃r.B` and two readers): the
pass turns 21 clauses into 25–31 instances plus 7 congruence clauses,
answers agree with HermiT on all four routes, and the run takes 26–32 ms
with or without the pass (best of three, `cb_plain1`); on `l8`, `q3`, `q12`
the same. Corpus (`speed_cb13.log`, `speed_self.log`): the 13 ontologies the
CB route publishes in `results/benchmarks/2026-11-28-ht-engine-usage/default-592.tsv`
and the 51 corpus files under 8 MB with Self, reflexive or irreflexive
axioms (39 finish within 60 s, 4 time out and 8 are refused with exit 2,
identically on both binaries): sorted output byte-identical to the binary
before the change on all 64, total time 2.2 s against 2.5 s (13 CB
ontologies) and 116 s against 119 s (39 Self files). **No corpus ontology
triggers the pass**: of the Self files, 13 reach the CB reader and keep
their clauses because a loop-role set exists (`LoopOk`), 7 are outside the
pass's language (individuals or equations with `x`), the other 31 do not
reach the CB reader (other routes).

### 4.50 At-least restrictions with an ABox on the ground route (`engine/src/ineqdrop.rs`; `CBAlg/AtLeastGround.lean`, `ComposedXN.lean`, `NVAtLeastGround.lean`, `NVComposedXN.lean`)

Until this session no theorem covered number restrictions together with
individuals: the ground route needs `X = []` (`GroundHyp.noX`), because the
Lean ground context has no equality. KM writes `A ⊑ ≥ n r.C` as `n` Skolem
successors and, for every pair `i < j`, the clause
`Q(x) ∧ f_i(x) ≈ f_j(x) → ⊥` (`FrontCard.atLeastCl`, checked against
`km ofn` output for `n = 2, 3`). Such an inequation can never be refuted
when nothing derives an equation, so it is dropped.

**Clause level** (`AtLeastGround`, section `Drop`). `NeOnly N`: no clause
has a head equation and every head inequation is between two *different*
Skolem terms `f(x)`, `g(x)`. `dropNe N` keeps the clauses without
inequations.

* **`consistentAE_iff`**, **`entailsAE_iff`**: for `NeOnly N` and any ground
  facts `A`, `N` with `A` is consistent iff `dropNe N` with `A` is, and
  `B ⊑ C` holds for `N` iff it holds for `dropNe N`. Proof: a copy model
  (`cpI`) on `D × Option F` in which the value of `f` at `(d, _)` is
  `(f(d), some f)`; concepts and roles read the first component, individuals
  are `(o, none)`. Every equality-free clause holds in the copy iff it holds
  in the original (`holdsO_cp`, `holdsG_cp`), and an inequation between
  different Skolem symbols is always true (`modelE_cp`).

**Source level.** `trQA` is `FrontQG.trQG` (ALCHI with number restrictions
over inverse roles and complex fillers) with the definers of the asserted
concepts, `trAQ` the ABox facts.

* **`atl_consistent_iff`**, **`atl_entails_iff`**: an ontology of ALCHI
  axioms, number restrictions of any of KM's four kinds and an ABox of class
  and role assertions has the consistency and the subsumptions of `trQA`
  with `trAQ` (Skolem expansion `skQG` one way, reduct `red ∘ resI` the
  other).
* **`trQA_neOnly`**: with only at-least restrictions (`AtLeastOnly`), KM's
  clauses meet `NeOnly`.
* **`km_atl_abox_run_consistent`**, **`km_atl_abox_run_entails`**: for such
  an ontology, consistency and every `A ⊑ B` are read off one run of the
  engine's ground context (`kmGRun`, KM's order, central strategy, any strict
  ground order) on `dropNe (trQA …)` and `trAQ`: consistent iff the ground
  context lacks the empty clause; `A ⊑ B` iff the ground context holds the
  empty clause or the query context of `A` holds the empty clause or
  `→ B(x)`.
* **`km_composedXN_entails`**, **`km_composedXN_consistent`**: the router
  `routeXN` sends every source that `ComposedI`'s router would send to the
  ground run and that has at-least restrictions only, no RBox entries, no
  Self, nominals, negative or identity assertions (`AtlOK`) to the new route,
  and every other source where `ComposedXR` sends it; one statement covers
  all routes.

**Engine change** (`engine/src/ineqdrop.rs`, hooked into `Reasoner::new`
and `RetainedCbReasoner::new` after the `selfq` pass, only when `selfq`
did not apply). On the `nominals` route (`KM_NOMINALS`), when the clause set
meets `NeOnly` (no head equation; every body equation between `f(x)` and
`g(x)` with `f ≠ g`) and has an inequation, the engine runs on `dropNe` of
it. Any head equation (DL8 of a TBox nominal, `≤ n`, `Functional`, `≥ n` on
the left), and any other body equation (between individuals, or `f(x) ≈
f(x)`), leaves the input unchanged. The retained engine refuses an addition
(fresh engine) when the pass applied or when the addition has an equation.
`KM_NO_INEQDROP=1` switches it off, `KM_DIAG_INEQDROP=1` reports it; unit
test `ineqdrop::tests::drops_only_skolem_inequations`.

**Non-vacuity.** `nv_atl_bot` (`A ⊑ ≥ 2 r.B`, `B ⊑ ⊥`, `A(a)`: every
hypothesis holds and the ground context holds the empty clause),
`nv_atl_entails` (`A ⊑ ≥ 2 r.B`, `∃r.B ⊑ C`, `A(a)`: the run reports
`A ⊑ C`), `nv_atl_neOnly` (the clause list has an inequation clause and
meets `NeOnly`); `nv_routeXN`, `nv_atlHyp`, `nv_xn_bot` (probe `a4`:
`A ⊑ ≥ 2 r.B`, `∃r.B ⊑ D`, `A(a)`, `¬D(a)` is routed to the new route, meets
every hypothesis, and its run holds the empty clause).

**Probes** (`tools/cb_differential/s34_probes/a1`–`a14`, log
`$HOME/tmp/cb-algorithm/s34/probes1.log`): at-least restrictions with an
ABox, through inverse roles, role inclusions, complex fillers, universal
restrictions at the individual, role assertions into the counted element,
two levels of `≥ 2`. Default, `nominals` and `ht_full` agree with HermiT on
all fourteen; the pass applies on the `nominals` route for `a1`–`a7`, `a11`,
`a14` and declines, correctly, on `a8` (`≥ 2 r.{o}`: DL8), `a9`
(`Functional`), `a10` (`≥ 2 r.B ⊑ C`), `a13` (`≤ 1 r.B`): head equations,
and `a12` (`DifferentIndividuals`: an equation between individuals).

**Tests: the 8 data-property integration tests.** Run on clean exports
(`git archive`, file times refreshed so that cargo rebuilds; script
`$HOME/tmp/cb-algorithm/s34/dptest.sh`, logs `$HOME/tmp/cb-algorithm/s34/dptest/`)
of `constant_data_rule_normalization`, `data_properties_cli`,
`data_range_corners`, `empty_and_universal_data_ranges`,
`integer_data_rule_normalization`, `integral_datatype_difference`: all 62
tests pass at 4eaa3789 (base of the branch), 7389f08b and 583338de; the same
8 fail at 2703625f, 35547123 and 2f939fcb. **They started failing with
2703625f** (twenty-ninth session: the CB clause reader drops every clause
with an unguarded neighbour variable, the kept value singleton
`v(y₀) ∧ v(y₁) → y₀ ≈ y₁` among them). The failures are refusals of forced
routes (`nominals`, `cb_plain1`, `certified_nominals`: "drops 1 clause"),
`"dropped": 1` where the test expects 0, and on `--route auto` answers
published with `DROPPED 1` that lack a consequence (`dense_count` lacks
`C ⊑ ⊥`, `data_property_rows_match_hermit` lacks the `DISJOINTDATAPROP`
rows). None is a silent wrong answer: every one is flagged. Before
2703625f the CB route kept the singleton and these inputs happened to come
out right, but `s29_probes/v2` shows the kept singleton can lose an answer
silently, so reverting is not a fix. Not fixed here: the fix is for the
automatic router to send an input whose frontend keeps a value singleton to
a route that represents it (or for the frontend to write a kept singleton
as the nominal of `DataSing`, which `DataSing.sing_*` proves exact); both
are routing or frontend changes outside this branch's proof work. (An
earlier attempt in this session ran every commit from one cargo target with
the archive's old file times; cargo then reused the first build, which
made every commit look green. The results above are from the rerun.)

**What this does not cover.** At-most restrictions, functionality and
at-least restrictions on the left with individuals (they need equality in
the ground context: merging, `x ≈ o` atoms, Eq and Nom, KM's `K + K''`
extra nominals); at-least restrictions together with TBox nominals of any
polarity (DL8 is a head equation; with negative nominals only, the
`NomNeg` argument that DL8 is inert would let the pass ignore DL8, which is
not done), with an RBox of chains or transitivity (KM's marker encoding is
not composed with `trQA`), or with `SameIndividual`/`DifferentIndividuals`
(the pass declines `a ≈ b → ⊥`). The run is the Lean model's ground
saturation, as for every ground theorem here, not engine.rs itself.

### 4.51 Kept value singletons as guarded local singletons (`engine/src/frontend/datatypes.rs`, `reasoner.rs`; `DataSingLocal.lean`, `CBAlg/DataSingRoute.lean`)

Added 2026-11-29 (thirty-fifth session). Fixes the regression of 2703625f
(section 4.50, "Tests"): 8 of the 62 tests in the six data-property test
files failed, because the CB reader drops the unguarded singleton clause
`v(y₀) ∧ v(y₁) → y₀ ≈ y₁` that the frontend keeps when some construct
forces two data successors apart.

**Why not the nominal of `DataSing`.** The coordinator proposed writing a
kept singleton as the nominal `v ⊑ {o_v}`, which `DataSing.sing_*` proves
exact. That cannot make the tests pass: `cb_plain1` (plain CB, no nominal
machinery) must answer `complement_of_literal_and_literal_on_every_route`
exactly and refuses every input with a nominal ("drops 1 nominal"); the HT
bridge also reads the singleton clause itself (`datatype_singleton_clause`)
and defers when it is missing. So the singleton clause stays in the shared
clause stream, and a guarded replacement is added next to it.

**Engine change.**

* `datatypes::SingletonMode` (`Keep`, `Elide`, `Local`) replaces the Boolean
  of `datatype_relation_clauses_with` (which keeps its old meaning). In
  `Local` mode (no `HasKey`; set by frontend/mod.rs when the elision gate is
  closed) every *fully decided* value keeps its singleton clause and also
  gets its **local singletons** `p(x,y₀) ∧ q(x,y₁) ∧ v(y₀) ∧ v(y₁) → y₀ ≈ y₁`
  for every ordered pair of data roles of the clause set (capped at 20,000
  clauses per vocabulary). "Fully decided" is `value_fully_decided` with the
  data-property probe value left out of the values it must be related to.
  The probe value of `--data-properties` (a fresh literal of an unknown
  datatype) gets local singletons in `Local` and in `Elide` mode.
* reasoner.rs `localized_value_singletons`: the CB reader leaves out, without
  counting, the singleton clause of every value that has a local singleton;
  every other singleton clause is still dropped and counted (so `v1`, `v2`,
  `v4` of `s29_probes`, whose values are undecided, stay `DROPPED ≥ 1`).
* Rules no longer block the local form: a DL-safe rule is not in the CB
  clause stream (the rule worker reads the singleton clause).
* Both orders of every role pair are written. **Engine finding**: with only
  `p(x,y₀) ∧ q(x,y₁) ∧ …` the engine missed `A ⊑ ⊥` on `s35_probes/l1`
  (`DisjointDataProperties(p,q)`, `p` ranging over `{1}`, every element with
  `q` value `1`, `A ⊑ ∃p.⊤`), while the clause with the roles swapped found
  it (`$HOME/tmp/cb-algorithm/s35/l1_d.json` against `l1_e.json`/`l1_f.json`,
  `km engine`). The symmetric-group pruning (`clause.rs sym_groups`) does not
  apply to this clause, so some other step of the Hyper join drops one of
  the two assignments of an asymmetric two-neighbour body. KM's own
  normal form has no such body (its `≤ n` clauses use one role), so no
  published answer is known to be affected; the run-level question belongs
  to `goal/cb-refine`.

**Lean** (`DataSingLocal`, two-sorted language of `TwoSortedDL`).

* `AtLeast.image_inj`; **`eval_reading_iff`**: if the node reading `ρ`
  respects the labels of every data successor and is injective on the data
  successors of each element (`LocalInj`), every concept has the same
  extension in the clause model and in its reading, with no gate;
  **`reading_models_local`**: the reading is a model of every axiom list
  of the language (counting, `DisjointDataProperties`, data assertions).
* **`decidedReading_localInj`**: the reading `ρ⁻` of
  `DataValueSingletonElision` is `LocalInj` under the local singletons of
  the fully decided values (`LocalSingletons`) and `UndecidedInj` (the
  undecided successors of one element are read apart, the datatype
  abstraction's obligation, as `UndecidedRealizable`).
* **`local_singleton_sound`**, **`real_model_local`**,
  **`local_consistency_iff`**, **`local_subsumption_iff`**: for every axiom
  list, consistency and `A ⊑ B` in OWL are exactly those of the clause
  models with the decision clauses and the local singletons of the fully
  decided values. Before, `DataValueSingletonElision` covered only inputs
  that pass its gate (no construct forcing two data successors apart).
* **`fresh_localize`**, **`fresh_subsumption_iff`** (the probe value): for
  axioms that either mention neither the value `v` nor a probe class or are
  probe definitions (`S ≡ ∃p.{v}`, `T ≡ S ⊓ S'`, `ProbeAx`), with no decision
  implying `v`, a clause model with the local singletons of `v` has, for
  every element `x`, a clause model with the singleton clause of `v` that
  keeps every local singleton and the classes of `x` (the copy model `copyI`:
  every other element gets copies of its data successors without `v` and
  loses its probe classes). So over clause models the local singletons of
  the probe value give exactly the answers of its singleton clause.
* `CBAlg.DataSingRoute`: `locCl`, `locals`, **`locCl_accepted`** (a local
  singleton passes the reader's guard check, unlike `singCl`),
  **`modelE_locCl`** (what it says in a model), `reader_locals`,
  `bodyNoF_locals`, `ineqOK_locals`, and **`km_local_entails_iff`**,
  `km_local_unsat_iff`, `km_local_consistent_iff`: the clause set with the
  local singletons is answered exactly by one run of the engine instance.
* Non-vacuity: `nv_gate_fails` (`A ⊑ ≥ 2 u.{v}` closes the elision gate),
  `nv_local_needed` (without local singletons a clause model has `A`
  nonempty), `nv_local_unsat` (with them `A` is empty), `nv_hyps` (a model
  meeting every hypothesis); `nv_fresh_shape`, `nv_fresh_unsat` (the
  `DisjointDataProperties` probe of two roles with disjoint ranges is empty
  under the local singletons of the probe value), `nv_fresh_needed` (and
  not without them); `nv_locCl`.

**What the theorems do not cover.** (1) The two parts are separate: the
decided-value theorem is stated against OWL with `fullyDecided` relative to
*every* data name, the probe theorem at the clause level; the frontend also
localizes a value whose only undecided relation is to the probe value
(`t5` of `data_properties_cli` needs it), which neither theorem covers
alone (the argument: the probe value is seen only at the query element, so
merging across elements changes only probe classes elsewhere). (2) The
two-sorted language is not linked formally to KM's clause stream (as for
the elision theorem). (3) The engine run is the Lean model's saturation,
and the asymmetric-body finding above is outside it.

**Tests.** The six data-property test files: **62 of 62 pass** (log
`$HOME/tmp/cb-algorithm/s35/dp.log`). Probes (`s35_probes/l1`–`l7`: counting
over value covers, disjoint data properties, functional super-properties,
equal values of two datatypes, cross-element values; `s29_probes/v1`–`v5`,
`data_probes/dp1`–`dp6`, `s27_probes/*`; routes default, `nominals`,
`cb_plain1`, `ht_full`; log `$HOME/tmp/cb-algorithm/s35/probes1.log`): every
answer agrees with HermiT, or is refused (exit 3) or published with
`DROPPED > 0`; no silent difference. `v2` keeps its honest `DROPPED 1`.

**Corpus and full tests.** On 34 corpus inputs (the 22 CB- and
bridge-published data-valued inputs of section 4.43 and the 21 that kept
singleton clauses before 2703625f, overlapping), the binary of this change
and the binary of e518fb64 give byte-identical outputs on all 34, total
wall time 19.6 s against 21.4 s (log `$HOME/tmp/cb-algorithm/s35/speed.log`).
`cargo test --release --no-fail-fast`: 3,892 pass; the 21 failures are the
known checker-dependent tests (`full_test.failed`).

### 4.52 At-least restrictions with nominals of negative polarity (`engine/src/ineqdrop.rs`; `CBAlg/AtLeastNomNeg.lean`, `NVAtLeastNomNeg.lean`)

Added 2026-11-29 (thirty-fifth session). Work item 3 of section 6, item 33
(the first of the smaller extensions of section 4.50).

KM writes a nominal `{o}` as the class name `__nom__o` with DL7
`→ __nom__o(o)` and DL8 `__nom__o(x) → x ≈ o`. DL8 is a head equation, so
the inequation pass of section 4.50 declined every input with a nominal.
When every nominal occurs only negatively (`NomNeg`), DL8 can be left out.

**Lean** (`AtLeastNomNeg`).

* `NoNeg`, `AtlNeg`: an at-least restriction `A ⊑ ≥ n r.C` whose `A` has no
  negated nominal name and whose `C` no positive one; `SrcAtlNeg`: nominals
  only negatively in the axioms (`AxNeg`), the at-least restrictions and the
  class assertions; `abN`: the ABox with the DL7 assertions.
* `ext_shrink_rev`, `ghold_shrink`: shrinking the nominal names keeps such
  at-least restrictions true; `shrink_modelN`: a model of the ontology with
  the DL7 assertions, shrunk (`NomNeg.shrink`), is a model with the nominal
  semantics (`NomOK`).
* **`atlN_consistent_iff`**, **`atlN_entails_iff`**: the ontology with the
  nominal semantics has the consistency and the subsumptions (between names
  that are not nominals) of the same ontology with the DL7 assertions and no
  nominal semantics.
* **`km_atlN_run_consistent`**, **`km_atlN_run_entails`**: both are read off
  one run of the engine's ground context on `dropNe (trQA … (abN …))` (KM's
  clauses without DL8 and without the inequation clauses) and KM's facts
  with DL7, under the hypotheses of `km_atl_abox_run_*`.
* Non-vacuity (`NVAtLeastNomNeg`): `A ⊑ ¬{o}`, `A ⊑ ≥ 2 r.B`, `A(o)`:
  `nv_atlN_src` (every source hypothesis holds), `nv_atlN_inconsistent`,
  `nv_atlN_bot` (the run's ground context holds the empty clause),
  `nv_dl7_needed` (without DL7 the ontology is consistent).

**Engine change** (`ineqdrop.rs` `inert_dl8`): a DL8 clause `N(x) → x ≈ o`
whose `N` occurs in no clause head except DL7 facts `→ N(o)` is left out
with the inequation clauses, and the `NeOnly` check ignores it. A DL8 of a
nominal with a positive occurrence (`A ⊑ {o}`, `≥ n r.{o}`, a class
assertion `{o}(a)`) still blocks the pass. Unit test
`ineqdrop::tests::drops_only_skolem_inequations` (extended).

**Probes** (`s35_probes/n1`–`n5`: `A ⊑ ¬{o}` with `A(o)`, `∃r.{o} ⊑ C`,
`¬{o}` inside a counted filler, `∀s.¬{o}` asserted, `¬{a, o}`; routes
default, `nominals`, `ht_full`): all agree with HermiT. The pass applies on
`n1` only: on `n2`–`n5` KM's clauses carry the nominal in a head (the
definer of `∃r.{o}` is written in both directions, `¬{o}` through a
definer with the excluded middle `→ Q(x) ∨ __nom__o(x)`), so the clause
check declines although the source is in `SrcAtlNeg`; those inputs keep the
engine's unproved nominal run. Over all 410 probe files the `nominals`
route gives byte-identical outputs with and without this change, and the
pass applies on the nine `s34_probes` of section 4.50 and `n1`
(`$HOME/tmp/cb-algorithm/s35/cmp.log`, `applied.txt`). Widening the clause
check to the definer shapes needs a clause-level version of the shrink
argument for heads `Q(x) ∨ N(x)` (not done).
**Correction (thirty-sixth session, section 4.54):** the check above
skipped every ground fact `→ M(a)`, so KM's fact `→ __nom__o(a)` for a
class assertion `{o}(a)` did not block it, and DL8 was left out although
it forces `a = o`: a silent wrong answer (`s36_probes/p1`, "consistent"
for an inconsistent input). Replaced by the Lean-checked condition of
section 4.54, which also admits KM's definer shapes.

### 4.53 At-least restrictions with an RBox of chains and transitivity and an ABox (`CBAlg/AtLeastSRI.lean`, `NVAtLeastSRI.lean`)

Added 2026-11-29 (thirty-sixth session). Work item 2 of the list of section
6, item 34: the at-least route of section 4.50 composed with KM's marker
encoding of an RBox (section 4.21).

KM's clause set is `FrontSRIQG.kmSG` (the clauses of `trG`, the
`__ria__`/`__trans__`/`∀` marker clauses, the cardinality clauses), the
facts are `GroundSRI.trAS` (class-name and role assertions).

* `src_of_kmGA`, `kmGA_of_src`: the two model directions with an ABox. A
  model of the clauses and facts is closed under the RBox
  (`closeS_model`, `closeR_modelE`), which keeps every concept and adds
  role pairs only, so the facts stay true; its reduct is a source model.
  A source model's Skolem expansion `skQG` with the markers read by
  `MarkSound` is a model of the clauses and keeps the facts.
* **`sriqgA_consistent_iff`**, **`sriqgA_entails_iff`**: the source (ALCHI
  axioms, number restrictions of KM's four kinds over simple roles, role
  inclusions, chains, transitivity, class-name and role assertions) has the
  consistency and the subsumptions of `kmSG` with the facts.
* **`kmSG_neOnly`**: with at-least restrictions only, `kmSG` meets `NeOnly`
  (marker clauses are equality-free).
* **`km_atlS_abox_run_consistent`**, **`km_atlS_abox_run_entails`**: both
  are read off one run of the engine's ground context on
  `dropNe (kmSG …)` and the facts, under the hypotheses of
  `km_sriqg_enc_*` (marker families with `EncOK`/`EncAdm`, every clause
  `TrAdm`, mirrored RBox, inverse roles bridged) and `AtomicAB`.
  `AtLeastOnly` makes `CardSimpleG` automatic, so the counted roles need
  not be simple in the theorem (OWL 2 DL asks it anyway).
* Non-vacuity (`NVAtLeastSRI`): the SRIQ probe `t1` (`A ⊑ ∃t.∃t.C`,
  `Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`, KM's automaton and `__trans__`
  families) with `D ⊑ ≥ 2 s.C` and the ABox `t(a,b)`, `t(b,c)`, `C(c)`,
  `A(a)`: `nv_atlS_hyps` (the clause list has an inequation clause, meets
  `NeOnly`, every hypothesis holds), `nv_atlS_entails` (the run reports
  `A ⊑ D`, which needs the transitivity), `nv_atlS_consistent`.

**Router** (`CBAlg/ComposedXS.lean`, `NVComposedXS.lean`). `routeXS`
sends every source that `ComposedI`'s router sends to the ground run and
that has at-least restrictions only, a non-empty RBox, class assertions of
class names, no Self, nominals, negative or identity assertions (`AtlSOK`)
to the new route (`.atlS`), and every other source where `ComposedXN`
sends it. **`km_composedXS_entails`**, **`km_composedXS_consistent`**: one
statement for all routes, with the new route's hypotheses `AtlSHyp`.
Non-vacuity: `nv_routeXS` (the instance above is routed to `.atlS`),
`nv_atlSHyp` (every hypothesis holds for any interning and strict ground
order). Instantiating the run theorem through the router's `TuneS` made the
kernel run out of memory (22 GB cap), so the reported answer on this
instance is witnessed by `nv_atlS_entails` for a fixed interning instead.

**Engine.** No change: `ineqdrop` already applies, the marker clauses have no
equation. **Probes** (`tools/cb_differential/s36_probes/c1`–`c8`:
transitivity and chains with `≥ n` on a simple sub-role, inverse counted
roles, role assertions into the chain, two levels of `≥ 2`; log
`$HOME/tmp/cb-algorithm/s36/probes2.log`, `probes1.log`): default,
`nominals` and `ht_full` agree with HermiT on all eight, and the pass
applies on `nominals` on all eight. (A first version of five probes put
`≥ n` on the transitive role itself; HermiT and KM both refuse that input
as outside OWL 2 DL, `probes1_ill.log`.)

**Not covered.** Class assertions of complex concepts with the RBox (the
theorem takes `AtomicAB`, as `GroundSRI` does; `AtLeastGround` takes
complex ones without RBox), Self, nominals, identity assertions.

### 4.54 DL8 for KM's definer shapes; a wrong answer of the previous check (`engine/src/ineqdrop.rs`; `CBAlg/NomShrink.lean`, `NVNomShrink.lean`)

Added 2026-11-29 (thirty-sixth session). Work item 2 of the list of section
6, item 34 (widen `inert_dl8` to KM's definer shapes, with proof).

**Counterexample to 273d63b5.** The DL8 check of section 4.52 skipped every
ground fact `→ M(a)` when it looked for head occurrences of a nominal name,
whatever `M` and `a` were. KM writes the class assertion `{o}(a)` as the
fact `→ __nom__o(a)`, so DL8 was left out although it forces `a = o`. Probe
`s36_probes/p1` (`{o}(a)`, `r(o,b)`, `∃r.⊤ ⊑ D`, `¬D(a)`, `A ⊑ ≥ 2 s.B`,
`A(a)`) is inconsistent; the binary of 273d63b5 answered **consistent** on
the default and the `nominals` routes, silently (the binary before it
declined and answered right). Fixed by the new check.

**The shapes.** With `∃r.{o} ⊑ C` (hasValue on the left) KM writes the
definer `Q` both ways: `Q(x) → r(x, f(x))`, `Q(x) → N(f(x))`,
`N(y) ∧ r(x,y) → Q(x)`; with `C ⊓ {o} ⊑ …` the conjunction definer
`Q(x) → N(x)`, `C(x) ∧ N(x) → Q(x)`. Both put `N` in a head although the
nominal is negative, so the old check declined (`s35_probes/n2`, `n4`).

**Lean** (`NomShrink`, over KM's clauses with equality `OClauseE` and
ground facts, any types).

* Shrink data: `pin : Con → Option Ind` (the nominal names and the
  conjunction definers of a nominal), `exd : Con → Option (Rol × Ind)` (the
  existential definers, `Q ↦ (r, o)`), `skf : F → Option Con` (their
  Skolem functions). `SafeC`: no Skolem term of a definer in a body or an
  equation, and every head atom is (a) plain (no shrunk name, no such
  Skolem term), (b) a pinned name at `x` under a body atom pinned to the
  same individual, (c) an existential definer at `x` under `N(y) ∧ r(x,y)`
  with `N` pinned to its individual, (d) `r(x, f(x))` or (e) `N(f(x))`
  (with the fact `N(o)`) of a definer under `Q(x)`. `SafeF`: no such
  Skolem term, and a shrunk name only in the fact `P(o)` of a pinned name
  at its own individual.
* `shI`: pinned names shrink to `{o}`, an existential definer to the
  elements with an `r`-edge to `o`, its Skolem function goes to `o` there.
  **`model_shI`**: every safe clause and fact stays true, and every pinned
  name lies inside its individual (DL8).
* **`consistentP_iff`**, **`entailsP_iff`**: with the DL8 semantics of the
  listed nominals (`Dl8OK`) the clauses and facts have the consistency and
  the subsumptions `B ⊑ C` with `B` not shrunk of the clauses without it.
* **`km_pin_run_consistent`**, **`km_pin_run_entails`**: with `NeOnly`
  these are read off one run of the engine's ground context on `dropNe`
  of the clauses (KM's clauses without DL8 and the inequation clauses).
* Non-vacuity (`NVNomShrink`): KM's clauses for `∃r.{o} ⊑ C`, `C ⊑ ⊥`,
  `r(a,o)`: `nv_safe` (every hypothesis), `nv_pin_bot` (the run's ground
  context holds the empty clause), `nv_old_fails` (`N` is in a head, so
  the old condition fails).

**Engine change** (`ineqdrop.rs` `inert_dl8`, now the Lean check): the shrink
data is read off KM's shapes (nominal names from DL8; `Q(x) → N(f(x))`
with `Q(x) → r(x, f(x))` for an existential definer; `Q(x) → N(x)` for a
conjunction definer; only KM definer names `Q_…`, which are reserved and
never published, so a published subsumption is always from a name that
is not shrunk), then every clause and ground clause is checked against
`SafeC`/`SafeF`. All or nothing: if one fails, no DL8 is left out and the
head equation blocks the pass. Unit test
`ineqdrop::tests::drops_only_skolem_inequations` (extended: the fact
`{o}(a)` blocks; KM's `∃r.{o}` and `C ⊓ {o}` definers pass; the same with a
user class or an unpinned head blocks).

**Probes** (log `$HOME/tmp/cb-algorithm/s36/probes3.log`, `probes4.log`;
routes default, `nominals`, `ht_full`): `s35_probes/n1`–`n5`, `s36_probes/p1`,
`p2` (`{o}(a)` with a direct consequence), `h1`–`h8` (hasValue on the left
with at-least restrictions, inverse roles, two nominals, a role
assertion into the nominal, hasValue on the right): every answer agrees
with HermiT except `p1` on `ht_full`, which refuses (exit 3). The pass now
applies on `n1`, `n2`, `n4`, `h1`–`h3`, `h5`, `h7`, `h8`, and declines on
`n3`, `n5` (complement definer `→ Q(x) ∨ N(x)` whose `Q` is read in another
body: growing `Q` would cascade, not admitted), `h4`, `h6` (hasValue on the
right, a positive nominal), `p1`, `p2`.
Over all 428 probe files, the `nominals` route gives byte-identical output
with the binaries of 273d63b5 and of this change except `p1` (the fix)
(`$HOME/tmp/cb-algorithm/s36/cmp.log`, `cmp2.log`); the pass applies on 26
files with the new binary against 20 with the old one: newly on `n2`, `n4`,
`h1`–`h3`, `h5`, `h7`, `h8`, no longer on `p1`, `p2` (both `{o}(a)`;
`applied.log`). Corpus: the 196 corpus ontologies of
`v150-corpus` (under 2 MB) that mention a nominal (`oneOf`, `hasValue`) and a
cardinality give byte-identical `classify` output with both binaries on the
default route (187 answer, 9 exit 2 on both; `corpus.log`).

**Not covered.** Complement definers of a nominal (`¬{o}` inside a
conjunction or a filler, `n3`, `n5`), inverse-role existential definers
written with `inn` atoms, and every positive nominal. The run is the Lean
model's ground saturation, as everywhere.

### 4.55 Complex class assertions with an RBox (`CBAlg/AtLeastSRIC.lean`, `NVAtLeastSRIC.lean`, `ComposedXSC.lean`, `NVComposedXSC.lean`)

Added 2026-11-30 (thirty-seventh session). Work item of section 6, item 35
("complex class assertions with an RBox").

`GroundSRI` and `AtLeastSRI` (sections 4.22, 4.53) took class assertions of
class names only (`AtomicAB`). KM writes an asserted complex concept `C(a)`
as the fact `qn (nnf C)(a)` and the definer clauses of `nnf C`
(`Front.defs`), as `FrontABox.trT`/`trA` do without an RBox; the facts
`GroundSRI.trAS` already have this form. The definer clauses now join the
base list of the marker encoding.

* `trGA`: `trG`'s clauses and the definers of the asserted concepts;
  `kmSGA`: the clauses `frB (trGA …) Mk` with the cardinality clauses.
  `trGA_atomic`, `kmSGA_atomic`: with class-name assertions `kmSGA = kmSG`,
  so `AtLeastSRI` is the special case; `aboxOK_of_atomic`.
* `src_of_kmGAC`, `kmGAC_of_src`: the two model directions with an RBox and
  an ABox of complex class assertions (`ABoxOK`). The RBox closure keeps
  every concept and adds role pairs only; the admissibility hypothesis
  (`AdmS`, via `TrAdm` on every clause of `trGA`) ranges over the asserted
  concepts' definers too, so an asserted `∀` over a non-simple role needs
  its marker family exactly as a TBox one does. The reduct reads the
  asserted concepts through `FrontABox.red_modelA`.
* **`sriqgAC_consistent_iff`**, **`sriqgAC_entails_iff`**.
* `kmSGA_neOnly`, `kmSGA_guarded`, `encOK_mono` (a family stays sound for a
  larger base list).
* **`km_atlSC_abox_run_consistent`**, **`km_atlSC_abox_run_entails`**: both
  read off one run of the engine's ground context on `dropNe (kmSGA …)` and
  the facts, under the hypotheses of `km_atlS_abox_run_*` with `ABoxOK` in
  place of `AtomicAB` and `TrAdm`/`EncOK` over `trGA`.
* Non-vacuity (`NVAtLeastSRIC`): the instance of section 4.53 (`Trans(t)`,
  `t ⊑ r`, `∃r.C ⊑ D`, `A ⊑ ∃t.∃t.C`, `D ⊑ ≥ 2 s.C`, KM's families) with the
  ABox `t(a, b)`, `(∃t.C)(b)`, `(¬D)(a)` (probe `s37_probes/k1`):
  `nv_not_atomic` (outside `AtomicAB`), `k_ab`, `k_trAdm`, `k_enc` (the
  hypotheses that change), `k_incons` (the source is inconsistent, through
  the transitivity of `t`), `nv_atlSC_bot` (the run's ground context holds
  the empty clause), `nv_atlSC_entails` (the subsumption theorem
  instantiates on the same instance).

**Router** (`CBAlg/ComposedXSC.lean`, `NVComposedXSC.lean`). `routeXSC`
sends every source that meets the conditions of `.atlS` except the
class-name one (`AtlSCOK`: at-least restrictions only, a non-empty RBox, no
Self, nominals, negative or identity assertions) and that `routeXS` does
not send to `.atlS`, when `ComposedI`'s router sends it to the ground run,
to the new route `.atlSC`, and every other source where `routeXS` sends it.
**`km_composedXSC_entails`**, **`km_composedXSC_consistent`**: one statement
for all routes, with the new route's hypotheses `AtlSCHyp`. Non-vacuity:
`nv_routeXSC` (the instance above goes to `.atlSC`; `nv_not_atlS`: not to
`.atlS`), `nv_atlSCHyp` (every hypothesis holds for any interning and strict
ground order). As in section 4.53 the run's verdict on the instance is
witnessed for a fixed interning (`nv_atlSC_bot`), not through the router's
tune.

**Engine.** No change. **Probes** (`tools/cb_differential/s37_probes/k1`–`k9`;
log `$HOME/tmp/cb-algorithm/s37/probes1.log`; binary `km-s36-new`; routes
default, `nominals`, `ht_full`): an asserted `∃t.C` read through
transitivity and a role inclusion, an asserted `∀t.¬C` over a transitive
role along a role-assertion chain, asserted chains `r∘s ⊑ u` with `∃` and
`∀`, a disjunction, an asserted `A ⊓ ∀t.E` with `A ⊑ ≥ 2 s.B`, an inverse
transitive `∃t⁻.C`, a nested `∃t.(B ⊓ ∃t.∃t.¬C)` with `B ⊑ ∀t.C`. Default and
`nominals` agree with HermiT on all nine (the inequation pass applies on
`k6`, `k8`).

**Finding (not on the CB route): a silent wrong answer of `ht_full`.** On
`k2` the route `ht_full` answers **consistent** (exit 0, `DROPPED 0`) for an
inconsistent input; HermiT, the default route and `nominals` answer
inconsistent. Smallest form (`s37_probes/k10`): `Trans(t)`, `t(a, b)`,
`t(b, c)`, `(¬C)(c)`, `(∀t.C)(a)`, nothing else. The binaries of the 28th,
33rd, 35th and 36th sessions all answer the same. Diagnosis so far: the
Konclude bridge defers ("nominal metadata is not covered by the native
source path"; with any further TBox axiom, e.g. `D ⊑ E`, it does not defer
and answers right), so the answer comes from the HT feature path that
follows the defer. Its input (`KM_DUMP_TIN`) has the `__forall__` marker
clauses removed by `cb_to_ht::convert` (transitivity is side data
`transitive: [t]`), and the asserted `∀t.C` is not carried along the two
role assertions. With one role assertion the answer is right. Running the
`tableau` worker by hand on the dumped input does not reproduce the
route's native-ABox set-up (it answers consistent even on inputs the route
gets right), so the exact place is not located. Not fixed here: the code is
the hypertableau and Konclude-bridge path (`orchestrate/race.rs`,
`cb_to_ht.rs`, `hypertableau.rs`), outside the CB model and worked on by the
`konclude-*` branches; the probe is the regression test for that fix.

**Not covered.** Class assertions with nominals, Self or identity
assertions together with the RBox, and complex assertions on the Self
route (`GroundSelfSRI` keeps `AtomicAB`).

### 4.56 H5, step 1: the ground context's candidate model with merging (`CBAlg/GroundEq.lean`, `NVGroundEq.lean`; addition to `EqPred.lean`; forty-fourth session: owner-major Skolem ids, `GroundEqNOwner.lean`; forty-fifth session: hypothesis clauses, `GroundEqNBody.lean`, `GroundEqForestN.lean`; forty-sixth session: `GroundEqModelN.lean`, `GroundEqRunN.lean`, `GroundEqRouteN.lean`, `GroundEqBody.lean`, the offer rule in `GroundEqRun.StepK`)

Added 2026-11-30 (thirty-seventh session, second part). First step of H5
proper (number restrictions with individuals: equality in the ground
context). Item 35 explains why no copy or shrink model suffices:
`A ⊑ ∃r.B`, `A ⊑ ≤ 1 r.B`, `A(a)`, `r(a, b)`, `B(b)` has models only with
`f(a) = b`.

**The representation.** Every atom of KM's ground context has at most one
position that Eq may rewrite next to a fixed individual: `B(t)`, `R(o, t)`,
`R(t, o)` (Eq never rewrites an individual inside a Skolem term,
docs/NOMINALS-CB.md section 2). So a ground clause with equality is a
clause of `EqPred` (section 4.10) over the terms `GT F Ind` with predicate
symbols `GP` (`c B`, `out R o`, `inn R o`); `encA` encodes a ground atom.

**`EqPred.pred_model_red`** (new, beside the unchanged `pred_model`): the
per-context model also names the reduced terms: a term that the normal-form
map moves is the larger side of a head equation of the clause set (new
invariant field `Inv.red`, carried through `step` from `EqFlat.step`'s
productive clause). The 123 modules that import `EqPred` were recompiled
against the change (log `$HOME/tmp/cb-algorithm/s37/rebuild1.log`).

**`GroundEq`.**

* **`ground_eq_model`**: a set of ground clauses with equality that is
  closed under KM's Eq and Factor modulo subsumption (`EqPred.Closed`),
  oriented, without predicate atoms in bodies (the ground context of a
  TBox without nominals derives none: its clauses come from Hyper over
  facts) and without the empty clause has a normal-form map `nf` and a
  valuation `J` that satisfy every clause, with a productive clause for
  every true atom over an irreducible term; if no head equation has an
  individual as its larger side, `nf` fixes every individual (no two
  individuals are merged).
* `gI`: the interpretation on the normal forms (`B` by `J`, `R` by either
  encoding, `f_k(o)` denotes `nf (f_k(o))`); **`evG_gI`** (every ground term
  denotes its normal form), **`holdsG_of_val`** (an encoded atom true in the
  candidate valuation is true in `gI`), `role_of_out`, `role_of_inn`,
  **`holdsG_c_iff`**, **`evG_eq_iff`** (exact for concept atoms and
  equations).
* Non-vacuity (`NVGroundEq`): the ground context of the example above after
  Hyper and Eq (`→ r(a, f(a))`, `→ B(f(a))`, `→ r(a, b)`, `→ B(b)`,
  `→ f(a) ≈ b`) with a concrete literal order (`gS_ord`) is closed
  (`gS_closed`), and **`nv_ground_merge`**: the model sends `f(a)` to `b`,
  fixes both individuals, and has `r(a, b)` and `B(b)`.

**Probes** (`s37_probes/e1`–`e3`, routes default and `nominals`, log
`$HOME/tmp/cb-algorithm/s37/probes_e.log`): an existential merged into an
asserted successor against a complement of its filler (`e1`), the same read
back through an inverse role (`e2`), a functional role whose existential's
successor is an asserted individual carrying `∀s.¬D` (`e3`). All agree with
HermiT; the inequation pass declines all three (head equation), as it must.

**Step 2 (Hyper at the individuals).** The model is now on the normal forms
(`NF nf`, the subtype of terms with `nf t = t`; `gind` the individuals).
`encS`: every encoding of a ground atom (two for a role atom between two
individuals). `hypRes`, `HypClosed`: Hyper with equality (head equations,
head inequations as body equations) at every individual, for every
encoding of every body instance. **`geq_hyper`**: under `HypClosed`, every
ontology clause with equality (`OClauseE`) whose body has no Skolem term
holds in `gI` at every individual element for every choice of neighbours.
`holdsO_iff_instG`, `body_enc` (a true body atom has a true encoding over a
normal form, hence a productive clause). Non-vacuity: `gS2_ord`,
`gS2_closed`, `gS2_hyp` (the ground clauses `→ t(a, o)` stored as
`inn t o (a)`, the form Eq gives after `f(o) ≈ a`, `→ C(o)`, `→ D(a)` are
closed under Eq and under Hyper with `∃t.C ⊑ D`), **`nv_geq_hyper`**:
`t(a, o)` holds in the model through the `inn` encoding and `geq_hyper`
gives `D(a)`.

**The step-2 obstacle is not an engine bug.** Probes
`s37_probes/x1`–`x6` (log `$HOME/tmp/cb-algorithm/s37/probes_x.log`) make
the Eq-produced role atom necessary for an answer: `A(o)`,
`A ⊑ ∃t⁻.B`, `t ⊑ r`, `A ⊑ ≤ 1 r⁻.B` (or `Functional(r⁻)`), `r(a, o)`,
`B(a)`, so `f(o) = a` and `t(a, o)` holds only through the merge; read by
`∃t.C ⊑ D` with `C(o)` and `¬D(a)` (`x1`), by an asserted `(∀t.E)(a)`
against `¬E(o)` (`x2`), by `∃t.⊤ ⊑ D` (`x3`), consistently (`x4`), through
`Functional(r⁻)` (`x5`), and two `t` steps on (`x6`). Default and
`nominals` agree with HermiT on all six, and without the at-most
restriction each of `x1`, `x2`, `x5`, `x6` is consistent (the merge is
needed). KM keeps one atom `t(a, o)`; the two encodings are an artefact of
the Lean representation, handled by `encS`.

**The link to KM's state, Eq part** (`CBAlg/GroundEqKM.lean`,
`NVGroundEqKM.lean`). KM's ground clauses are over `KA` (ground atoms and
equations, one atom `R(a, o)`); `KClosed`: KM's Eq into equations, into
inequations, Factor and Eq into an atom (`rwG`), modulo subsumption, for the
order read through the canonical encoding (`IsMaxK`); `KShape`: atoms of the
ground context, no ground atom in a body, oriented equations, no head
equation with an individual as larger side, no empty clause. `EncOf KS S`:
`S` is the set of all encodings of `KS` (each literal by any of its
encodings). **`encClosed`**: if `KS` is closed then `S` is closed under
`EqPred`'s rules (an `EqPred` maximum at a Skolem level is a KM maximum,
`isMaxK_of`, because the two encodings of an individual–individual atom lie
below every Skolem level, `lr_canon_le`; every atom of KM's conclusion has
an encoding in `EqPred`'s, so an encoding of KM's subsumer lies in `S`,
`sub_of_cover`; Eq into `R(f(o'), o)` with `f(o') ≈ a` lands in the `inn`
encoding of KM's `R(a, o)`, `enc_rw`). **`km_ground_eq_model`**: KM's
closed ground state of this shape has the merged model on its encodings.
Non-vacuity: KM's state for the example of step 1 with the single atom
`r(a, b)` (`kS_closed`, `kS_shape`, `kS_enc`), **`nv_km_merge`** (`f(a)` is
merged into `b`). Open for the Hyper part of the link: KM's Hyper premises
are maximal in KM's own order, and for an individual–individual atom used
as a body atom the two encodings sit at different individual levels, so a
strict maximum in `EqPred`'s order need not be one in KM's; the transfer
needs KM's order on such atoms (or Hyper closure for every encoding as an
engine-state condition, as `HypClosed` states it).

**KM's order on ground atoms, read from calc.rs (for the Hyper half of
the link).** `lteq`/`pred_lteq_base`: atoms over `y` at the bottom; two
concepts over the same term incomparable (unless `KM_SEQ_ORDER` or a
root-ordered mode); otherwise **term-major on the largest term**
(`Pred::max_term` = `max(s, t)` for a role atom, term ids `x, y <`
individuals `<` Skolem terms `f(x)` `<` composites `f(o)`); at equal largest
term a concept lies below a role atom, role atoms lexicographic on
`(s, t, iri)`; equations below predicate atoms whose largest term is at
least the equation's larger side; on the `nominals` route the context regime
(R2, `ground_interface_order`) additionally drops every comparison between
two ground atoms unless the individuals of the smaller are among those of
the larger (a partial order). So KM ranks `R(a, o)` at `max(a, o)`, one
level for the one atom.

**Why the Hyper half does not follow from `encClosed`'s argument.** Any
rank `lr` that extends KM's (partial) order makes a strict `lr`-maximum a
KM maximum, which is what Hyper's premises need. `EqPred` ranks a
predicate atom at the level of its rewritable term (`OrdOK.pp`), so of the
two encodings of `R(a, o)` only the one whose rewritable term is
`max(a, o)` sits at KM's level; the other sits lower. The encoded set must
contain the lower one (Eq into `R(f(o'), o)` with `f(o') ≈ a`, `a < o`,
produces `inn R o (a)`), and a productive clause can then hold literals
encoded below their KM level, so a strict `lr`-maximum need not be a KM
maximum (a literal `R(b, o₂)` encoded at `b` may be KM-above the
premise). Counter-instances were not built. Three ways on:
(A) re-canonicalise in `EqPred`: let Eq into a predicate atom map `p q s` to
a chosen `p q' t'` (here `inn R o (a)` to `out R a (o)` when `a < o`); the
step proof of `EqPred` copies the atoms over `s` from `nf s` with the same
symbol `q`, so this generalises `EqPred.step` (largest change, cleanest
result); (B) state Hyper closure for every encoding (`HypClosed`) as an
engine-state condition and check it on KM's final state at run time, as
`KM_CHECK_SUCC_COVER` does for covering clauses (section 4.8); (C) restrict
to inputs where no individual–individual role atom is a Hyper body premise
in the ground context (no ontology body reads a role atom between two
individuals: no `∃R.C ⊑ D`/`∀R.C` over roles of role assertions); weakest.

**Route A done (thirty-eighth session, 2026-11-30): one encoding per atom
(`CBAlg/EqPredC.lean`, `CBAlg/GroundEqC.lean`, `NVGroundEqC.lean`).** Route A
needed one change beyond re-encoding in Eq: with `EqPred`'s valuation
`J q (nf u)` the two encodings of `R(a, o)` are two independent atoms, so a
re-encoded Eq conclusion would not carry the value of the atom it rewrites.
`EqPredC` therefore reads every atom through a **canonical encoding**
`cn : P → Tm → P × Tm`: `valC (p q u) = J (cn q (nf u))`.

* `EqPredC`: `CnOK` (`cn` idempotent; replacing the term of a canonical atom
  by a smaller one does not lift the canonical term above the old one),
  `ClosedC` (Eq, Factor as before; Eq into `p q s` with `s ≈ t` gives
  `p (cn q t)`, `supRC`), `Can` (the clauses hold canonical atoms only) and
  one side condition: `cn q v = (q, v)`, or both `v` and the canonical term
  are larger sides of no head equation (`NoRed`; in the ground context both
  are individuals). **`stepC`**, **`pred_modelC`**: the statement of
  `EqPred.pred_model_red` for `valC`. The proof is `EqPred.step` with three
  changes: `LowC` includes canonicity, the re-encoded atom lies strictly
  below `s` (else `s` would be `NoRed` although it is the larger side of
  the productive equation), and the re-encoded atom has the value of the
  rewritten one (`cn` idempotent, its terms fixed by `NoRed`). `EqPred` is
  unchanged, so no module had to be recompiled.
* `GroundEqC`: `cnG` (a role atom between two individuals is stored with the
  larger individual rewritable, `out R o (o)` for a loop; KM's rank
  `max(a, o)`), **`cnG_ok`** (needs individuals below Skolem terms,
  `IndLow`), `cnG_swap` (`R(a, o)` read from either side has one canonical
  form), **`ground_eq_modelC`**, `gIC`, **`holdsG_iffC`** (the
  interpretation reads every ground-context atom, role atoms between two
  individuals included, exactly as the valuation does: no longer a one-way
  `holdsG_of_val`), `HypClosedC`, **`geq_hyperC`** (Hyper with the
  canonical encoding of each body instance, no `encS`).
* The link to KM's state: `canonC`, `encCl` (each KM clause has exactly one
  encoding, `KS.image encCl`), `IsMaxKC` and `KClosedC` (KM's Eq rules, the
  order read through `canonC`), `KHypClosed` (KM's Hyper at every
  individual, premises strictly maximal in that order, the resolvent
  `hypResK` on KM atoms). **`encClosedC`** (KM closed ⇒ the encoding is
  `ClosedC`; `canonC_inj`, `encC_rw`: Eq into the canonical encoding of an
  atom over `f(o')` lands in the canonical encoding of KM's rewritten
  atom), **`km_hypClosed`** (KM's Hyper closure ⇒ `HypClosedC`: a strict
  maximum of the encoding is a strict maximum of KM's clause because the
  encoding is injective), **`km_ground_eq_modelC`**, **`km_geq_hyper`**: a
  KM ground state closed under Eq, Factor and Hyper at the individuals, of
  shape `KShape`, has the merged model in which every KM clause holds and
  every ontology clause whose body has no Skolem term holds at every
  individual. This closes the Hyper half of the step-2 link that was open.
* Non-vacuity (`NVGroundEqC`): KM's state `t(f(o), o)`, `t(a, o)`, `C(o)`,
  `D(a)`, `f(o) ≈ a` (`a = 0 < o = 1`) with `t(x, z) ∧ C(z) → D(x)`:
  `kS_closedC`, `kS_hyp`, `kS_shapeC`; **`nv_reencode`** (Eq of
  `f(o) ≈ a` into `inn t o (f(o))` gives `out t a (o)`, KM's level `o`,
  not `inn t o (a)` at level `a`); **`nv_km_geq_hyper`** (the model merges
  `f(o)` into `a`, has `t(a, o)`, `C(o)`, and `D(a)` from `km_geq_hyper`).

What the modelling assumes, as before: KM's order is read as a rank `lr`
on encoded literals that satisfies `OrdOK` (term-major on the rewritable
term, which for canonical atoms is KM's `max_term`); KM's Hyper fires on
literals maximal in its own (partial) order, and every strict `lr`-maximum
is one when `lr` extends that order. `GroundEq` and `GroundEqKM` (the
two-encoding route) stay as they were; the forest steps below should build
on `GroundEqC`.

**Step 3, first part: the trees from a start node (`CBAlg/EqForest.lean`,
`NVEqForest.lean`, thirty-eighth session).** `EqGlobal`'s node construction
and its facts, generic in the start node: `nodeFrom s0` (`nodeOf` with `s0`
at the empty path), `ShapeF` (`ShapeE` without a root context), `FactsF`
(`Facts` without the root fields), **`start_facts`** (the start node
`(v, localM v 2 J₀)` has the facts when `J₀` satisfies the interface clauses
of `v`, `hint`, and every true interface atom is a hypothesis clause of `v`,
`hhyp`), **`facts_childF`** (`facts_child` for `nodeFrom`, the proof
copied), **`node_factsF`**, **`tree_facts`**. Non-vacuity on `est` of
`NonVacuity` (`⊤ ⊑ ∃r` twice, successors equal): its context `true` started
with `r(y, x)`, `A(y)` (`est_shapeF`, `j0_int`, `j0_hyp`,
**`nv_tree_facts`**, **`nv_start_iface`**). What is left of step 3: `hint`
and `hhyp` at `v = ` KM's successor of an irreducible `f_k(o)` with `J₀` read
from `gIC` (from KM's ground Succ, offer of `B(o)`, Pred and core facts,
stated on `KA` like `KHypClosed`), then the interpretation (normal forms of
the ground context plus the alive paths below each such `f_k(o)`, a
reducible `f_i(x)` below denoting its node's normal form, `y` at a first-level
node denoting `o`) and its `ModelE` proof (`EqGlobal.modelE_sat` at tree
nodes, `km_geq_hyper` at individuals, guardedness for mixed neighbours).

**Step 3, second part: the start nodes from KM's ground state
(`CBAlg/GroundEqForest.lean`, `NVGroundEqForest.lean`, thirty-eighth
session).** `upE o k` (Pred substitution `x ↦ f_k(o)`, `y ↦ o` on interface
atoms), `downE` (Succ substitution), `gJ0 tr nf J o k` (the start interface
read off the ground valuation through `canonC`), `KForestClosed` (KM's rules
between the ground context and its successors on `KA`: Succ of a maximal
atom over `f_k(o)` gives its hypothesis clause in `gsucc o k`, the offer of
a maximal `B(o)` to every successor of `o`, Pred from `gsucc o k` with
premises strictly maximal in KM's order and injective, core facts).
**`prodK`** (a true KM atom whose canonical encoding lies over a normal form
has a productive KM clause), **`isMaxKC_of`**, **`ground_start`** (at an
irreducible `f_k(o)` with `gsucc o k = some v`, `gJ0` satisfies every
interface clause of `v` and each true interface atom is a hypothesis clause
of `v`: `start_facts`' hypotheses), **`ground_tree_facts`** (every node of
the tree below `f_k(o)` has the facts). `ground_eq_modelC` and
`km_ground_eq_modelC` now also export that a moved term is the larger side
of a head equation. Non-vacuity: `eO` (`⊤ ⊑ ∃r` twice, successors equal),
one individual with `A(o)`; KM's state `r(o, f₀(o))`, `r(o, f₁(o))`,
`f₁(o) ≈ f₀(o)`, `A(o)` with `est`'s context `true` as successor
(`kS3_closed`, `kS3_shape`, `kS3_forest`); **`nv_ground_tree`**: `f₁(o)`
merged into `f₀(o)`, `f₀(o)` irreducible, its start interface has `r(y, x)`
and `A(y)`, the facts hold at every node below it.

**Step 3, third part: the joined model (`CBAlg/EqLocalSat.lean`,
`CBAlg/GroundEqModel.lean`, `NVGroundEqModel.lean`, thirty-eighth session).
Step 3 is done.**

* `EqGlobal.local_sat`: `modelE_sat`'s argument for a single element of
  *any* interpretation: given a node's facts (`sat`, `AllSupp`, normal-form
  facts), Hyper closure of its context, a map `δ` from its local normal
  forms to elements (`x` the element, `y` its predecessor, `f_i(x)` its
  successors; `none` for a term without a true atom), agreement of the
  local model with the interpretation on atoms between the element and
  those values, aliveness of terms with a true atom, every neighbour named
  by a normal form, and `δ` injective, every guarded ontology clause with
  `IneqOK` holds there.
* `GroundEqModel`: addresses `(o, none)` (individual) and `(o, some (k, w))`
  (path `w` of the tree below `f_k(o)`, `[]` is `f_k(o)`), alive when
  `f_k(o)` is irreducible with a true atom (`SkAlive`) and the path is a
  node; `jI` (concepts of individuals and roles between individuals from the
  ground valuation, everything at or below `f_k(o)` from the trees' local
  models, `y` at `f_k(o)` denotes `o`, `f_i` of an individual its normal
  form). **`tree_agree`**, **`tree_sat`** (every ontology clause at every
  tree node, by `local_sat`), **`ind_sat`** (at every individual, by
  `geq_hyperC` on the ground model read through the ground elements:
  `conc_gelt`, `role_gelt`, `adj_ground`, `galive`, `gsucc_of`),
  **`jI_model`** (`ModelE (jI g) O`), **`jI_fact`** (a unit fact of KM's
  state between individuals holds), **`km_eq_model`**: a KM ground state
  closed under Eq, Factor (`KClosedC`) and Hyper at the individuals
  (`KHypClosed`), of shape `KShape` (no empty clause) and `KLocal`, with
  successor contexts closed under `EqGlobal.ClosedE` and KM's rules between
  the ground context and its successors (`KForestClosed`), of shape
  `ShapeF`, for guarded clauses with `IneqOK`, has a model of the ontology in
  which every fact of the state between individuals holds.
* New hypothesis `KLocal`: every role atom of KM's ground state with a
  Skolem term `f_k(o)` has `o` as its individual end. Argument for KM's
  states (not machine-checked): `f_k(o)` is created by Hyper at `o` next to
  `o`; Eq never rewrites an individual and rewrites `f_k(o)` only inside
  atoms that already have the end `o`; guarded Hyper at `o'` adds role atoms
  only towards neighbours `o'` already has; Pred from the successor of
  `(o, k)` only brings atoms over `f_k(o)` and `o`. No TBox nominals, so
  nothing else enters the ground context. **Checked on engine runs**
  (thirty-eighth session, later part): `KM_DUMP_WO` now prints ground terms
  decoded (`oK` for an individual, `fI(oK)` for a composite Skolem term,
  engine.rs, debug output only); `tools/cb_differential/klocal/check.py`
  checks every dumped role atom between a composite `fI(oK)` and an
  individual `oM` for `M = K`. Run on the `nominals` route over all 447
  `*_probes` files and the nominal corpus files (`results/benchmarks/
  2026-08-25-nominal-tbox-projection`, `docs/errata/1.6.5`,
  `lean/testdata/sroiq`, `lean/testdata/shoiq-c2a`, engine fixtures
  `*nominal*`), log `tools/cb_differential/klocal/run-2026-11-30.log`:
  498 inputs, 443 reached the CB engine, 1834 such atoms checked.
  **Violations in 15 inputs, none inside the fragment of `km_eq_model`:**
  11 have TBox nominals (`ObjectOneOf`/`ObjectHasValue`, e.g.
  `s27_probes/h2`: `A(o3) → r(o1, f1(o3))`), 4 have transitive roles or
  role chains (`abox_probes/s3`, `s36_probes/c5`, `c6`, `s37_probes/k8`;
  `k8`: `t(a, b)` with transitive `t` and `t(b, f₂(b))` give the correct
  `t(a, f₂(b))`). These atoms are correct consequences, not engine bugs;
  they show that the joined model must allow edges from other individuals
  to a Skolem term once role chains (or TBox nominals) are combined with
  H5, where the clauses are not `GuardedE` anyway. 94 inputs with
  transitivity or chains had no violation; no nominal-free, chain-free
  input violated `KLocal`.
* Non-vacuity: **`nv_km_eq_model`** on the state of `NVGroundEqForest` (with
  `kS3_hyp`, `kS3_local`): a model of `⊤ ⊑ ∃r` twice with the successors
  equal, in which `A(o)` holds.

**Step 4 (`y ≈ o`) needs no separate construction here.** A tree node's
`f_i(x)` merged into `y` is the case `nf (f_i) = y`, which `FactsF` allows
at every node (`EqGlobal.Facts.root` excluded it only at the single root of
`EqGlobal`); `tden` sends `y` at `f_k(o)` to `o`, and `local_sat`'s
neighbour and injectivity conditions hold for it (`tree_sat`). That the
merged atoms agree with the ground model is the `jint` part of
`root_jint`: the start node's interface values are the ground values, and
`ground_start` proves every interface clause of the successor context true
under them from KM's Pred closure.

**Step-4 non-vacuity: a successor merged into its predecessor individual
(`NVGroundEqY.lean`, thirty-ninth session).** The ontology `yO`:
`A ⊑ ∃r.B` (`A(x) → r(x, f₀(x))`, `A(x) → B(f₀(x))`), `B ⊑ ∃r⁻.⊤`
(`B(x) → r(f₁(x), x)`), `Functional(r⁻)` (`r(z₀, x) ∧ r(z₁, x) → z₀ ≈ z₁`);
one individual `o` with `A(o)`. KM's ground units `A(o)`, `r(o, f₀(o))`,
`B(f₀(o))` (`KSY`); the successor `v` of `(o, 0)` holds the hypotheses
`r(y, x)`, `B(x)`, `A(y)` (offer), `B(x) → r(f₁(x), x)` and
`r(y, x) ∧ B(x) → f₁(x) ≈ y` (Hyper with the functional clause for both
orders of the two neighbours); Eq of that equation into `r(f₁(x), x)` gives
`r(y, x) ∧ B(x) → r(y, x)`, subsumed by the hypothesis. The successor `v'`
of `v` along `f₁` holds `r(x, y)`, `B(y)` and is never reached in the model.
Proved: `yS_closed` (`ClosedE`, Hyper over every `σ` of the functional
clause), `yS_shapeF`, `ylr_ord`, `kY_closed`, `kY_shape`, `kY_hyp`,
`kY_local`, `kY_forest` (Succ of `r(o, f₀(o))` and `B(f₀(o))`, the offer of
`A(o)`, Pred of the three hypotheses), `gY_ord`, and **`nv_y_merge`**: the
hypotheses `JOK` of the joined model hold, `jI` is a model of `yO` with
`A(o)`, `f₀(o)` is an element, and `f₁` at `f₀(o)` denotes the individual `o`
(`(jI g).fn 1 d = o` for `d = f₀(o)`; the start node's local model sends
`f₁` to `y`, forced by the equation clause and the interface values
`r(y, x)`, `B(x)` read off the ground model through `root_jint`).
Axioms `[propext, Classical.choice, Quot.sound]`.

**Probes for the `y`-merge (`tools/cb_differential/s39_probes/y1`–`y4`,
log `probes_y.log` there, binary `km-s35-new`).** `A(o)`, `A ⊑ ∃r.B`,
`B ⊑ ∃r⁻.C`, `A ⊓ C ⊑ ⊥`: with `InverseFunctional(r)` (`y1`) or
`B ⊑ ≤ 1 r⁻.⊤` (`y3`) the predecessor `C` is merged into `o`, inconsistent;
without (`y2`) consistent; `y4` (no disjointness) consistent. Default and
`nominals` routes agree with HermiT on all four (`nominals` declines `y2`
as unsupported, exit 3). No engine bug.

**Step 5, first part: rule soundness and the readout on states
(`CBAlg/GroundEqSound.lean`, `NVGroundEqSound.lean`, thirty-ninth
session).** `holdsK` reads a KM atom in a model (a ground atom by
`Ground.holdsG`, an equation by identity), `ModelK` is a model of the
ontology with equality and of the ABox, `ValidK O A c`: `c` holds in every
such model. Proved sound: Eq into an equation (`supPK_valid`), into an
inequation (`supNK_valid`), Factor (`factK_valid`), Eq into an atom
(`supRK_valid`, via `holdsG_rwG`), Hyper with equality at an individual
(`hypResK_valid`), Pred from a successor of `(o, k)` whose clause is valid
for its core in `EqGlobal.ValidG`'s sense (`predK_valid`, via
`holdsK_upE`: an interface atom at `f_k(o)` with predecessor `o` holds iff
its `upE` substitution does), the ABox units (`aboxK_valid`), and
subsumption (`validK_of_sub`). **`km_eq_consistent_iff`**: a sound KM
ground state that holds the ABox (facts between individuals) as units and,
when it has no empty clause, meets `km_eq_model`'s hypotheses decides
consistency: `ConsistentK O A ↔ ⊥ ∉ KS`. Non-vacuity: the state of
`NVGroundEqY` with ABox `A(o)` is sound (`kY_valid`: `aboxK_valid` and
`hypResK_valid` at `o`), and **`nv_km_eq_consistent`** reads its
consistency. Axioms `[propext, Classical.choice, Quot.sound]`.

**Hyper closure without trivial equations (thirty-ninth session).** A run
cannot add `hypResK` for a `σ` that makes a head equation `t ≈ t` (the
clause would carry the unoriented `t ≈ t`, against `KShape.orient`), and a
trivial head inequation `t ≉ t` enters the body as a true literal. KM drops
both (engine.rs `filter_head`: a valid equation makes the clause a
tautology, `t != t` is removed by Ineq). `hypResK` and `hypResC` now keep
only the non-trivial head inequations, and `KHypClosed`/`HypClosedC`
require the resolvent only when no head equation is trivial under `σ`.
`geq_hyperC` covers the excluded `σ` directly (a trivial head equation
holds); `km_hypClosed`, `hypResK_valid` and the non-vacuity proofs were
adapted, and the modules from `GroundEqC` on were recompiled.

**Step 5, second part: KM's run with equality and the end-to-end readout
(`CBAlg/GroundEqRun.lean`, `NVGroundEqRun.lean`, thirty-ninth session).**
`KSetup`: the successor contexts are run by an `EqProc.SetupE` (`P`), plus
the ABox `A`, KM's ground ranks `tr`, `lr` (the order read through
`canonC`), and `gstrat` (the successor context of `(o, k)` from the facts
and triggers over `f_k(o)`, `gfactsK`, `gtrigK`, `gsuccK`). `KSetup.WF`:
`P.WF`, `gstrat` contexts are not roots and their cores are among the facts,
`tr` injective with individuals below Skolem terms, ABox facts between
individuals. `StepK` (ground context): ABox units, Eq into equations,
inequations and atoms and Factor with `IsMaxKC` premises, Hyper at every
individual with strictly maximal premises and no trivial head equation,
Pred from the successor of `(o, k)`, its core facts. `StepL`: Succ of a
maximal atom over `f_k(o)` and the offer of a maximal `B(o)` into
`gsuccK`'s context; the successor contexts also run `EqProc.roundE`.
`roundK`, `runK`, `ksat`.

* **`ksat_fixed`** (termination, `iterate_fixed2`: a growing pair of a set
  and a family of sets is fixed after `card KC + card Ctx × card GC`
  rounds); `stepK_mem`, `stepL_mem`, `roundE_fix`.
* Closure of a fixed point: **`kclosed_of_fixed`** (`KClosedC`),
  **`khyp_of_fixed`** (`KHypClosed`), **`kforest_of_fixed`**
  (`KForestClosed` with `gsuccK`), and `EqProc.closedE_of_fixed` for the
  successor contexts. The order condition is met by construction: the run's
  side conditions are the closure's (`IsMaxKC`, `StrictMaxR` through
  `canonC`).
* Invariants: `shInv_runK` (`EqProc.ShInv` of the successor contexts,
  pushed hypotheses included), **`kinv_runK`** (every ground literal is an
  oriented equation or, in a head, an atom with an individual end; no atom
  in a body; Eq into an atom keeps an individual end because the rewritten
  term lies above its replacement, `gaok_rwG`), **`vinv_runK`** (every
  ground clause valid for the ontology and the ABox, every successor clause
  valid for its core: the rule-soundness lemmas above, `EqProc.valid_step`,
  core facts through `gstratCore` and `upE_downE_over`), `shapeF_of`,
  `kshape_of`.
* **`km_eq_run_consistent_iff`**: for `K.WF`, `OrdOK` ranks (ground and
  successor, the latter `Compat` with `P`'s maximality) and `IneqOK`: if the
  saturated ground state is `KLocal` and has no head equation with an
  individual as larger side, `ConsistentK O A ↔ ⊥ ∉ (ksat K).1`.
* **`km_eq_run_conc_consistent_iff`**: the same without hypotheses on the
  run when the ABox has only concept assertions: `linv_runK` (every ground
  atom is a concept atom or a role atom between `o` and some `f_k(o)`, every
  equation is between two Skolem terms of one individual: guarded neighbour
  variables at `o` denote some `f_k(o)`, `guard_loc`), so the state is local
  (`klocal_of_linv`) and merges no individual (`noind_of_linv`). Successor
  terms merged into their predecessor individual (`y ≈ o`, step 4) and
  Skolem terms merged with each other in the ground context are covered.
* Non-vacuity (`NVGroundEqRun`): `kE` runs `eO` (`⊤ ⊑ ∃r` twice, the
  successors equal; the ground Hyper fires `f₁(o) ≈ f₀(o)`) with ABox `A(o)`
  through `eP`; `kE_wf`; **`nv_km_eq_run`**: the readout applies and, with
  the model of `nv_km_eq_model`, the saturated ground state has no empty
  clause.

Axioms of all of these `[propext, Classical.choice, Quot.sound]`.

**Class-assertion entailment (`CBAlg/GroundEqEntail.lean`,
`NVGroundEqEntail.lean`, thirty-ninth session, later part).**
**`entailsK_iff`**: `O, A ⊨ B(a)` iff `O` with `qCl B N` (`B(x) ∧ N(x) → ⊥`)
and `A` with `N(a)` is inconsistent, for `N` fresh in `O` and `A` (`conOf`)
and `N ≠ B` (the countermodel reinterprets `N` as `{a}`, `updC`,
`holdsO_upd`). **`km_eq_run_entails_iff`**: for a run on the extended input
(concept assertions only), `O, A ⊨ B(a)` iff KM's saturated ground state has
the empty clause. Non-vacuity: `qK` (the two-successor ontology over two
concepts, `A(o)`, query `A(o)`, `N = 1`), `qK_wf`,
**`nv_km_eq_run_entails`** (the saturated state has the empty clause).
Axioms `[propext, Classical.choice, Quot.sound]`.

**Router witnesses (`CBAlg/GroundEqRoute.lean`, `NVGroundEqRoute.lean`,
fortieth session).** Handover item (1) done.

* Clause level: `sumI_modelE` (the disjoint union of two models of guarded
  clauses with equality is a model), `entailsAE_sep` (with facts, `B ⊑ C`
  iff the clauses and facts are inconsistent or the clauses alone entail
  it), `consistentAE_map` (interning symbols of clauses with equality and of
  facts), **`entailsE_of_fixed`**, `unsatE_of_fixed` (`kmE_entails_iff`,
  `kmE_unsat_iff` on any fixed point of `EqProc.roundE` with sound clauses:
  in KM's run with an ABox the successor contexts also receive hypotheses
  from the ground context, so their saturation is such a fixed point, not
  `saturateE`).
* KM's ground order is realisable: `gtrN` (individuals, then the Skolem
  terms level by level), `glrN` (term-major on the rewritable term,
  equations below predicate atoms over the same term, positive below
  negative), **`glrN_ord`** (`OrdOK`), `gtrN_inj`, `gtrN_low` (`IndLow`), for
  every finite signature.
* `kmK O A t`: KM's run on interned clauses and facts, the successor
  contexts run by `rustSetupE` (the engine's order and central strategy),
  the successor of `(o, k)` chosen by the same strategy (`eStrat`) from the
  facts and triggers over `f_k(o)`; `TuneE` (term ids, iri ids, ground
  ranks), `TuneOK`; `kmK_wf`, **`kmK_consistent_iff`**,
  **`kmK_entails_iff`** (subsumption from the query context of `B` in the
  same saturation as the ground context).
* From the source: `eO`, `eA` (the clauses `trQA` and facts `trAQ` of
  `AtLeastGround` with their symbols interned; the concept symbols include
  every class name), `trQA_ineq`, **`eq_route_consistent_iff`**,
  **`eq_route_entails_iff`**: an ALCHI ontology with number restrictions of
  every kind (at-least, at-most, at-least on the left, functionality;
  complex fillers, inverse roles) and an ABox of class and role assertions,
  without RBox, has the consistency and every subsumption `A ⊑ B` read off
  one saturation of KM's run (`⊥` in the ground context; or `⊥` or `→ B(x)`
  in the query context of `A`). No hypothesis on the run without role
  assertions; with them `KLocal` and no merge of two individuals.
* Router: `EqOK` (number restrictions not all at-least, no RBox, no Self,
  nominals, negative or identity assertions), `routeXE` (the new route
  `.eq` first, then `routeXSC`), **`km_composedXE_entails`**,
  **`km_composedXE_consistent`**. The other routes' hypotheses are asked for
  only off the new route (`¬ EqRoute s`). **Finding, fixed:** the composed
  theorems of `ComposedXN`, `ComposedXS`, `ComposedXSC` asked for `hG`
  (`GroundHyp`, whose field `noX : X = []`) whenever
  `routeP s.src = .ground`, also for the sources their own new routes take
  (which have `X ≠ []`), so they said nothing about those sources (the
  route-level theorems `km_atl_abox_run_*` etc. were fine). Every inherited
  hypothesis is now guarded by "not the layer's new route" (`¬ AtlRoute s`,
  `¬ AtlSRoute s`, `¬ AtlSCRoute s`, `¬ EqRoute s`, nested from the top
  layer down); new non-vacuity theorems **`nv_composedXN`** (applies to its
  instance with only `AtlHyp` and publishes "inconsistent"),
  **`nv_composedXS`**, **`nv_composedXSC`**, `nv_composedXE`.
* Non-vacuity (`NVGroundEqRoute`): `xe` = `A ⊑ ∃r.B`, `A ⊑ ∃r.C`,
  `A ⊑ ≤ 1 r.⊤`, `A(a)` (KM must merge the two successors of `a`);
  **`nv_routeXE`** (sent to `.eq`), `tE`, **`nv_tuneOK`**, **`nv_eqHyp`**
  (every hypothesis of the route), `nv_consistent` (a two-element model),
  **`nv_eq_run`** (KM's saturated ground state has no empty clause),
  **`nv_composedXE`** (the composed theorem applies to `xe` with only the
  new route's hypotheses, for any tunes of the other routes, and publishes
  "consistent").
* Modelling assumptions, as before: KM's ground order is a term-major rank
  (`OrdOK`) read through `canonC`; the router is the Lean router, extended
  by one test; the engine's ground-context run is `ksat`.
* Probes `tools/cb_differential/s40_probes/q1`–`q5` (log
  `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s40/probes_q.log`,
  binary `km-s36-new`, routes default and `nominals`): `xe` itself, with
  `B ⊓ C ⊑ ⊥` (inconsistent), with `B ⊓ C ⊑ D`, `∃r.D ⊑ D`, an existential
  merged into an asserted successor carrying `¬C` (inconsistent), and two
  individuals with a qualified at-most restriction. All agree with HermiT
  (the inequation pass declines all: head equation). No engine bug.

**Role assertions without `KLocal` (`CBAlg/GroundEqRole.lean`,
`NVGroundEqRole.lean`, fortieth session).** Handover item (2) done.
`LInv2` widens `LInv`: role atoms between two individuals are allowed, and
every equation except one between Skolem terms of two different
individuals. A guarded neighbour of `o` is some `f_k(o)` or an individual
(`guard_nbr`, `Nbr`); while no positive equation has an individual as
larger side (`NoIndK`), every Eq premise rewrites a Skolem term `f_k(o)` into
a neighbour of `o` (`skolem_of_noind`, `locA2_rwG`). **`linv2_runK`**: every
state of the run that merges no two individuals meets `LInv2` (runs only
grow, so `NoIndK` of the saturated state gives it for every earlier state);
`klocal_of_linv2`. **`km_eq_run_noind_consistent_iff`**: for any ABox of
facts between individuals (concept and role assertions), if KM's saturated
ground state merges no two individuals, consistency is read off it; `KLocal`
is no longer a hypothesis. **`km_eq_run_noind_entails_iff`**: the same for
class-assertion entailment. `HeqSk` (every head equation of the ontology
between two Skolem terms), `skEq_runK`, **`km_eq_run_skeq_consistent_iff`**:
then no hypothesis on the run at all. `GroundEqRoute`'s route now needs only
`NoIndK` with role assertions (`EqHyp.run`). Non-vacuity: `kR` (`eO` with
`A(o)`, `r(o, o)`), `kR_wf`, `nv_not_conc` (outside the concept-assertion
theorem), **`nv_noind`** (the hypothesis holds on KM's saturated state, by
`skEq_runK`), **`nv_km_eq_run_role`** (the readout applies; a one-point model
shows the state has no empty clause).

**Individual merges: probes and handover (fortieth session).** Probes
`tools/cb_differential/s40_probes/m1`–`m7` (log
`/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s40/probes_m.log`,
binary `km-s36-new`, routes default and `nominals`) make two individuals
merge: two asserted `r`-successors under `≤ 1 r.⊤` with conflicting classes
(`m1`) or with a consequence read through the merged individual (`m2`), a
functional role (`m3`), an inverse-functional role merging two
predecessors (`m4`), a merge through a Skolem successor (`m5`, `≤ 1 r.B`), a
chain of two merges (`m6`), and a consistent merge (`m7`). All agree with
HermiT. No engine bug.

**Scan of the other router layers for the same pattern (fortieth
session).** `Composed`, `ComposedI`, `ComposedP`, `ComposedX`, `ComposedXL`,
`ComposedXQ`, `ComposedXA`, `ComposedXR`: no other layer asks its new
route's sources for a hypothesis they cannot meet. The inherited `hS`, `hT`,
`hG`, `hP`, `hPQ` carry the premise `s.selfs = []`, false on the Self routes
(`.self`, `.selfA`, `.selfR`); `hX` needs `routeX s = .self`, which a
Self source with an ABox never has (`routeX` gives `.decline` there); `hXA`
needs `SelfARoute`, which the router checks before `SelfRRoute`; `.pos` and
`.skip` sources never meet `hG`'s `routeP s.src = .ground`. **Related gap
(fixed in the forty-first session, section 4.57):** sources with number restrictions that no number-restriction
route takes (with nominals, negative role assertions,
`DifferentIndividuals` or `SameIndividual`; or not-only-at-least
restrictions together with an RBox) still go to `.ground`, where `hG`
asks for `GroundHyp.noX : X = []`. The composed theorems say nothing about
them; the router should send them to `.decline` so that `hD` states this
openly.

**KM's merge equations, from its ground state (forty-first session).** The
dump is `KM_DUMP_WO=1` on the CB engine, whose stderr is reached through
`KM_ENGINE` (a wrapper, `cb-algorithm-scratch/s41/wrapE.sh`) with the forced
route `nominals`; the ground context is `ctx 0` (`root=false`, empty core),
printed with decoded terms (`oK`, `fK(oK)`) by the binary of `177f8397`
(`km-s41`). On the default route the hypertableau bridge answers these
probes, so the CB engine never runs there (the earlier attempt saw only
successor contexts). Probes `s40_probes/m7` and the consistent variants
`s41/mp/c1`, `c3`, `c4`, `c6`, `c7` (the inconsistent `m1`–`m6` stop at
`T -> F`):
* a merge is a **positive unit equation between two individuals, the one
  with the larger id on the left**: `T -> o3=o2` (`m7`, `c1`, `c3`, `c7`),
  `T -> o3=o1` (inverse functional, `c4`), and for a chain both `o4=o3` and
  the rewritten `o4=o2` next to `o3=o2` (`c6`);
* nothing is deleted: atoms over the merged individual stay (`r(o1,o3)`,
  `B(o3)`) next to their rewritten copies, and the equations of Skolem
  terms into both individuals stay (`f1(o1)=o2`, `f1(o1)=o3`, `m7`);
* **a Skolem term is a constant: Eq never rewrites inside it.** In `c7`
  (`r` functional, `r(a,b)`, `r(a,c)`, `C(c)`, `C ⊑ ∃s.D`) the state has
  `s(o3,f1(o3))`, its rewritten copy **`s(o2,f1(o3))`** (an individual with
  the Skolem term of another individual), and a second successor
  `s(o2,f1(o2))` from `C(o2)`; `f1(o3)` is not rewritten to `f1(o2)`.

**The locality invariant up to merge classes (`CBAlg/GroundEqMerge.lean`,
`NVGroundEqMerge.lean`, forty-first session).** Handover step (ii), the
invariant half. `LInv3 M`: a role atom between an individual `a` and a
Skolem term `f_k(o)` has `M a o`, an equation between `f_k(o)` and
`f_k'(o')` has `M o o'`, no role atom between two Skolem terms; `MrgOK M`:
`M` contains every positive equation between two individuals; `Nbr3`,
`guard_nbr3` (a guarded neighbour at `o` is a Skolem term of an individual
merged with `o`, or an individual), `locA3_rwG_f`, `locA3_rwG_i` (Eq of a
merge `a ≈ b` into an atom), `ind_of_lt` (the smaller side of an equation
with an individual as larger side is an individual, by `KInv` and
`IndLow`). **`linv3_step`**, **`linv3_runK`**: every state of KM's run
meets `LInv3 M` for every equivalence `M` with `MrgOK M` on that state; no
hypothesis on the run. `mrgK` (the equivalence generated by the state's
positive individual equations), **`linv3_ksat`**: KM's saturated ground
state meets `LInv3 (mrgK …)`. `mrgK_noind`, **`linv2_of_linv3`**: without
merges `LInv3` is `LInv2`. Non-vacuity: **`nv_linv3_ksat`** (on `kR`),
`s7` (the shape of `c7`'s state: `o₁ ≈ o₀` and `s(o₀, f(o₁))`),
**`nv_s7_linv3`**, **`nv_s7_not_linv2`**. Axioms
`[propext, Classical.choice, Quot.sound]` (`mrgK_noind`:
`[propext, Quot.sound]`; `s41/ax42.lean`).

**Handover for the next session (written at the end of the forty-first):
what this does not give, and the next step.** `mrgK` also counts an
individual equation that sits in a non-unit clause (`A(o₁) ∨ o₃ ≈ o₂`, from
an at-most restriction under a disjunction); Eq from it gives
`A(o₁) ∨ s(o₂, f₁(o₃))`. The model of step (ii) needs the semantic fact:
**every role atom `r(a, f_k(o))` true in the candidate model has
`nf a = nf o` in the model's rewrite system** (then the tree of `f_k(o)`
hangs below `nf o` and `y` of its successor context denotes `nf o`). For a
productive conclusion of such an Eq the side literals are false, so the
premise's equation holds in the model; the open part is to carry this
through later inferences that use `f₁(o₃)` as a neighbour of `o₂`. Plan:
state the invariant per clause, `LocA3 (M_c)` with `M_c` generated by the
unit individual equations of the state and the positive individual
equations of `c` itself, show it is kept by every rule (side literals are
inherited into the conclusion), and read it in the model: a productive
clause has false side literals, so `M_c` is contained in the model's
equality. Then `GroundEqModel` (`tden`, `gsucc_of`, `role_gelt`) with `y`
denoting `nf (.i o)`, then the encoding (handover item (i)), then drop
`NoIndK` (item (iii)).

**Per-clause invariant for merges in non-unit clauses: a first design and
where it breaks (forty-first session, second part; no Lean yet).** The
handover above proposed `LocA3 (M_c)` with `M_c` generated by the unit
individual equations and the positive individual equations of `c`. That
is **not** kept by Eq: Eq of `C₀ ∨ a ≈ b` into `C₁ ∨ r(a, f(o))` erases
`a ≈ b` from the conclusion `C₀ ∨ C₁ ∨ r(b, f(o))`, so `M_c` loses it. The
semantic form works better. Call a positive literal *bad* in an
interpretation `I` (ground terms to a domain, concepts and roles read
through the denotations, so congruent) when it is `r(a, f_k(o))` or
`r(f_k(o), a)` with `I(a) ≠ I(o)`, or `f_k(o) ≈ f_k'(o')` with
`I(o) ≠ I(o')`. Invariant: every `I` that satisfies the state satisfies each
clause with its bad literals removed. In the candidate model the productive
literal is the only true one, so it is not bad: `nf a = nf o` for every
true role atom with a Skolem end, which is what the model needs. Checked by
hand: the invariant is kept by ABox facts, Eq (both cases: the merge
`a ≈ b`, and a Skolem equation, which is non-bad when used), superposition
into a positive or a negative equation, Hyper (side literals of the
premises are in the conclusion; guarded neighbours come from non-bad
premise atoms), and the Succ/Pred interface atoms (local by
`locK_upE`). **It fails at Factor:** from `C ∨ s ≈ t ∨ s ≈ t'` with `s ≈ t`
true and not bad, the conclusion `t ≈ t' → C ∨ s ≈ t'` needs `s ≈ t'` not
bad, i.e. `I(o_t) = I(o_t')` from `I(f_t) = I(f_t')`. An arbitrary `I` can
identify two Skolem terms of unmerged individuals, so a run invariant over
all models cannot give it, and restricting `I` to owner-respecting
interpretations assumes what is to be shown. **Suggested route:** prove
the property inside the candidate-model construction instead of as a run
invariant: the model is built term by term in KM's order
(`EqPred.pred_model_red`), so "every productive equation between Skolem
terms, and every productive role atom with a Skolem end, joins terms of the
same merge class" can be shown by induction on that order, using the
invariant above only for clauses whose maximal term is below the current
one (where the Factor premise `t ≈ t'` is already decided by the partial
model). Then the model with merged individuals (`GroundEqModel`: `tden`,
`gsucc_of`, `role_gelt`, with `y` denoting `nf (.i o)`), the encoding
(item (i): predicate symbols indexed by normal forms), and dropping
`NoIndK`.

**Merges in non-unit clauses: what KM produces, and a justification
invariant that Factor keeps (forty-second session; `CBAlg/GroundEqJust.lean`,
`NVGroundEqJust.lean`).**

*Probes (task 0).* `KM_DUMP_WO` on the forced `nominals` route (binary
`km-s41`, ground context `ctx 0`; script
`tools/cb_differential/s42_probes/dump.sh`) on the merge probes
`s39_probes/y1`–`y4`, `s40_probes/m1`–`m7`, `s41/mp/c1`–`c7`, four new
probes `s42_probes/n1`–`n4` (a merge under a disjunction:
`(X ⊔ Y)(a)`, `X ⊑ ≤1 r`, `r(a,b)`, `r(a,c)`, plus existentials and
at-most restrictions at `b`, `c`), and 700 random small inputs with
individuals, role assertions, functional roles, at-most restrictions and
disjunctions (`gen_m.py` seeds 1–400, `gen_m2.py` seeds 1–300, the latter
always with a conditional merge); 632 runs produced a dump (the rest were
declined or timed out). Findings:
* the earlier probes have only unit clauses in the ground context; the
  conditional merges of `n1`–`n4` and the random inputs give non-unit
  clauses `Y(o₁) ∨ o₃ ≈ o₂` and literals joining two individuals that no
  unit equation merges: `Y(o₁) ∨ s(o₂, f₁(o₃))`, `Y(o₁) ∨ f₁(o₃) ≈ f₁(o₂)`;
* **Factor does produce the shape of the forty-first handover**: `n4` has
  `E(f₁(o₃)) ∨ Q₅(f₁(o₂)) ∨ Q₄(o₃) ∨ Y(o₁) ∨ s(o₃, f₁(o₂)) ∨ f₂(o₂) ≈ f₁(o₃) ∨ f₁(o₃) ≉ f₁(o₂)`
  (premise `… ∨ f₂(o₂) ≈ f₁(o₂) ∨ f₂(o₂) ≈ f₁(o₃)`), and the random runs
  1713 such Factor conclusions;
* but every one of the 4630 literals that join two individuals not merged
  by unit equations is **justified**: its two individuals are connected by
  equations from clauses `D ∨ a ≈ b` of the state whose side `D` is
  individual-level and contained in the literal's own clause (`just_ind.py`;
  in the example `D = Y(o₁)`, from `Y(o₁) ∨ o₃ ≈ o₂`). Never unjustified.
* `n1`–`n4` on the default and `nominals` routes agree with HermiT
  (`s42_probes/probes_n.log`); all 700 random inputs were then compared
  with HermiT (`s42_probes/hermit_random.log`): the default route agrees on
  700 of 700; the forced `nominals` route agrees on 695 and times out
  (60 s, no answer) on 5. No wrong answer, so no engine bug.

*Why the simpler invariant suffices.* The semantic bad-literal invariant
failed at Factor because a model may identify Skolem terms of different
classes. The syntactic justification does not look at models: a
justification's side literals are individual-level, and in KM's
term-major order (individuals below Skolem terms, `IndLow`) every
individual-level literal lies below every other one. A rule drops only the
maximal literal of a premise; if that literal is individual-level, the
whole premise is, and so is the literal to be justified, which is then
trivially local. So no rule drops a side literal of a justification, Factor
included. No induction in the model construction is needed.

*Lean.*
* `IL y` (individual level: the canonical encoding of `y` is ranked at an
  individual); **`lr_lt_IL`**: individual-level literals lie below all
  others (from `EqPred.OrdOK` and `IndLow`); **`il_of_max`**,
  **`il_of_smax`**: if the maximal literal is individual-level, so is the
  whole clause; `locK3_of_IL`.
* `JRel KS r a b`: a clause `d ∨ a ≈ b` of `KS`, individual-level, with `d`
  inside `r`; `JM KS r` its equivalence closure; `rest c z` (`c` without the
  head literal `z`); **`JInv KS`**: every head literal `z` of every clause
  `c` is `LocK3 (JM KS (rest c z))` (a role atom between `a` and `f_k(o)`
  has `a`, `o` joined; an equation between `f_k(o)`, `f_k'(o')` has `o`,
  `o'` joined). `ISub`, `jm_mono`, `isub_A`, `isub_B`.
* **`jinv_step`**, **`jinv_runK`**, **`jinv_ksat`**: every state of KM's
  run, and its saturated ground state, meet `JInv`; hypotheses `K.WF` and
  `EqPred.OrdOK K.tr K.lr` only (all eight rules: ABox, Eq into positive and
  negative equations, Factor, Eq into atoms with a merge `a ≈ b` or a
  Skolem equation, Hyper, Pred, successor cores).
* **`jm_sound`**: a valuation that satisfies the state and makes `r` false
  identifies `JM KS r`; **`jinv_prod`**: in such a valuation a clause whose
  only true literal is `z` (a productive clause) has `z` local up to the
  valuation's equality on individuals. This is the property the model with
  merged individuals needs (every productive role atom with a Skolem end
  joins `nf a` and `nf o`), stated for any valuation, independent of the
  encoding. **`linv3_of_jinv`**: `JInv` gives `LocK3 (mrgK KS)` on head
  literals.
* Non-vacuity: **`nv_jinv_ksat`** (on `kR`, `gS3_ord`); `sN`, the shape of
  `n1`'s state (`Y(o₀) ∨ o₂ ≈ o₁`, `Y(o₀) ∨ r(o₁, f(o₂))`):
  **`nv_sN_jinv`**, **`nv_sN_prod`** (`jinv_prod` applies with `Y(o₀)`
  false and gives `g o₁ = g o₂`), **`nv_sN_not_unit`** (no unit merge in
  `sN`). Axioms `[propext, Classical.choice, Quot.sound]` (`lr_lt_IL`,
  `locK3_of_IL`: `[propext]`).

**Handover for the next session (written at the end of the forty-second):
the model with merged individuals and the encoding.** Task 1 of the
forty-first handover is done by `jinv_ksat` + `jinv_prod` (no model
induction). What remains of H5 (d):
(2) *The model with merged individuals.* `EqPred`'s valuation reads
`out R a` and `out R b` as two symbols; after a merge they must agree.
Analysis (forty-second session, second part; no Lean yet):
* *Renaming the clause set first does not work.* Fix `ν a := nf (.i a)`
  after the individual stages, drop the individual-level literals (decided
  by then), rename individuals in symbols and terms by `ν`, and run the
  Skolem stages on the result with the individuals as interface. The
  renamed set is not closed for any rank we can name: `lr` is injective in
  the symbol (`OrdOK.pinj`; KM orders role atoms lexicographically on their
  ends), so renaming can change which literal of a clause is maximal (in
  `P(s) ∨ r(a, s)` with `r(a, s)` maximal, after `a ↦ b` the rank may put
  `P(s)` on top, and KM never did Eq into `P(s)` there).
* *Read symbols through `nf` instead* (the fortieth handover's item (i)):
  `valN (p q u) := J (ν q) (nf u)` with `ν q` the symbol with its
  individual replaced by its normal form. Canonical role atoms between
  individuals sit at the larger individual (`cnG`), so the individual in a
  symbol is at most the atom's term; at a term's stage the readings of the
  atoms at or below it are already fixed, except the loop `r(a, a)` (symbol
  individual equal to the term), which needs its own case.
* *The per-term part is simple in the ground context*: KM's ground clauses
  have no predicate atom in a body (`KShape.nopred`), so at a Skolem term
  `s` the candidate model is "an atom is true iff some clause has it as its
  maximal atom and every other literal false"; every clause is then true
  for any rank of the merged variables. What needs proof is the **Supp
  property with the normal-form symbol**, which Hyper at `ν a` uses: a true
  `J (out R b) s` must have a KM clause with `r(b, s)` strictly maximal and
  everything else false. Plan: produce only from clauses whose maximal atom
  has a normal-form symbol; a clause `C ∨ r(a, s)` (maximal, `ν a = b ≠ a`)
  is satisfied through KM's Eq of the productive merge `C₀ ∨ a ≈ a'` (`C₀`
  false, `a'` one step towards `b`) into it, which gives
  `C₀ ∨ C ∨ r(a', s)` (`KClosedC.supR` with `s = .i a`, modulo
  subsumption); induction on the sum of the ranks of the symbol individuals
  of the clause (Eq replaces `a` by a smaller `a'`), as `EqPred.step`
  inducts on the number of atoms over a reducible term.
* *Prerequisite*: a productive equation for every reducible individual
  (`nf (.i a) ≠ .i a` gives a clause with `a ≈ t` maximal, the rest false,
  `nf (.i a) = nf t`). `EqPred.pred_model_red` only gives some head equation
  (`red`); `EqFlat.step` has to expose the productive one (add it to
  `EqFlat.Inv`/`EqPred.Inv`).
* Then the joined model: `R(d, e) :↔ ∃ a, ν a = d ∧ J (out R (ν a)) e`,
  `y` of the successor context at `f_k(o)` denotes `ν o`, and `jinv_prod`
  (with `V := valN`, `g := ν`) gives `role_gelt`.
(3) *The encoding*: `GroundEqC.cnG` read through `ν`; `CnOK` then
depends on `ν`, so carry it as an invariant of the construction.
(4) Drop `NoIndK`/`KShape.noind` (`GroundEqKM` lines 292/471, `GroundEqC`
603/769), then the end-to-end theorems (`km_eq_run_*` without `NoIndK`) and
the router witnesses (`eq_route_*`, `km_composedXE_*`, which then lose
`EqHyp.run`, and the role-assertion hypothesis of the H5 route).

**The candidate model with merged individuals, built on KM's atoms
(forty-third session; `CBAlg/GroundEqN.lean`, `GroundEqNK.lean`,
`GroundEqNRank.lean`, `GroundEqNHyp.lean`, `GroundEqNLoc.lean`,
`NVGroundEqN.lean`, `NVGroundEqNLoc.lean`).**

*Design.* Instead of reading the individual inside a predicate symbol
through `nf` (the forty-second handover), the model is built directly on
KM's atoms `KA` (`B(t)`, `R(u, v)`, `s ≈ t`), where every argument is
rewritable, exactly as KM's Eq rewrites a role atom at either end
(`KClosed.supR` with `OnS`). The valuation reads an atom at the normal forms
of its arguments (`valK nf J`, `J` on atoms over normal forms), so the
canonical encoding (`cnG`, `EqPredC`) and its re-encoding problem (handover
item (i) of the fortieth session) are bypassed: task 3 (the encoding) is no
longer needed on this route. The construction goes up the term order as
`EqPred.step`: at the term `s` the equational layer is `EqFlat.step`; the
atoms over `s` are valued by `IcG`, a candidate model with redirection (an
atom over `s` with a reducible argument takes the value of its normal form,
an atom over normal forms is true iff some clause produces it). A clause
whose maximal atom has a reducible argument `w` is true because KM's Eq of
the productive equation of `w` (from `EqFlat.step` if `w = s`, from the
invariant if `w` lies below) into that atom gives a clause with a smaller
sum of ranks of atoms over `s`; this needs the order to be **monotone**
(replacing arguments by smaller terms lowers the rank, `OrdK.mono`).

*Lean.*
* `GroundEqN`: `IcG` (`IcG_red`, `IcG_prod`, `IcG_base`), `OrdK`,
  `KClosedN`, `SuppN`, `ProdE`, `InvN`; **`stepN`**, **`model_n`**: a set
  of KM ground clauses closed under KM's Eq rules, with atoms of the ground
  context, no atom in a body, oriented equations and no empty clause, has
  `nf`, `J` with every clause true, a productive clause for every true atom
  over normal forms, and **a productive equation for every reducible term**
  (`ProdE`: the prerequisite of the forty-second handover). No hypothesis on
  merges.
* `GroundEqNK`: `lkC` (KM's rank through `canonC`), `SymMono` (at a fixed
  term, a role symbol with a smaller individual ranks lower), `KShapeN`
  (`KShape` without `noind`); **`ordK_lkC`** (`OrdOK` + `IndLow` +
  `SymMono` give `OrdK`), **`kclosedN_of`**, **`km_model_n`**.
* `GroundEqNRank`: `codeS`, `glrS` (as `GroundEqRoute.glrN`, role symbols
  ordered by their individual): **`glrS_ord`**, **`glrS_sym`**.
  `SymMono` is the only new condition on the order; KM's own order leaves
  `R(a, f(o))` and `R(a', f(o))` incomparable when ground atoms are ordered
  by their individuals (calc.rs `pred_lteq`, `ground_individuals_within`),
  so a linear extension may order them by the individual.
* `GroundEqNHyp`: `gIN` (concepts and roles by `J` on normal forms, an
  individual denotes its normal form `gindN`, `f_k` at `b` denotes
  `nf (f_k(b))`), `holdsO_iffN`; **`geq_hyperN`**, **`km_geq_hyperN`**:
  under `KHypClosed`, every ontology clause with a Skolem-free body holds at
  every individual element (every individual denotes a representative,
  `gindN_rep`).
* `GroundEqNLoc` (`jinv_prod` read in this model, replacing `KLocal`):
  **`loc_suppN`**, **`loc_prodE`** (productive atoms and productive
  equations are local up to `nf` on individuals), **`owner_nf`** (if
  `nf (f_k(o)) = f_j(o')` then `nf o = nf o'`: a class of Skolem terms
  hangs below one merged individual), **`role_rep`**, `role_rep'` (a true
  role atom between a representative `a` and an irreducible `f_k(o)` has
  `nf o = a`). Non-vacuity `NVGroundEqNLoc`: `kS3` (with `r(L, f(L))` and
  its rewritten copy `r(S, f(L))`), `kS3_closed`, `kS3_jinv`,
  **`nv_role_rep`** (`nf L = S` read off the productive clause of
  `r(S, f(L))`).
* Non-vacuity (`NVGroundEqN`): `kS L S` (the shape of `c7`: `r(a, L)`,
  `r(a, S)`, `C(L)`, `C(S)`, `L ≈ S`), `kS_closed`, `kS_shape`,
  **`kS_not_noind`**, **`nv_km_model_n`** (the model merges `L` into `S` and
  has a productive equation for `L`); `kS2` with `B(L)`, `B(S)` and
  `O2 = [C(x) → B(x)]`, `kS2_hyp`, **`nv_km_geq_hyperN`**. Axioms
  `[propext, Classical.choice, Quot.sound]` (`s43/ax2.lean`, `ax43.log`).

*An obstacle for the joined model: Skolem terms of merged individuals.*
Probe `s43_probes/p1c` (`r` functional, `r(a, b)`, `r(a, c)`, `C(c)`,
`C ⊑ ∃s.D`, `B(b)`, `D ⊓ ∃s⁻.B ⊑ E`; dump `d_p1c.err`, forced `nominals`
route, ctx 0): KM merges `c = o3` into `b = o2`, keeps `D(f1(o3))` and
rewrites `s(o3, f1(o3))` to `s(o2, f1(o3))`; `B(o2)` holds, but
**`E(f1(o3))` is never derived**, only `E(f1(o2))` (the successor `f1(o2)`
of `C(o2)`). The successor context of `f1(o3)` never receives `B(y)`: KM
offers `B(o2)` to the successors of `o2` only (`KForestClosed.offer`), and
its Pred needs a premise with `B(o3)` maximal, which KM never derives (Eq
rewrites `o3` to `o2`, not back). So in the merged model the element
`f1(o3)` is an `s`-successor of `b` with `D`, `B` at `b` and no `E`: the
tree below a Skolem term whose owner is not a representative cannot be
started from KM's successor context (`ground_start` fails: the interface
clause `B(y) → …` of that context is false). KM's answer is right here
(`f1(o2)` is the witness; `p1`–`p4` make it inconsistent and KM finds it;
`q1`, `q2` try to make the `D`-successors of `c` and `b` choose differently;
all agree with HermiT on the default and `nominals` routes,
`probes_s43.log`). The joined model therefore has to use only Skolem terms
whose owner is a representative: for those every interface atom
`upE b k a` is over normal forms and has a productive clause. What is not
known: the element of `f_k(b)` is `nf (f_k(b))`, and KM's term ids are
**function-major** (calc.rs `comp_term` packs `(f << bits) + o`), so
`nf (f_k(b))` can be `f_j(o3)` with `j < k` and `o3` merged into `b`
(an at-most restriction at `b` equating `f_k(b)` with `f_j(o3)` while
`f_j(b)` stays apart). No KM run with this shape has been found yet:
`q3`, `q4` (`G ⊑ ∃s.(Q ⊓ M)`, `G ⊑ ≤1 s.Q`, `D ⊑ Q ⊔ K`,
`D ⊓ ∃s⁻.B ⊑ K`, `B(b)`, `C(c)`, `C ⊑ ∃s.D`) aim at a `Q`-successor of `c`
merged with the one of `b`, but KM derives `K` at both `D`-successors
(`f1(o3)` and `f1(o2)`) and no equation between `f2(o2)` and `f1(o3)`
(its normal form of `D ⊓ ∃s⁻.B ⊑ K` introduces definers and a Skolem term
for the inverse role); both agree with HermiT (9 probes, 18 runs, all
agree).

**Search for the Skolem-owner shape (forty-third session, second part;
`tools/cb_differential/s43_probes/skolem_owner`).** The 300 inputs of
`s42` `gen_m2.py` with the conditional merge made unconditional
(`(X ⊔ Y)(a)` replaced by `X(a)`; `skrun2.sh`, forced `nominals` route,
296 dumps, 3 time-outs) and the 632 `s42` dumps: with the unit equations
only (`ufscan.py`: merge classes, KM's function-major order), **no**
Skolem term owned by a representative has a normal form owned by another
individual. Conditional clauses with the shape `D ∨ f_k(b) ≈ f_j(o)`
(`o` merged into `b` by a unit, `f_j(b)` not in the class): 15 in 6 runs
(`condscan2.py`, `condscan2.log`); 6 are discharged by a side literal that
is a unit fact after merging (e.g. `C4(o3) ∨ f2(o2) ≈ f1(o3)` with
`C4(o2)` a unit in `u_g168`), 9 in 4 runs (`s42/rnd` `d59`, `d142`,
`d287`, `d310`) are undecided: whether their side literals are false needs
the candidate model itself. These four runs agree with HermiT (`s42`
logs). Next step for the question: compute `model_n`'s model on the dumps
(a Python port of the construction: term-major order, KM's literal order
for the productive clauses) and read off `nf (f_k(b))`.

**The Skolem-owner question settled; owner-major Skolem ids; Eq at the
non-maximal end of a role atom (forty-fourth session;
`tools/cb_differential/s44_probes/skolem_owner`; `engine/src/calc.rs`,
`engine.rs`, `cli.rs`; `CBAlg/GroundEqNOwner.lean`,
`NVGroundEqNOwner.lean`).**

*The dumps of the forty-second and forty-third sessions were interleaved.*
`classify` runs the engine with several worker threads, and every thread's
`KM_DUMP_WO` block went to one file: the "last ctx-0 block" that `ufscan.py`
and `condscan2.py` read mixed clauses of different runs (d59 had three
ctx-0 blocks, the first cut off after 295 of 598 clauses; d142's last block
lacked Eq conclusions that the run had). New dumps with `KM_THREADS=1
RAYON_NUM_THREADS=1`, one file per engine call (`dumpS.sh`, `wrapS.sh`)
have one ctx-0 block each.

*`gmodel.py`*: a Python port of `model_n` on the ground clauses of the
ctx-0 block (KM's term ids, term-major literal order with equations below
inequations below atoms at the same maximal term, any fixed order among
atoms over one term; the Bachmair–Ganzinger construction in clause order;
`OWNER=1` switches to owner-major ids). It checks that every clause is true
in the result and prints the normal form of every Skolem term of a
representative. On the clean dumps of d59, d142, d287, d310 (old engine):
d142, d287, d310 have every clause true; **d310 has `nf (f4(o3)) =
f2(o4)` with `o4` merged into `o3`** (productive clause `C0(o4) ∨
Q_13(o2) ∨ Q_13(o3) ∨ Q_16(o2) ∨ f4(o3) ≈ f2(o4)`, every side literal
false): the case of the forty-third handover exists. d59 has one false
clause, `r(o3, f2(o3))`, with `o3 ≈ o1`: KM never derived `r(o1, f2(o3))`.

*Bug 1 (engine, Eq).* `eq_from_pred` (a new maximal atom against
worked-off equations) looked up equations only for the atom's maximal
term, so `R(o, f(o'))` arriving after `o ≈ o''` kept its individual end;
`eq_from_equation` (the other order) rewrites both ends. KM's closed state
then failed `KClosedC.supR` (`OnS`, either end), a hypothesis of
`km_model_n`. Fix: `eq_from_pred` tries every rewrite position of a role
atom. Test `engine::tests::eq_from_pred_rewrites_the_non_maximal_end_of_a_role_atom`.

*Fix for the Skolem owner: owner-major ids* (fix (a) of the forty-third
handover; (b) would need the edge's `y` to denote the representative in
both the offer and Pred, with re-offers when a merge appears later).
`comp_term` packs `(o << COMP_FN_BITS) + f` (individual high, function
low), `comp_parts` and the certificate decoders (`cli.rs` `cb_wire_term`,
`cb_pred_backwards`; Lean `CBLiveStateWire.decodeRawTerm`) read it so; the
layout parameter is now the function width `comp_fn_bits`
(`KM_COMP_FN_BITS`, default 15: 32,767 functions and 130,943 individuals;
`choose_comp_fn_bits`, `choose_comp_fn_bits_unknown_functions`,
`comp_individual_capacity`; the wire field `comp_ind_bits` is renamed
`comp_fn_bits` in Rust and Lean). Tests `calc::term_encoding_tests::*`
(`composite_terms_are_owner_major`, the exact-fit and ORE-extreme cases
recomputed). With `OWNER=1`, `gmodel.py` on the new engine's dumps:
on d59, d142, d287, d310 every clause is true and every Skolem term of a
representative has a normal form owned by it or an individual (d59 now
has `r(o1, f2(o3))`; d310 orients the equation towards `f4(o3)`). Wider
scan (`scan_all.sh`, `logs/scan_all.log`): new-engine dumps of the 400 +
300 `s42` inputs, the 302 `s43/sk` and the 9 `s43/mp` probes (991 dumps;
3 inputs found inconsistent before the engine): **no** Skolem term of a
representative with a normal form owned by another individual, and no
false clause except in `rnd2/g265` (below).

*Lean (`GroundEqNOwner`).* `OwnerMajor tr` (Skolem terms ordered by their
individual first); **`owner_rep`**: under `JInv`, a model of `model_n`
(`hsat`, `hdec`, `hprod`), `IndLow`, an injective `tr` and `OwnerMajor`,
`nf (f_k(b)) = f_j(o)` with `b` a representative gives `o = b`;
**`rep_nf_cases`**: `nf (f_k(b))` is an individual or a Skolem term of
`b`. `gtrO` (owner-major rank) with `gtrO_low`, `gtrO_inj`,
**`gtrO_owner`**. Non-vacuity (`NVGroundEqNOwner`): **`nv_owner_rep`**
(the hypotheses on a state with the merge `o₁ ≈ o₀`, rank `gtrO`),
**`nv_gtrN_not_owner`** (the route's function-major `gtrN` is not
owner-major). `GroundEqNRankO`: `glrO`, `GroundEqNRank.glrS` over `gtrO`:
`gtrO_lt` (the bound `MN`), **`glrO_ord`** (`EqPred.OrdOK gtrO glrO`),
**`glrO_sym`** (`SymMono`): with `gtrO_low` and `gtrO_owner`, every order
condition of `km_model_n` and `owner_rep` holds for one order (item (1) of
the handover below). Axioms `[propext, Classical.choice, Quot.sound]`
(`s44/ax44.lean`, `logs/ax44.log`).

*Checks.* Answers of the new engine (`km-s44`) against the
forty-first-session binary (`km-s41`, whose answers agreed with HermiT on
these inputs, `s42/hcmp.log`, `s43/probes_s43.log`) on the default and
`nominals` routes, 1,011 inputs (the 400 + 300 `s42` inputs, the 302
`s43/sk`, the 9 `s43/mp` probes; `cmp.sh`, `logs/cmp.log`): 2,021 of
2,022 answers identical (18 of them time-outs of both at 30 s on the
`nominals` route, the known ones); the one difference is `s43/sk/u_g99`
on `nominals`, a time-out before and `CONSISTENT` now (11 s), which agrees
with HermiT. `cargo test --release --no-fail-fast --lib` and the integration tests that touch nominals, merges or the live-state wire (`abox_assertions`, `bridge_nominal_merge_reuse`, `cb_live_state`, `cb_nn1811`, `cb_nominal_merge_import`, `merge_hypotheses`, `nominal_cb_predecessor`, `nominal_ground_body`, `nominal_label_relay`, `nominal_seq_order`, `r3_disjunctive_equality`, `source_incremental_nominals`): lib 3,284 pass, 22 fail = the 21 known checker-dependent failures (the list of `s36/full_test.failed`) and `orchestrate::tests::composite_layout_uses_source_individuals_before_nominal_clause_augmentation`, whose expected widths were function-field widths after the change (fixed: 17, 19, 15, 17, 17; rerun passes, `s44/logs/t2.log`); every integration test listed passes (`s44/logs/sel_test.log`). The full integration suite (121 test binaries, one LTO link each) was not run: a first attempt ran out of memory at `-j 4`, a second at `-j 1` was stopped after an hour of linking.

*`rnd2/g265` and ground hypothesis clauses (second part of the session).*
The two false clauses of `g265` (`Y(o3) → Q_8(o3)`, `Y(o3) → Q_9(o3)`
beside `→ Y(o3) ∨ Q_6(o3)`) were an error of `gmodel.py`: it ordered
concepts over one term by name, which is not a linear extension of KM's
order when the Sequoia definer order is on (`KM_SEQ_ORDER`, switched on
automatically when a disjunctive head holds an internal definer: internal
`Q_i` above named concepts), so it made `Y(o3)` true where KM's order has
`Q_6(o3)` maximal. With internal definers above named concepts (a linear
extension in both modes) every clause of `g265` is true, and the rescan of
all 991 dumps (`logs/scan_all2.log`) has no false clause outside the 30
inconsistent runs and no Skolem term of a representative with a foreign
owner. Probes `s44_probes/onend/y1`–`y3` (`g265` with `¬C3(b)`, `¬X(a)`,
both) agree with HermiT on both routes. **The shape outside the proof**:
65 of the 991 runs have ground clauses with a body atom in the ground
context, such as `Y(o3) → Y(o3)` and its consequences `Y(o3) → Q_8(o3)`:
the ground context is the *target* of a Succ (a label offered to it as a
hypothesis, to be returned by Pred). `KShapeN.nopred` ("no atom in a
body") excludes these states, so `km_model_n` does not cover these runs.
No wrong answer is known (all clauses true in the port's model, the
answers agree with HermiT). Suggested change on the proof side: let
`model_n` take clauses with ground hypothesis atoms whose atoms are never
maximal (in `g265` the bodies are named concepts, below the internal
heads), or prove that every such clause is subsumed once the hypothesis is
replaced by the ground context's own value of the atom; an engine change
(not offering labels to the ground context) would change the exchange
with nominal edges and is not suggested before the proof side is tried.

*Was the one-end rewriting observable?* Argument that it is not: an
individual `c` merged into `b` passes every head atom over `c` to `b` (Eq
at the maximal term always fired), and the successor contexts of Skolem
terms of `b` receive `b`'s labels, a superset of `c`'s; so every
derivation at `c` is repeated at `b`, and the missing `R(b, t)` beside
`R(c, t)` only lacks a duplicate of what `b` derives itself. Probes
`s44_probes/onend/e1`–`e3` (a merge from a functional role, a role atom
to a nominal returned by Pred from a successor of the merged individual,
a universal restriction at the representative or at the merged one) agree
with HermiT on both routes with the old and the new engine; the 1,011
inputs above agree as well. So the bug broke the proof's closure
hypothesis (`KClosedC.supR`), not, as far as found, an answer.

**Ground clauses with hypotheses from other contexts (forty-fifth session;
`CBAlg/GroundEqNBody.lean`, `NVGroundEqNBody.lean`;
`tools/cb_differential/s45_probes/ground_hyp`).** Item (3') of the
forty-fourth handover, decided on the proof side. Every rule of the ground
context (Eq into equations, inequations and atoms, Factor, Hyper, Pred)
keeps every body atom of its premises, and a clause that subsumes a
body-free clause is body-free. So the **body-free part** `noBody KS` of a
closed state is closed again, and the merged model is built on it; the
hypothesis clauses (`Y(o3) → Y(o3)`, `Y(o3) → Q_8(o3)` in `g265`) need not
be true in it: they answer the context that offered the hypothesis, and
the ground model satisfies every ontology clause at the individuals
through Hyper on body-free premises alone.
* `kclosedC_noBody`, `khyp_noBody`, `kforest_noBody` (Eq, Hyper and the
  exchange with successor contexts pass from `KS` to `noBody KS`),
  `jinv_noBody` (a justification inside a body-free clause uses only
  body-free clauses), `KShapeH` (`KShapeN` without `nopred`),
  `kshapeN_noBody`.
* **`km_model_nH`**, **`km_geq_hyperNH`**, **`owner_repH`**: `km_model_n`,
  `km_geq_hyperN`, `owner_rep` for a state **with** hypothesis clauses:
  every body-free clause is true, productive clauses and equations come
  from the body-free part. The closure hypotheses are asked of
  `noBody KS` only (weaker than of `KS`).
* Non-vacuity (`NVGroundEqNBody`): `kH L S` = the merge state `kS L S`
  plus `C(a) → C(a)`; `kH_not_shapeN` (outside `KShapeN`, so `km_model_n`
  does not apply), `noBody_kH`, `kH_shapeH`, **`nv_km_model_nH`** (the
  model merges `L` into `S`).

The run-level model (`GroundEqRun.StepK`) has no rule that offers a
successor's `B(y)` to the ground context, so `ksat` never holds hypothesis
clauses and the run theorems are unaffected; the engine's extra clauses
are covered at the state level (above), which is what the dump checks test.

*Start of the joined model on the merged ground model
(`CBAlg/GroundEqForestN.lean`, `NVGroundEqForestN.lean`; first part of
item (2)).* `gJ0N` (the start interface read off `valK nf J`),
`nfA_upE` (at a Skolem term of a representative every substituted
interface atom is over normal forms), `prod_upEN`, `isMaxKC_ofN`,
**`ground_startN`**, **`ground_tree_factsN`**: `GroundEqForest.ground_start`
and `ground_tree_facts` for the merged model, on any state with `KShapeN`
(take `noBody KS`), at `f_k(o)` with `nf (.i o) = .i o` and
`nf (f_k(o)) = f_k(o)`. Non-vacuity **`nv_ground_tree_n`**: the state of
`NVGroundEqForest` plus the hypothesis clause `A(o) → A(o)`, through
`km_model_nH`; `f₁(o)` merged into `f₀(o)`, the start interface has
`r(y, x)` and `A(y)`, every tree node has the facts. Axioms of all new
theorems `[propext, Classical.choice, Quot.sound]` (`s45/ax45.lean`,
`logs/ax45.log`).

*Re-check on the dumps with KM's real order (`gmodel2.py`,
`scan_body.sh`, `scan_body.log`).* The port's order among concepts over
one term was a guess (internal `Q_i` by their number); `g265`'s signature
shows KM interns `Q_1` before `Q_0`, so it was not KM's order. The engine
now prints, under `KM_DUMP_WO`, one line `== sig seq=<regime>
concepts=[...] roles=[...]` (signature in interning order, internal
concepts marked; `engine.rs`, diagnostic only), and `gmodel2.py` reads it:
same-term concepts in the Sequoia regimes (`seq` 1, 3) put internal
concepts above named ones and order them by iri (calc.rs
`pred_lteq_base`), otherwise they are incomparable in KM (any order is a
linear extension); role atoms over one maximal term are ordered by
`(s, t, iri)` as in KM (the old port used the smaller argument and the
name); individuals below Skolem terms, owner-major ids. `NOBODY=1` builds
the model on the body-free clauses only, as `km_model_nH` does. New
single-thread dumps of the 1,011 merge inputs with the new binary
(`km-s45`, forced `nominals` route): 991 dumps (768 in regime 3, 223 in
regime 4), 3 inputs found inconsistent before the engine, 17 runs without
a ground block (time-outs, as in the forty-fourth session). In every dump
every body-free clause is true except the empty clause of the 30
inconsistent runs; no Skolem term of a representative has a normal form
owned by another individual; the 65 runs with hypothesis clauses keep
them all true as well (not needed by the proof).

**The joined model with merged individuals, the run and the router without
`NoIndK` (forty-sixth session; `CBAlg/GroundEqModelN.lean`,
`GroundEqRunN.lean`, `GroundEqRouteN.lean`, `GroundEqBody.lean`, witnesses
`NVGroundEqModelN.lean`, `NVGroundEqRunN.lean`, `NVGroundEqRouteN.lean`).**
Items (1), (2), (3) and (3'') of the forty-fifth handover are done.

*`GroundEqModelN` (items 1 and 2).* The tree section of `GroundEqModel`
was copied (the route "copy with the new start interface"): data `GDN`
(`J` on atoms, as in `model_n`), hypotheses `JOKN` on a body-free state `S`
(`KShapeN`, `KForestClosed`, `ShapeF`, `ClosedE`, `idem`, `rep`, `sat`,
`supp`, `JInv`, and `owner`: a Skolem term of a representative keeps its
owner). Addresses `(b, none)` exist only for representatives
(`nf (.i b) = .i b`); `f_k(b)` is an element (`SkAliveN`) when `b` is a
representative, `f_k(b)` irreducible and some atom over `f_k(b)` and `b`
true; the tree below it starts from `gJ0N` (`ground_startN`,
`ground_tree_factsN`). `tree_sat` as before; at the root `B(y)` reads
`J (B(b))` because `b` is a representative. Individual part: `gsucc_of`
(a Skolem element has a successor context: `SuppN` gives a productive
clause, `isMaxKC_ofN` makes its atom maximal, `KForestClosed.succ`),
`conc_gelt`, **`role_gelt`** (a role atom between a representative `b` and
an irreducible `f_k(o')`, `o'` a representative, forces `o' = b` by
`role_rep`/`role_rep'`: this replaces `KLocal`), **`skol_alive`** (a true
atom over `nf (f_i(b))` makes it an element; `owner` gives its owner `b`),
**`ind_sat`** (`geq_hyperN` read through the ground elements), `jI_model`,
`jI_fact`, `jI_eq` (merged individuals denote one element), and
**`km_eq_modelN`**: for a KM ground state `KS` whose body-free part is
closed under Eq, Hyper and the exchange with closed successor contexts,
with `KShapeH` (hypothesis clauses allowed), `JInv`, an `OrdOK` order that
is `SymMono` and `OwnerMajor`, there is a model of the ontology in which
every fact between individuals of `KS` holds and every equation between
individuals of `KS` identifies them. No `KLocal`, no `NoIndK`.
Non-vacuity **`nv_km_eq_modelN`**: the merge state `kS2 L S` (`r(a, L)`,
`r(a, S)`, `C(L)`, `C(S)`, `B(L)`, `B(S)`, `L ≈ S`) with `C(x) → B(x)`,
no successor contexts (`Ctx = Empty`), order `glrS` over `gtrN`, which is
owner-major for one Skolem function (`gtrN_owner1`): the model satisfies
the clause, identifies `L` and `S`, and makes `B(L)` true.

*No `NoIndK` (item 3).* `GroundEqRunN`: **`km_eq_consistent_iffN`** (the
readout on a sound state), **`km_eq_run_consistent_iffN`**,
**`km_eq_run_entails_iffN`** (KM's run decides consistency and
class-assertion entailment for any ABox of facts between individuals, with
`SymMono K.tr K.lr` and `OwnerMajor K.tr` in place of the run hypotheses;
`JInv` from `jinv_ksat`, the shape from `kshapeH_of`). `GroundEqRouteN`:
`TuneOKN` (`TuneOK` plus the two order conditions), `tuneO` with
**`tuneOKN_O`** (KM's owner-major ranks `gtrO`, `glrO` meet it for every
finite signature), **`kmK_consistent_iffN`**,
**`eq_route_consistent_iffN`**, **`eq_route_entails_iffN`**, `EqHypN`
(`EqHyp` without `run`), **`km_composedXEN_entails`**,
**`km_composedXEN_consistent`** (the router `routeXE` itself is
unchanged). Non-vacuity: `NVGroundEqRouteN`, source `xm` = the ontology of
`xe` (`A ⊑ ∃r.B`, `A ⊑ ∃r.C`, `A ⊑ ≤ 1 r.⊤`) with `A(a)` and the role
assertions `r(a, b)`, `r(a, c)` (a forced merge; the old `EqHyp.run` asked
for a run without merges here): `nv_routeXE_m`, **`nv_eqHypN`** (tune
`tuneO`), `nv_consistent_m`, **`nv_eq_run_m`** (KM's state for `xm` has no
empty clause, through `km_eq_run_consistent_iffN`), **`nv_composedXEN`**;
`NVGroundEqRunN.nv_km_eq_run_entailsN` (the run `qK` of
`NVGroundEqEntail`, where both order conditions hold trivially).

*The offer to the ground context in the run model (item 3'').*
`GroundEqRun.StepK` has a ninth rule: when a successor context `v` of
`(o, k)` holds a clause with `B(y)` in its head, the ground context gets
the hypothesis clause `B(o) → B(o)` (the engine's offer along the edge
`(id, o)`; the trigger is any head occurrence, a superset of the engine's,
which is harmless because the clause is a tautology). From then on the
run's ground state can hold clauses with body atoms. Changes:
`GoodN (.a x) := GAOK x` (body atoms allowed in `KInv`); the new case in
`kinv_step`, `kvalid_step` (the clause is valid in every model),
`linv_step`, `linv2_step`, `skEq_step`, `linv3_step`, `jinv_step` (a
concept atom is local; no positive equation); `kshape_of` now gives
`KShape` of the body-free part `noBody (ksat K).1`, and
`km_eq_run_consistent_iff` reads the state out through it (same statement:
the empty clause has no body, so it is in the state iff it is in the
body-free part; the closure lemmas `kclosedC_noBody`, `khyp_noBody`,
`kforest_noBody` moved from `GroundEqNBody` to the new `GroundEqBody`,
imported by `GroundEqRun`). All theorems downstream keep their statements;
the run theorems (`km_eq_run_*`, `eq_route_*`, `km_composedXE_*` and the
`N` versions) now describe the procedure with the exchange, so they cover
the 65 dump runs with hypothesis clauses at the run level too. Not
modelled: r-Pred returning the consequences `B(o) → Q(o)` to the
successor context (the successor side's `EqProc` has no rule that reads
ground clauses with bodies); the readout does not need them.

Axioms of all new theorems `[propext, Classical.choice, Quot.sound]`
(`cb-algorithm-scratch/s46/ax46.lean`, `ax46b.lean`, `ax46c.lean`, logs
`s46/logs/ax46*.log`).

**Handover for the next session (written at the end of the forty-sixth).**
Items (1)–(3'') of the forty-fifth handover are done. Next:
(1) *r-Pred of hypothesis consequences*: model the return of `B(o) → Q(o)`
to the offering successor context in `EqProc` (soundness: the clause is
valid in every model; the successor side's closure is not needed by the
readout), if the run model should match the engine's exchange in both
directions.
(2) *The `N` route in `RustInstances`/engine certificates*: the published
route theorems with `TuneOKN` should be the ones the engine's certificate
wire refers to for sources with role assertions; check that the engine's
ground order is `glrO`-shaped (owner-major ids since the forty-fourth
session; `SymMono` orders role atoms over one term by their individual,
as `pred_lteq_base` does).
(3) Engine follow-ups of the forty-fourth handover (certificate tests that
decode packed terms run only through `cargo test`; stale `Nominals.lean`
mirror) still open.

**Handover for the next session (written at the end of the forty-fifth):
the joined model with merged individuals.** Item (3') of the
forty-fourth handover is done (`GroundEqNBody`, above): from now on every
statement about KM's ground state is made of `noBody KS` with
`KShapeH KS`. Item (2) is started (`GroundEqForestN`: the start nodes).
Next, in order:
(1) *`GroundEqModelN`, tree part.* The tree section of `GroundEqModel`
(`facts_at` to `tree_sat`, lines 186–460) uses the ground model only
through `facts_at` (= `ground_tree_facts`), `root_jint` (= `ground_start`
and `localM_spec`), `h.closedE`, and one step of `tree_agree` that reads
`B(y)` at the root as `g.J (.c B) (.i o)` (with `h.fix`). Suggested
route: generalise `GD`/`JOK` of `GroundEqModel` to a start interface
`gJ0'` and an individual concept valuation, with hypotheses "facts at
every node", "root agrees with `gJ0'`" and "`gJ0' o k (.c B) (some .y)` iff
the individual valuation of `B` at `o`", so that both the old encoded
model and the merged one instantiate it; or copy the section with
`gJ0N` (`J (.c B (.i o))`, `o` a representative).
(2) *`GroundEqModelN`, individual part.* Domain: representatives
`(b, none)` with `nf (.i b) = .i b` and the trees below `f_k(b)` with
`SkAliveN b k := nf (.i b) = .i b ∧ nf (f_k(b)) = f_k(b) ∧ ∃ x over
f_k(b), J x`; `f_i` of `(b, none)` is the element of `nf (f_i(b))`
(an individual or a Skolem term of `b`, `rep_nf_cases`/`owner_repH`);
roles between representatives from `J`; between `b` and its tree root
from the root's `y`-atoms; `ind_sat` from `km_geq_hyperNH` plus the
role atoms to tree roots (`role_rep` for locality instead of `KLocal`).
(3) Drop `NoIndK` (`km_eq_run_*`, `eq_route_*`, `km_composedXE_*`) with
the route order `glrO`, as in item (3) of the forty-third handover. The
run model never holds hypothesis clauses (`ksat` has `nopred`), so
`noBody (ksat K).1 = (ksat K).1` there; the state-level theorems are the
ones the dump checks test.
(3'') **Open: the run model does not offer labels to the ground context.**
The engine pushes a successor context's atoms about its predecessor
individual (`B(y)`, edge `(id, o)` in the ground context's
`predecessors`) into the ground context as hypotheses (`B(o) → B(o)`) and
returns the consequences by r-Pred; `GroundEqRun.StepK` has no such rule,
so `ksat` never holds hypothesis clauses and the run theorems
(`km_eq_run_*`) describe a procedure without this exchange. The state-level
theorems (`km_model_nH`, `km_geq_hyperNH`, `ground_startN`) already accept
such states; extending `StepK` with the offer (and `KInv` without
`nopred`, `kinv_run`, `kvalid_run`, `jinv_step` with the new case; the
readout through `noBody`) is the step that would let the run theorems
cover the 65 runs.
(4) Engine follow-ups of the forty-fourth handover (certificate tests
that decode packed terms run only through `cargo test`; stale
`Nominals.lean` mirror) still open.

**Handover for the next session (written at the end of the forty-fourth):
the joined model with merged individuals.** Item (1) of the forty-third
handover is done (above: the case exists, fixed by owner-major ids, and
`owner_rep` proves the property the joined model needs). Next, in order:
(1) *(done: `GroundEqNRankO`, above)* *A route order that is owner-major.* `gtrO` replaces `gtrN` on the
ground route (the engine's ids are now owner-major, so `gtrN` no longer
describes KM's term order): define `glrO` as `glrS` over `gtrO`
(`GroundEqNRank`: `codeS`, `glrS_ord`, `glrS_sym` are written for `gtrN`;
the proofs use only `IndLow`, injectivity and the bound `gtrN_lt`, so a
copy with `gtrO` and the bound `gtrO < |Ind| · (|F| + 1)` should go
through), with `EqPred.OrdOK`, `IndLow`, `SymMono`, `OwnerMajor`.
(2) *`GroundEqModelN`* as planned in item (2) of the forty-third handover,
with the domain restricted to representatives and the trees below
irreducible Skolem terms **of representatives** (`SkAliveN b k :=
nf (.i b) = .i b ∧ nf (f_k(b)) = f_k(b) ∧ ∃ q, J (…)`). Skolem terms of a
merged individual (`f1(o3)` of probe `p1c`) are not elements; dropping
them is safe because every guarded clause with a role atom in its body is
antitone in the successors, and the witnesses Hyper creates at `b` are
`nf (f_k(b))`, by `rep_nf_cases` an individual or a Skolem term of `b`.
`gelt` of a role atom `R(b, f_j(o))` with `o` merged into `b` and
`f_j(o)` irreducible then has no element: `roleJ` must be read only
between elements (`AliveA`), as in `GroundEqModel`. Locality from
`role_rep`; the run's `JInv` from `jinv_ksat`; `owner_rep` from
`OwnerMajor gtrO`.
(3) Drop `NoIndK` (`km_eq_run_*`, `eq_route_*`, `km_composedXE_*`) with
the route's order `glrO`, as in item (3) of the forty-third handover.
(3') Ground hypothesis clauses (see `rnd2/g265` above): 65 of 991 merge runs
have them, so even with (2) and (3) the route theorem must either keep a
hypothesis "the ground context received no hypothesis" or `model_n` must
accept such clauses; decide this before (3), since dropping `NoIndK` on
runs that still fail `KShapeN.nopred` gains nothing for them.
(4) Engine follow-ups not done: the certificate pipeline tests that
decode packed terms (`cb_live_state`, CLI certificate tests) ran only
through `cargo test`; Python tools that decode `comp_ind_bits` (none
found in `tools/`) and the stale mirror `Nominals.lean` (`compTerm`,
14-bit, already out of date before) were not touched.

**Handover for the next session (written at the end of the forty-third):
the joined model with merged individuals.** Tasks 2–4 of the
forty-second handover: the ground part of task 2 is done
(`model_n`, `km_model_n`, `km_geq_hyperN`, with the productive equations);
task 3 is not needed (the model works on KM's atoms). Next:
(1) *The Skolem-owner question.* Look for a KM run with
`nf (f_k(b)) = f_j(o)`, `o` merged into `b`, `j < k` (dump ctx 0 on the
forced `nominals` route; an at-most restriction at `b` whose qualification
holds at the successor of `o` and not at that of `b`, e.g. a disjunction
resolved differently because only the successor of `b` sees `b`'s facts).
If it exists, check the answer against HermiT. Fix candidates if needed:
(a) owner-major Skolem ids (`comp_term` packing `(o << fbits) + f`, and its
decoders in `cli.rs`, `cb_source.rs`): then the smallest term of a class
reachable from a representative `b` is owned by `b` (the owners of a class
are merged with `b` by `jinv_prod`, and `b` is the smallest of its merge
class), and the Lean side needs the condition "Skolem terms ordered by
owner first" on `tr` (realise it in a variant of `gtrN`); (b) offer an
individual's maximal atoms to the successors of every individual merged
into it. If no such run exists, the proof needs the case anyway (or the
order condition (a) as a hypothesis together with the engine change).
(2) *`GroundEqModelN`*: copy `GroundEqModel` with individuals as
representatives (`(b, none)` for `nf (.i b) = .i b`), `roleJ` and `conc`
from `J` on normal forms (`gIN`), the tree at a representative-owned
irreducible `f_k(b)` with a true atom started from `gJ0` read through
`valK` (`upE b k a` is over normal forms, so `SuppN` gives the Pred
premises; redo `GroundEqForest.prodK`, `prod_upE`, `ground_start` with
`valK`/`SuppN`), `y` at `f_k(b)` denoting `(b, none)`; locality from
`GroundEqNLoc.role_rep` (done) instead of `KLocal`, the run's `JInv` from
`jinv_ksat`.
(3) Drop `NoIndK` in `km_eq_run_*` (`GroundEqRole`), `eq_route_*`,
`km_composedXE_*` (`GroundEqRoute`): the run gives `KClosedC`
(`kclosed_of_fixed`), `KHypClosed` (`khyp_of_fixed`), `KShapeN`
(`kshape_of` minus `noind`), `JInv` (`jinv_ksat`); the route's order needs
`SymMono` (use `glrS` instead of `glrN` in the route's tune).

**Handover for the next session (written at the end of the fortieth).**
Items (1) and (2) of the thirty-ninth handover are done (above); item (3),
dropping `NoIndK` (merges between two individuals), is open. What breaks
when `nf (.i a) = .i b`:
(i) `GroundEqC`'s encoding stores an atom over a Skolem term with its
individual inside the predicate symbol (`out R a`, `inn R a`); Eq of `a ≈ b`
must change the symbol, which `EqPredC.stepC` cannot (its side condition
`NoRed` asks both the term and the canonical term to be irreducible, true
only for individuals while none is merged). Plan: let the model
construction rewrite the individual of a predicate symbol, either by a
second rewritable position (binary atoms in `EqPred`: the step for term `s`
copies every atom with `s` in either position from `nf s`) or by indexing
predicate symbols by normal forms (`cn q v` reading `q`'s individual through
`nf`; `CnOK` would then depend on `nf`, so `stepC` needs it as an invariant
of the construction, not of `cn` alone).
(ii) `KLocal` fails after a merge (Eq of `a ≈ b` into `R(a, f(a))` gives
`R(b, f(a))`); `GroundEqModel`'s trees below `f_k(a)` then need `y` to denote
`nf (.i a)` instead of `a` (`tden`, `gsucc_of`, `role_gelt`), and
`GroundEqRole.LInv2` should become "every Skolem term's individual end is
in the merge class of its owner".
(iii) `KShape.noind` goes; `GroundEqKM`/`GroundEqC` use it in two places
(`noind` at lines 292/471 of `GroundEqKM`, 603/769 of `GroundEqC`).
Order: (ii) first on the unencoded side (the invariant and the model), then
(i). The route theorems (`eq_route_*`, `km_composedXE_*`) then lose
`EqHyp.run`.

**Handover for the next session (written at the end of the thirty-ninth).**
Order: (1) router witnesses, (2) role assertions without the two
final-state hypotheses, (3) merges between two individuals.
(1) Start from the pattern of `ComposedXSC.lean` (a route condition on the
source `SrcX`, the route's encoding, one composed theorem for all routes)
and from `EqRust`/`FrontQ` for how an OWL source with at-most restrictions
is encoded into `OClauseE` and how the engine's successor run is an
`EqProc.SetupE`; the new route needs an encoding of the ABox into
`KSetup.A`, KM's ground order as `KSetup.lr` through `canonC` (calc.rs
`lteq` with the term-major rule of section 4.56), and `gstrat` from the
engine's per-`f` strategy. (2) Plan: widen `LInv` (`GroundEqRun`, section
`Loc`) so atoms may be role atoms between two individuals and equations may
be `f_k(o) ≈ o'` (Skolem term into an individual): guarded neighbours at `o`
are then some `f_k(o)` or an individual, Eq into an atom over `f_k(o)` keeps
the end `o` or produces an individual–individual atom, so `KLocal` still
follows; `noind` fails exactly when an equation between two individuals
appears (two individual neighbours under an at-most restriction), which is
item (3). The resulting theorem would keep only `noind` as hypothesis.
(3) As planned in step 5 of the H5 plan: re-encode atoms whose fixed
individual is rewritten (`GroundEqC.cnG` with individual normal forms) and
drop `KShape.noind`.

**What remains of H5 (updated at the end of the fortieth session).** (a)
done: router witnesses (`GroundEqRoute`, `km_composedXE_*`). (b) done:
`km_eq_run_entails_iff`, and with role assertions
`km_eq_run_noind_entails_iff`. (c) done: role assertions without `KLocal`
(`GroundEqRole`); only "no two individuals merged" (`NoIndK`) remains as a
hypothesis on KM's final state. (d) open: merges between two individuals;
the syntactic invariant is done (`GroundEqMerge.linv3_ksat`, forty-first
session), and for merges in non-unit clauses the justification invariant
(`GroundEqJust.jinv_ksat`, `jinv_prod`, forty-second session); the ground
model with merged individuals and Hyper at the individuals are done
(`GroundEqN.model_n`, `GroundEqNK.km_model_n`, `GroundEqNHyp.km_geq_hyperN`,
forty-third session; the encoding is no longer needed); Skolem terms of a
representative keep their owner in the normal form (`GroundEqNOwner.owner_rep`,
after the engine's owner-major Skolem ids, forty-fourth session); the joined
model (trees below Skolem terms of representatives) and dropping `NoIndK` are
open (see the forty-fifth-session handover above; ground clauses with hypotheses from other contexts are covered by `GroundEqNBody`, and the start nodes of the trees by `GroundEqForestN`). Also open: the route has no
RBox (H5 with transitivity or role chains is outside `GuardedE`).

**The plan for the rest of H5** (each a session-sized step):

1. (this step) the candidate model of the ground context with merging.
2. (done) Hyper at individuals and the full link to KM's state, one
   encoding per atom (`GroundEqC`: `geq_hyperC`, `km_geq_hyper`; route A
   above).
3. The forest below the irreducible Skolem terms: the ordinary contexts
   with equality (`EqGlobal`) at `f_k(o)` with `nf (f_k(o)) = f_k(o)`; a
   reducible `f_k(o)` is redirected to its normal form (as in
   `Redirect`, section 4.29). Done: `EqForest`, `GroundEqForest`,
   `EqLocalSat`, `GroundEqModel` (`km_eq_model`).
4. The interface: Pred atoms `y ≈ o` and the at-most restrictions of
   successor contexts that count their predecessor; `r-Pred` (section
   4.37) with equations. Covered by the step-3 construction (see above);
   non-vacuity `nv_y_merge`.
5. Rule soundness (Eq, Factor, Ineq in the ground context; `hyperE_valid`
   lifted), the engine's run, and the readout. Done at the procedure level
   (`GroundEqSound`, `GroundEqRun`: `km_eq_run_conc_consistent_iff`); open:
   router witnesses, class-assertion entailment, then individual merges
   (`hind` dropped: re-encode atoms whose fixed individual is rewritten).

### 4.57 The router declines number restrictions that no proved route takes (`CBAlg/ComposedXD.lean`, `NVComposedXD.lean`)

Forty-first session (2026-11-30). **The gap.** `routeXE` sends a source
with number restrictions to one of the four number-restriction routes
(`.atl`, `.atlS`, `.atlSC`, `.eq`) only when it has no nominals, negative
role assertions, `DifferentIndividuals` or `SameIndividual`, and, for a
restriction other than at-least, no RBox. Every other such source that
`ComposedI` sends to the ground run went to `.ground`, whose hypothesis
`GroundHyp` contains `noX : X = []`, so the composed theorems were silently
vacuous on them.

**What KM's Rust router does with them.** Probes
`tools/cb_differential/s41_probes/` (21 files; log
`/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s41/probes_g.log`,
harness `s41/probes.sh`, binary `km-s36-new`; each input run on the default
route, forced `nominals` (CB only) and forced `ht_full`, with worker
wrappers and `KM_TIMING` to see which engine answered): `n1`–`n5` nominals
with at-most or at-least restrictions (with and without ABox), `g1`–`g3`
negative role assertions, `d1`–`d4` `DifferentIndividuals`, `m1`–`m3`
`SameIndividual`, `r1`–`r6` role hierarchy or transitivity with at-most
restrictions or functionality; consistent and inconsistent ones, with
subsumptions that need the number restriction. `km profile` selects
`certified_nominals` for all 21: a portfolio whose fallback is the
nominal-aware CB engine. Who answered on the default route: the hypertableau
bridge on 19 (17 by "bridge-first accepted", `r2` and `r6` in the race
after the CB stack had started); **the CB engine (in process, nominal mode,
"in-process engine done (no race)") on `g1` and `r5`**, where the bridge
declines (both declare a functional role). **All 63 answers (21 inputs ×
default, `nominals`, `ht_full`) agree with HermiT 1.4**; the forced CB
route answers all 21 correctly. No engine bug, so no Rust change.

So the Rust router does send these inputs through the CB engine (always as
the fallback of the portfolio, and on `g1`, `r5` as the engine that
answers), and no Lean theorem covers that run. The Lean router therefore
declines them openly:

* `GapRoute`, **`gapRoute_iff`**: the declined sources are exactly the
  Self-free sources that `ComposedI` sends to the ground run with `X ≠ []`
  and nominals, negative role assertions, `DifferentIndividuals`,
  `SameIndividual`, or a restriction other than at-least together with an
  RBox.
* `routeXD` (decline first, then `routeXE`), `routeXD_decline`,
  `routeXD_xe`; **`routeXD_ground_noX`**: every source `routeXD` sends to
  `.ground` has `X = []`, so `GroundHyp.noX` is now met wherever it is
  asked.
* **`km_composedXD_entails`**, **`km_composedXD_consistent`**: the composed
  theorems for every source `routeXD` does not decline (published answer
  `False` on a declined source); `hG` is asked for only off the declined
  sources.
* Non-vacuity (`NVComposedXD`): `xg` (`xe` of section 4.56 with
  `DifferentIndividuals(a, a)`): **`nv_gap`**, **`nv_routeXD_decline`**;
  `xg0` (an ABox with a `DifferentIndividuals` axiom, no number
  restriction): **`nv_routeXD_ground`** (the hypothesis of
  `routeXD_ground_noX` is met); **`nv_composedXD`** (`km_composedXD_consistent`
  applies to `xe` with only the H5 route's hypotheses and publishes
  "consistent").

Axioms of all of these `[propext, Classical.choice, Quot.sound]`
(`s41/ax41.lean`). The root file compiles with the two new modules
(`s41/root.log`). Not checked: inputs with Self together with number
restrictions (`routeX` already declines Self with individuals), and
whether any input in the gap reaches the CB engine with a wrong answer at
larger sizes (the probes are hand-written and small).

### 4.58 Positive nominals with an ABox on the positive route (`CBAlg/ComposedXP.lean`, `NVComposedXP.lean`)

Forty-seventh session (2026-11-30), item (a) of section 0. **The gap.** A
source with a nominal of positive polarity and an ABox, without number
restrictions, Self, identity or negative assertions, went from `routeP` to
`.ground` (`PosRoute` asks for an empty ABox), and `GroundHyp.src`
(`SrcNegS`, every nominal negative) fails on it: the composed theorems were
silently vacuous there (52 of the 1,708 admitted corpus inputs; 66 probe
files). `routeXD_of_posA` states it: every such source reaches `.ground`
with `SrcNegS` false.

**The reduction.** An assertion is a nominal axiom: `C(a)` is `{a} ⊑ C` and
`r(a, b)` is `{a} ⊑ ∃r.{b}` (`abAx`). `toPos` writes the ABox that way and
makes every individual a nominal (`S := univ`), which is a `PosRoute`
source (`posRoute_toPos`). The nominal names of individuals that were not
nominals must be fresh (`OutS`, `AxFree`, `GFree`: they occur in no axiom
and no asserted concept; KM's `__nom__` names are), and `nom` injective.
Then **`smodelPS_of_fmodelX`** (a model of the source, with the fresh names
reinterpreted as singletons by `extI`, is a model of `toPos`) and
**`fmodelX_of_smodelPS`** (the converse, with the same interpretation) give
**`fentailsX_posA`** (`A ⊑ B` for `A`, `B` not fresh nominal names) and
**`fconsistentX_posA`**.

**The router.** `PosAOK` (the conditions above, `¬ SrcNegS` so that no
source the ground route covers moves), `routeXP` (`.posA` first, then
`routeXD`), `kmEntailsXP`, `kmConsistentXP` (the positive route's readout,
as for `.pos`), **`km_composedXP_entails`**, **`km_composedXP_consistent`**:
`km_composedXD_*` off the new route, where `hG` is now asked for only off
`.posA`; on `.posA` the positive route's hypotheses for `toPos s`
(`PosHyp`, `PosQHyp`, `hPAs`, `hPAc`: the run conditions `PosRunOK` and the
readout conditions, exactly as on `.pos`). So these inputs are now covered
under run conditions, like the other positive-nominal inputs (row (f) of
section 0); KM's ground run puts `C(a)` into the ground context directly,
where the nominal form derives it by one Hyper step from `→ {a}(a)`; that
the engine's run on the source meets `PosRunOK` for `toPos` is part of the
refinement owned by `goal/cb-refine`, as for `.pos`.

Non-vacuity (`NVComposedXP`): `A ⊑ {o}`, `∃r.⊤ ⊑ C`, `B(o)`, `r(o, a)`:
`hok` (`PosAOK`), `nv_old_route` (before: `.ground` with `SrcNegS` false),
`nv_routeXP`, `nv_entails` (`A ⊑ B` and `A ⊑ C`, each needing an
assertion), `nv_fentails_posA`, `nv_fconsistent_posA` (the reduction's
hypotheses are met). The run witnesses of the positive route itself are
those of sections 4.38–4.39 (`NVFrontPos`, `NVPosSrc`). Axioms: all
`[propext, Classical.choice, Quot.sound]` or fewer (`cb-algorithm-scratch/
s47/ax47.lean`, `logs/ax47.log`).

Probes `tools/cb_differential/s47_probes/p1`–`p4` (a nominal on the right
with class and role assertions, `hasValue` with an asserted filler, a
two-element enumeration against complement assertions, an inconsistent
`{o}` with `∀r.⊥` at `o`): default (`ht_bridge` answers) and forced
`nominals` (the CB engine answers) agree with HermiT 1.4 on all four (log
`s47/logs/probes_pa.log`, binary `km-s45`). No engine change.

### 4.59 Complex class assertions without number restrictions (`CBAlg/ComposedXC.lean`, `NVComposedXC.lean`)

Forty-seventh session, item (c) of section 0. **The gap.** An ABox with a
class assertion of a complex concept, without number restrictions,
nominals, Self, identity or negative assertions, went to `.ground`, whose
`GroundHyp.ab` (`AtomicAB`) it fails (27 corpus inputs, 22 probe files;
`routeXP_of_gc`). The route `.atlSC` of section 4.55 did not take it only
because `AtlSCOK` asks for `X ≠ []` and a non-empty RBox; its run theorems
`km_atlSC_abox_run_*` ask only `AtLeastOnly X`, true for `X = []`. So
`s37_probes/k1` (complex assertions with `Trans(t)`, no number
restriction), used as the witness of section 4.55, was in fact not on that
route.

**The route.** `GcOK`, `GcRoute` (the ground run's sources with complex
class assertions and none of the above), `routeXC` (`.gc` first, then
`routeXP`), `fentailsX_gc`, `fconsistentX_gc`, **`km_composedXC_entails`**,
**`km_composedXC_consistent`**: KM's ground run with the asserted
concepts' definers (`runSC`, the run of `.atlSC`) decides them under
`AtlSCHyp`; every inherited hypothesis is now asked for only off `.gc`.
Non-vacuity (`ComposedXC.NV`): the source of `AtLeastSRIC.NV` without its
at-least restriction (`Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`, `t(a, b)`,
`(∃t.C)(b)`, `(¬D)(a)`): `nv_gcRoute`, `nv_old_route`, `nv_atlSCHyp0` (all
hypotheses of the route, any interning and strict order), `nv_gc_incons`,
`nv_gc_bot` (KM's run holds the empty clause), `nv_composedXC` (the
composed theorem applies with the new route's hypothesis only and says
"inconsistent"). Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s47/ax47b.lean`). Probes: the eight `s37_probes` without number
restrictions (`k1`–`k5`, `k7`, `k9`, `k10`) agree with HermiT on the
default and forced `nominals` routes (`s47/logs/probes_gc.log`). Still
open: complex class assertions together with nominals, identity or
negative assertions (the ground route keeps `AtomicAB`), and with Self and
an RBox (`.selfR` keeps `AtomicAB`; 3 corpus inputs).

### 4.60 Data that never forces a value (`DataInert.lean`)

Forty-seventh session, first step of item (g) of section 0. Data is the
largest open row (437 corpus inputs), and none of them is covered because
the two-sorted data language (`TwoSortedDL`) has no translation to the
router's source language `SrcX`. This step removes data from 115 of them.
An ontology is *inert* (`InertAx`) when no axiom can force a data value: no
data assertion, `∃u.R`, `hasValue` or `≥ n u.R` with `n ≥ 1` only at
negative polarity, `∀u.R` and `≤ n u.R` only at positive polarity (data
domains, ranges, sub-properties, functionality, disjointness and negative
data assertions are inert). `erase` replaces each data construct by its
value under empty data roles and `eraseO` drops the data-property axioms.

* **`eval_erase_mono`**: in every interpretation an inert concept implies
  its erasure at positive polarity and is implied by it at negative
  polarity; **`models_erase`**: every model of `O` is a model of
  `eraseO O`.
* **`eval_empty_erase`**: with empty data roles (`empty`) a concept and its
  erasure agree; **`models_of_erase`**: emptying the data roles of a model
  of `eraseO O` gives a model of `O` (object part and data labels kept, so
  real models stay real).
* **`real_subsumption_iff`**, **`real_consistent_iff`** (real models, the
  OWL semantics), **`clause_subsumption_iff`**, **`clause_consistent_iff`**
  (all two-sorted interpretations, so KM's clause models with abstract data
  nodes): `O` and `eraseO O` have the same class subsumptions between class
  names and the same consistency.
* Non-vacuity: `NV.nv_inert`, `NV.nv_entails` (`A ⊑ ∀u.R`, `∃u.⊤ ⊑ B`,
  `(∃u.⊤) ⊔ A ⊑ C` entails `A ⊑ C` over real models, read off the erased
  ontology), `NV.nv_not_inert` (`A ⊑ ∃u.⊤` is not inert, and its erasure
  would be wrong).

Axioms `[propext, Quot.sound]` or fewer (`s47/ax47c.lean`). The syntactic
test of the corpus scan (`tools/cb_differential/s47_coverage/polscan.py`,
`dforce`) is this condition. **Not done**: the inputs are not yet covered,
because the erased ontology is a data-free `TwoSortedDL` ontology and the
router speaks about `SrcX`; the missing piece for all 437 data inputs is a
translation of `TwoSortedDL` (with KM's `__dt__` abstraction: data roles as
roles, data concepts as class names, the datatype clauses of
`datatypes.rs`) into `SrcX`, with the clause-model reading of
`DataValueSingletonElision`/`DataSingLocal` for the 322 inputs that force
values. For the inert inputs that translation is the data-free one, and KM
itself does not erase: its run on the `__dt__` abstraction is covered by
`clause_subsumption_iff` once the abstraction is an `SrcX` source (the
abstraction's data roles are then ordinary roles that are never forced
either).

### 4.61 Inert data in KM's abstraction (`CBAlg/DataInertX.lean`)

Forty-seventh session, second part (coordinator: data first). **What KM
does with data** (read from `frontend/datatypes.rs`, `frontend/sorts.rs`,
and the clause dump of `s47_probes/d1` with `km ofn`): it does not erase
data. A data property becomes an ordinary role (`u(x, y)`, Skolem
successors `f(x)` for `∃u`), a datatype or literal a class name
(`__dt__integer`, `__dt__val__"1"^^xsd:integer`), functionality the usual
`u(x, y₀) ∧ u(x, y₁) → y₀ ≈ y₁`, a sub-data-property a role inclusion, and
the datatype map clauses among those names (membership `val → D`, clash
`D ∧ E → ⊥`, finite cover `D → ⋁ vals`), each with a datatype name in its
body. The value singleton `v(y₁) ∧ v(y₂) → y₁ ≈ y₂` appears only when values
are forced apart (section 4.51; never for an inert input without
`DisjointDataProperties`). **Sorts**: only the *nominal* clause set (inputs
with individuals or nominals) gets the two-sorted encoding of `sorts.rs`
(a marker `D` for the data domain, `⊤ ⊑ C` relativised to `¬D ⊑ C`, sort
clauses for definers, partly released again by `orchestrate/inert_sorts.rs`);
the TBox routes run the unsorted abstraction.

**The theorem.** The unsorted abstraction is an `SrcX` source `s` with data
roles `U` and datatype names `Dn`. `InertOK U Dn nom s`: every class axiom
is inert (`Inert`: `∃u` only at negative, `∀u` only at positive polarity,
datatype names only at negative polarity) or has a body whose erasure is
empty (`Kill`: the datatype clauses); number restrictions on data roles are
at-most, functionality or left-hand at-least with `n ≥ 1`, the others
mention no data (`XOK`); role inclusions into a data role come from data
roles; no data role in chains, role assertions or Self axioms; no nominal
name is a datatype name. `eraseS` erases the concepts (`gerase`), drops the
data-role inclusions and number restrictions.

* **`gext_erase_mono`**, **`gext_empty_erase`**, `gext_kill`, `ext_empty`,
  `gholds_empty`, `selfHolds_empty`.
* **`fmodelX_erase`** (a model of `s` is one of `eraseS s`),
  **`fmodelX_of_erase`** (`emptyU`: a model of `eraseS s` with the data
  roles and datatype names emptied is one of `s`).
* **`fentailsX_erase_iff`** (class names that are not datatype names),
  **`fconsistentX_erase_iff`**.
* Non-vacuity `NV`: KM's abstraction of `d1` (domain, range, functionality,
  `∀u.string`, a clash and a membership clause, a negative `hasValue` in a
  union) is `InertOK` and `A ⊑ C` is read off its erasure.

Axioms `[propext, Classical.choice, Quot.sound]` (`s47/ax47d.lean`).

**The chain for an inert input without individuals**: its OWL answers are
those of the data-free ontology (`DataInert.real_subsumption_iff`, section
4.60); the data-free ontology's `SrcX` model is `eraseS s`; `s` has the
answers of `eraseS s` (this section); KM publishes the router's answer on
`s` (the `.tbox`/`.self` routes; `s` is TBox-only, with number restrictions
when the input has data functionality or cardinalities). The two
identifications (KM's clause stream is `Front.tr` of `s`; `eraseS s` is the
`SrcX` reading of the data-free ontology) are by reading the code, as for
every other route. This covers 42 corpus inputs (20 inert, 20 inert with
number restrictions, 2 with Self; none has `DisjointDataProperties` or
keys). **Not covered**: the 73 inert inputs with individuals, whose clause
set gets the sort encoding (the theorem would need the sort marker `D`,
which occurs positively in `¬D ⊑ C`, so the erasure argument does not
apply as is; `sorts.rs` and `docs/NOMINALS-CB.md` section 6 argue the
encoding exact), and the 322 inputs that force data values. Probes `d1`–`d3`
(`s47_probes`, `d2` not inert) agree with HermiT on the default route and
on `cb_plain1` (`s47/logs/probes_d.log`).

### 4.62 Inert data with individuals: KM's sort encoding (`CBAlg/DataSortX.lean`)

Forty-eighth session, item (g) of section 0, first step. **What KM does**
(clause dump of `s48_probes/e1` with `KM_NOMINALS=1 km ofn`,
`s48/logs/e1_clauses.txt`; `frontend/sorts.rs`): with individuals the
nominal clause set gets the marker `D` (`__data__`): `A ∧ D → ⊥` for every
object-sorted name and definer, `R → D` for every data range,
`D(x) ∧ r(x,y) → ⊥` and `D(y) ∧ r(x,y) → ⊥` for an object role,
`D(x) ∧ u(x,y) → ⊥` and `u(x,y) → D(y)` for a data role, and a fact
`⊤ ⊑ C` (also one written through the polymorphic `⊤` definer) becomes
`→ C(x) ∨ D(x)`. Individuals not otherwise pinned get `→ O(a)`,
`O ∧ D → ⊥` (`__object__`). The nominal CB input then releases inert
object sorts and eliminates universal definers
(`orchestrate::nominal_cb_clause_input`); that step has its own Lean
certificate (`WireNominalCBInput.check_consistent`, `check_entails`) and is
not repeated here.

**The relation.** `SortedOf Dm Om U Dn nom s s'`: every axiom of the
unsorted abstraction `s` is in `s'` as it is or relativized
(`relax`: `C ⊑ E ⊔ Dm`), every other axiom of `s'` is a sort axiom by
shape (`SortAx`: head `¬Dm`; a body that is empty once `Dm`, the datatype
names and the data roles are; or `⊤ ⊑ ∀u._` on a data role), the domain
and range sort axioms of every object role are there, every individual is
pinned (`Pinned`: a class assertion with a sort axiom, a role assertion, its
nominal proxy), `s` is inert for the datatype names together with `Dm`
(`InertOK U (DnD Dm Dn)`), and `Om` is fresh in `s`.

* **`fmodelX_sorted`**: from a model of `s`, emptying the data roles, the
  datatype names and `Dm` and filling `Om`, a model of `s'`
  (`DataInertX.fmodelX_erase`, `fmodelX_of_erase`, and `fmodelX_set` for the
  fresh `Om`).
* **`fmodelX_restrict`**: the `¬Dm` elements of a model of `s'`
  (`resI`, a subtype) form a model of `eraseS s`; object roles stay inside
  by the domain and range sort axioms (`closed_of`), individuals by
  `pinned_obj`; then `fmodelX_of_erase` gives a model of `s`.
* **`fentailsX_sorted_iff`** (object class names with KM's `A ∧ D → ⊥`),
  **`fconsistentX_sorted_iff`** (with an individual),
  `fentailsX_sorted_erase_iff`, `fconsistentX_sorted_erase_iff` (straight to
  the data-free source).
* Non-vacuity `NV`: KM's sorted clause set of `e1` (data domain, range,
  `∀u.string`, a negative `hasValue` in a union, the relativized `⊤ ⊑ E`,
  the definers' sort clauses, `A(a)`, `r(a, b)`) is `SortedOf` its unsorted
  abstraction (`nv_sorted`), `A ⊑ C` follows (`nv_entails`), and the sorted
  set is consistent (`nv_consistent`).

Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s48/ax48.lean`). **The chain** for an inert input with individuals: OWL
answers = answers of the data-free ontology (`DataInert`, section 4.60) =
answers of `eraseS s` = answers of `s'` (this section) = KM's published
answers (the router on `s'`). The router sees the sorted source: data
functionality is `Functional(u)` in `X`, `SubDataPropertyOf` an RBox
inclusion, the pins are atomic class assertions, so the route is decided by
the object features together with these. 40 of the 73 inert inputs with
individuals land on a covered route (`.ground` 37, `.eq` 2, positive
nominals 1), 35 on a declined one (table of section 0; the two inert ones
with Self and X were counted among the forcing inputs before). Shape check
on KM's actual clause sets (`s48_coverage/shape.py`, `s48/logs/shapes.log`):
in all 75 sorted clause sets every clause with `D` is a sort clause, a
`D`-relativized fact or `u(x,y) → D(y)`; no clause has `D` in its body and a
non-empty head, and no `O(a)` pin was needed. Two declined inputs
(ore_ont_16814, 11296) carry value singletons although inert; they are
declined anyway. **Empirical check**: the 40 newly covered inputs, KM's
CB-only nominal route (`--route nominals`) and the default route against
HermiT (`s48/corpus_run.sh`, `s48/logs/corpus40.log`, 600 s limits): on
the CB-only route 38 agree with HermiT and 2 (ore_ont_16286, 6682, 24 MB and
60 MB) are refused by KM (the engine worker exceeds its memory limit; no
answer is published); on the default route 38 agree and the same 2 answer
but were not compared (the comparison script's transitive closure does not
finish on 60,000 and 700,000 subsumptions).

### 4.63 Forced data without counting, against the real data domain (`CBAlg/DataRealX.lean`)

Forty-eighth session, item (g), second step. **What KM does with forced
data** (`s48_probes/e2`, `e5`, `KM_DATA_ASSERTION_AS_CLASS=1 KM_NOMINALS=1
km ofn`, `s48/logs/e5_clauses.txt`): a data assertion `u(a, "1")` is not in
the first frontend pass (it reports "not carried" and reruns with the
`DataHasValue` conversion), so it reaches the engine as the class assertion
`(∃u.{1})(a)` with a definer; a literal is the class name
`__dt__val__"1"^^xsd:integer`; the datatype map contributes membership
(`{1} → integer`), pairwise clashes (`{1} ∧ {2} → ⊥`, `integer ∧ string →
⊥`, value against datatype) and, for `DataOneOf` and finite datatypes,
covers. The sort encoding is that of section 4.62.

**The real semantics** (`FModelR`, `RealI`): interpretations over
`Obj ⊕ V` with `V` a fixed data domain and `dtI` the datatype map;
datatype names hold exactly on the values `dtI` gives, object names only on
objects, object roles between objects, data roles from objects to values;
every class axiom, number restriction, assertion and nominal is read over
objects only. This is the OWL 2 direct semantics of the abstraction source
(its identification with the input ontology is by reading, as for every
route).

**The theorem.** `SortedOfR` (the sorted relation of section 4.62 without
inertness: a kept axiom of `s` has a body false at every value, `ObjC`, or
is a datatype clause of the list `DT`; sort axioms `SortAxR` by shape;
data-role range `⊤ ⊑ ∀u.D`, datatype names `⊑ D`; `Dm` and `Om` fresh in
`s`), `ShapeOK` (no data role counted: none in number restrictions, chains,
role assertions or Self axioms; data role inclusions between data roles in
one direction; under a data role only data ranges, and their datatype names
at negative polarity in `Neg`), and two conditions on the datatype map:

* **`Realize`**: every label set that satisfies the datatype clauses `DT`
  has a value in `V` that carries all its labels and carries a name of
  `Neg` only if it is a label;
* **`DtSound`**: every value satisfies the datatype clauses.

Then

* **`fmodelX_of_real`**: a real model of `s` gives a model of `s'` (`Dm`
  the values, `Om` the objects, `fillR`).
* **`fmodelR_of_sorted`**: a model of `s'` gives a real model of `s`: the
  `¬Dm` elements are the objects, every `Dm` element is replaced by a value
  realizing its labels (`realizes_exists`, from `Realize`), and data-role
  edges go to those values (`realR`). Data nodes with the same value are
  merged, which is why no data role may be counted. `obj_mono`,
  `dat_mono`: concepts at objects keep their value at positive and their
  converse at negative polarity; datatype names at negative polarity need
  `Neg`.
* **`fentailsX_real_iff`**, **`fconsistentX_real_iff`**.
* Non-vacuity `NV`: KM's sorted clause set of `e5` (domain, range, a data
  assertion, `A ⊑ ∃u.{1}`, `∃u.integer ⊑ C`) with the datatype map
  `integer = ℤ`, `{1}`, `{2}` on `ℤ ⊕ Unit` and `Neg = {integer}`:
  `nv_sorted`, `nv_realize`, `nv_dtSound` (all hypotheses), `nv_entails_km`
  (`A ⊑ C` in KM's clause set) and `nv_entails_real` (`A ⊑ C` in the real
  semantics, read off KM's clause set).

Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s48/ax48b.lean`). **What is not proved**: `Realize` and `DtSound` for KM's
datatype map in general (only for the probe's integers). For the 20 corpus
inputs counted in section 0 the datatype names are the XSD types string,
integer, int, nonNegativeInteger, decimal, double, float, boolean,
dateTime, anyURI, language and `DataOneOf` ranges over string literals;
`Neg` is empty in 17 of them and consists of string literals in 3
(ore_ont_12182, 3892, 1430: `DataHasValue` on strings in class bodies),
where `Realize` needs a fresh string for a label set without literal,
which exists. Their clause sets have no equality between data nodes and no
`D` in a body with a head (`s48_coverage/dscan.py`, `s48/logs/dscan20.log`).
Not covered: forced data in TBox-only inputs (KM runs the unsorted
abstraction, where `⊤` axioms reach data nodes; the restriction argument
needs `D`), counted data roles (value singletons, data functionality and
cardinalities on `.eq`), and the sort clause of a head definer such as
`Q_2 ⊑ ∀u.integer` with `Q_2 ∧ D → ⊥`, which has no source-level
counterpart (it is sound because `Q_2` may be read as `∀u.integer ⊓ ¬D`
next to the relativized `Q_1 → Q_2 ∨ D`; this is a statement about the
definers of `Front.tr`, not proved here). Probes `e1`–`e5` agree with
HermiT on the default and the CB-only nominal route
(`s48/logs/probes_e.log`). **Empirical check** on the 20 corpus inputs
(`s48/logs/corpus20.log`, 600 s limits): on the CB-only route 17 agree with
HermiT, ore_ont_16853 is refused by KM (engine time limit), and HermiT fails
on ore_ont_1685 and 7607 (KM answers "consistent", unchecked); on the
default route 18 agree, the same two unchecked.

### 4.64 At-most restrictions with an RBox and an ABox (`CBAlg/GroundEqSRI.lean`, `ComposedXH.lean`, `NVComposedXH.lean`)

Forty-ninth session (2026-12-01), item (b) of section 0, the largest
declined group (118 corpus inputs: 21 object-only, 11 inert data, 86 forced
data; script `s49_coverage/g118.py`).

**What KM's Rust router does with them** (`km profile`, log
`s49/prof118.txt`): 104 go to `certified_nominals` (the hypertableau bridge
first, the CB engine in nominal mode as fallback), 14 to `production_all`
(two of them by the rule `abox_reduces_to_tbox`). Routes picked on the
default route for the 42 newly covered inputs run below: `ht_bridge` 14,
`production_all` 14 (the CB portfolio on the ABox-free reduction), `manual`
11, `certified_nominals`/`certified_card_nominals` 3; where the nominal
portfolio ran, the bridge answered first on all but 2. The forced CB route (`--route nominals`) runs the
CB engine on all of them; that is the run the theorems describe.

**The proof.** `GroundEqRoute.kmK_consistent_iff`, `kmK_entails_iff` (and
the merged-individual versions of `GroundEqRouteN`) prove KM's run with
equality for any guarded clause list with `IneqOK` and any facts between
individuals; `AtLeastSRI.sriqgA_consistent_iff`, `sriqgA_entails_iff`
already relate a source with an RBox of inclusions, chains and transitivity
(KM's marker families) and an ABox of class-name and role assertions to
KM's clauses `kmSG` with the facts `trAS`, for number restrictions of all
four kinds over simple roles. `GroundEqSRI` composes the two:

* `kmSG_ineq` (marker and definer clauses have no inequation; the
  cardinality clauses create both terms of each head inequation);
* `SRIHyp` (the hypotheses of `AtLeastSRI`'s model directions, with
  `CardSimpleG`: at-most restrictions and functionality over simple roles,
  which OWL 2 DL asks and both KM and HermiT enforce, probe
  `s49_probes/m4`);
* **`km_eqS_consistent_iff`**, **`km_eqS_entails_iff`** (run hypothesis
  `NoIndK` with role assertions) and **`km_eqS_consistent_iffN`**,
  **`km_eqS_entails_iffN`** (tune `TuneOKN`, KM's owner-major ranks; no run
  hypothesis): the source is consistent iff KM's saturated ground state has
  no empty clause; `A ⊑ B` iff the ground state or the query context of `A`
  has the empty clause, or the latter `→ B(x)`.

**Router** (`ComposedXH`): `EqSOK` (no Self, nominals, negative or identity
assertions; a number restriction other than at-least; a non-empty RBox;
class assertions of class names), `EqSRoute`, `routeXH` (`.eqS` first, then
`routeXC`); **`gap_of_eqS`** (these sources were declined);
**`km_composedXH_entails`**, **`km_composedXH_consistent`**: on `.eqS` the
readout above under `EqSHyp` (`SRIHyp`, `TuneOKN`), elsewhere the statement
of `km_composedXC_*` (hypothesis `hC`, which that theorem discharges under
its own hypotheses). Non-vacuity (`NVComposedXH`): the SRIQ probe of
section 4.53 with `D ⊑ ≤ 1 s.C`: `nv_routeXH`, `nv_gap`, `nv_eqSHyp`,
**`nv_eqS_entails`** (KM's run reports `A ⊑ D`, which needs the transitivity
of `t`), **`nv_composedXH`** (the composed theorem applies with only the
route's hypotheses and publishes `A ⊑ D`).

**Coverage** (`s49_coverage/c118.py`): of the 118, covered 37 (15
object-only, 11 inert data through section 4.62, 11 forced data through
section 4.63); 9 have complex class assertions (still declined); 72 force
data with a counted data role (data functionality, mostly with
`SubDataPropertyOf`): the router takes their sorted source now, `DataRealX`
excludes counted data roles, so they move from declined to open.

### 4.65 `DifferentIndividuals` with number restrictions (`CBAlg/GroundEqDiff.lean`, `ComposedXJ.lean`)

Forty-ninth session, item (b). Breakdown of number restrictions with
identity or negative assertions and no nominals (`s49_coverage/gid.py`):
object-only 3 (all `DifferentIndividuals`, two with an RBox); forced data
21, of which 2 have no counted data role (`DifferentIndividuals`, RBox) and
1 `SameIndividual` with an RBox; the others count a data role.

**What KM does** (`km ofn`, `s49_coverage/d0.ofn`):
`DifferentIndividuals(b, c)` becomes the ground clause `b ≈ c → ⊥`,
`SameIndividual(a, c)` the unit `→ a ≈ c`. When the run without the
`b ≈ c → ⊥` clauses has no positive equation with an individual on its
larger side (`GroundEqRole.NoIndK`), such a clause never takes part in an
inference (Eq rewrites only the larger side, a Skolem term, and nothing can
resolve its body equation), so KM's state is that run's state plus inert
clauses. This step is an argument about the engine, not a Lean theorem.

* `km_eq_model_inj`: the joined model of `GroundEqModel.km_eq_model` names
  the individuals injectively (`dI o = (o, none)`); `km_eq_run_inj`,
  `kmK_inj`, `eqS_inj_model`: the same through KM's run, `kmK` and
  interning, under `NoIndK`; `kmK_noind`, `noind_of_noRas`: without role
  assertions `NoIndK` holds (`linv_runK`).
* **`km_eqD_consistent_iff`**, **`km_eqD_entails_iff`**: with
  `DifferentIndividuals` pairs of distinct names, the source (any RBox,
  the empty one included) has the consistency and the subsumptions of the
  `.eqS` readout, under `NoIndK` (entailment: the disjoint union of the
  injective ABox model with a TBox countermodel keeps the naming
  injective, `sgEntails_of_diff`).
* Router (`ComposedXJ`): `EqDOK`, `EqDRoute`, `routeXJ` (`.eqD` first, then
  `routeXH`), **`gap_of_eqD`**, **`km_composedXJ_entails`**,
  **`km_composedXJ_consistent`** under `EqDHyp` (`SRIHyp`, `TuneOK`, and
  `NoIndK` when there are role assertions). Non-vacuity (`ComposedXJ.NV`):
  the probe of section 4.64 without role assertions and with
  `DifferentIndividuals(a, c)`: `nv_routeXJ`, `nv_gapD`, `nv_eqDHyp` (the
  run condition is discharged by `noind_of_noRas`), **`nv_composedXJ`**.

**Coverage**: 3 object-only and 2 forced-data corpus inputs, all with role
assertions, so covered *under the run condition* that KM's final ground
state merges no individuals (not derived from the engine). Not done:
`SameIndividual` with number restrictions (the renaming `RepOK` of the
other routes is not composed with `.eqS`; 1 forced input), negative role
assertions.

### 4.66 KM's datatype map for its XSD types (`CBAlg/XsdMap.lean`)

Forty-ninth session, item (g). `DataRealX` (section 4.63) takes `Realize`
and `DtSound` of the datatype map. **What KM emits** (`km ofn` with
`KM_DATA_ASSERTION_AS_CLASS=1 KM_NOMINALS=1` on ore_ont_11004): membership
(`"true"^^boolean ⊑ boolean`), the clash `N₁ ⊓ N₂ ⊑ ⊥` of every disjoint
pair of datatype names in use (types of different spaces, literals outside
a type, distinct literals), and covers of finite ranges (`boolean ⊑ true ⊔
false`, `DataOneOf` by its literals).

* `XV` (decimals as `ℚ`, doubles and floats as separate copies of `ℚ`,
  booleans, strings and URIs by codes in `ℕ`, date-times by `ℤ`), `XT`
  (`integer`, `int`, `nonNegativeInteger`, `decimal`, `double`, `float`,
  `boolean`, `string`, `language`, `anyURI`, `dateTime`), `dtT`, `XN`
  (type, literal, `DataOneOf`), `dtX`; `language` is any infinite set of
  string codes.
* **`helly_x`**: names that pairwise share a value, each `DataOneOf` with
  one of its literals among them, share a value avoiding any finite set of
  other string literals.
* **`realize_xsd`**: `Realize` for a source's datatype names mapped into
  `XN` by `φ`, when `DT` has a clash clause for every disjoint pair, a cover
  clause for every `DataOneOf`, `Neg` consists of string literals and `φ`
  is injective on the names. **`dtSound_xsd`**: `DtSound` when every clause
  of `DT` is a valid clash, inclusion or cover (`pt_clash`, `pt_incl`,
  `pt_cover`).
* Non-vacuity `XsdMap.NV`: KM's clauses for `boolean`, `int`, `string`,
  `true`, `false`, `"a"` (16 clauses, `Neg = {"a"}`): `nv_realize_xsd`,
  `nv_dtSound_xsd`.

**On the corpus** (`s49_coverage/dtcheck.py`, a Python mirror of `dtX`, run
on KM's clause output, log `s49/logs/dt33.log`): of the 33 covered inputs
with forced data, 30 meet every hypothesis of `realize_xsd` and
`dtSound_xsd` (13 have no datatype name at all, so `DT` is empty), and are
counted as covered without the datatype-map conditions. Three fail:
ore_ont_1430 (pattern-derived datatypes `aux__digit__…`), 10781 (one-literal
`DataOneOf` ranges without a cover clause; `helly_x` would need the
singleton read as its literal), 8362 (language-tagged literals, not in
`XV`). Limits: the identification of KM's clause output with `DT`, of the
names with `XN` and the `Neg` test (datatype names in a body with a data
role atom, as in section 4.63) is by the script, not by a Lean theorem.

**Empirical check** (`s49/corpus_run.sh` with the new `vs_hermit.py`, 300 s
limits, logs `s49/logs/corpus24.log`, `corpus_rest.log`): 42 newly
covered inputs (37 of `.eqS`, 5 of `.eqD`; all 42 rather than a sample):
on the default route all 42 agree with HermiT; on the CB-only route
(`--route nominals`) 37 agree, none disagrees, and 5 are refused by KM's
worker limits (time: ore_ont_3250, 11157, both small; memory: 13846, 9027,
4412, all over 50 MB).
Probes `s49_probes/m1`–`m5` (functional role reached through a sub-role
with an ABox, inconsistent and consistent; `DifferentIndividuals` against
two sub-role edges of a functional role; a qualified at-most merge through
a sub-role with `DifferentIndividuals`; `m4` puts `≤ 1 r` on a role with a
transitive sub-role, outside OWL 2 DL, and both KM and HermiT refuse it):
default and `nominals` agree with HermiT on m1, m2, m3, m5 (log
`s49/logs/probes_m.log`). No engine bug found; no engine change.

**`vs_hermit.py`** no longer builds the transitive closure of both
hierarchies (one join per round, quadratic in the closure): edges are kept
as hashed sets and an edge of one side missing on the other is checked by
reachability with ancestor sets memoised per strongly connected component.
On the 116 earlier result pairs of `s48` it gives the same verdict wherever
the old script finished; it now also finishes on ore_ont_16286 and 6682
(default route: SAME; 231,113 and 700,684 HermiT edges), where the old one
did not.

### 4.67 Counted data roles in the forced-data theorem (`CBAlg/DataRealX.lean`, generalized)

Fiftieth session (2026-12-01), task 1 (item (g) of section 0: 72 corpus
inputs on `.eqS` and 6 on `.eq` whose sorted source the router took, open
because `DataRealX` excluded counted data roles).

**What the corpus counts** (`s50/cscan.py`, a polarity walk over the
functional-syntax files, log `s50/cscan78.json`): in the 78 inputs every
data number restriction is `Functional(u)` (35), `≤ n u` at positive
polarity (44 with filler `rdfs:Literal`, 1 typed), `=1`/`≥1` at positive
polarity, or `≤ 0`/`≥ 0`; none has `≥ n u.F` with `n ≥ 2` at positive
polarity or `≤ n u.F` with `n ≥ 1` at negative polarity except
ore_ont_14379 (`=1 u.F` inside an equivalence: `≥ 2 u.F` at positive
polarity after normalisation). Collapsing data nodes onto values never
raises the number of *values* above the number of *nodes*, so at-most
restrictions (and at-least restrictions in bodies) survive the collapse;
an at-least restriction needs distinct values only from `n = 2` on.

**The change.** `XR` (the number restrictions `ShapeOK` admits) now takes,
next to object roles over data-free concepts, a data role `u` with
`Functional(u)`, `A ⊑ ≤ n u.F` and `≥ n u.F ⊑ A` with `F` a data range at
negative polarity (`DPolC`, the NNF form of `DPol`: its datatype names in
`Neg`), and `A ⊑ ≥ n u.F` with `n ≤ 1` and `F` at positive polarity.

* `datc_mono` (`dat_mono` for NNF fillers), **`als_dat_down`** (`n`
  distinct values along `u`, each in `F`, come from `n` distinct data nodes
  in `F`), **`als_dat_up`** (an at-least of at most one keeps its value);
  `fmodelX_of_real` (a value has no successor along `u`) and
  `fmodelR_of_sorted` (functionality: two values along `u` come from two
  nodes, which functionality in the clause model makes equal) take the new
  cases. `fentailsX_real_iff`, `fconsistentX_real_iff` keep their
  statements; only `XR` grew.
* Non-vacuity `DataRealX.NVC`: `Functional(u)`, `A ⊑ ≥ 1 u.{2}`,
  `A ⊑ ≤ 1 u`, `A(a)`, the data assertion `u(a, 1)`; `nv_sorted` (all
  hypotheses, the datatype map of `NV`), `nv_inconsistent_km` (KM's sorted
  source is inconsistent: the two nodes merge and `{1} ⊓ {2} ⊑ ⊥`),
  **`nv_inconsistent_real`** (so is the real semantics, read off KM's
  clauses).

Axioms `[propext, Classical.choice, Quot.sound]` or fewer (`s50/ax50.lean`).
**Coverage**: 77 of the 78 are covered (74 without conditions, 3 given the
datatype-map conditions, see section 4.70); ore_ont_14379 stays open
(needs distinct values for `≥ 2`, `realR` injective on the nodes under one
object: not done).

### 4.68 At-most restrictions, an RBox and complex class assertions (`CBAlg/GroundEqSRIC.lean`, `ComposedXK.lean`)

Fiftieth session, task 2 (the rest of the 118-input group of section 4.64:
9 with complex class assertions, declined).

**A correction found on the way.** A data assertion is the *complex* class
assertion `(∃u.{v})(a)` in KM's sorted source (section 4.63), and `.eqS`
(`EqSOK`) and `.eqD` (`EqDOK`) ask class assertions of class names. So the
forced-data inputs of sections 4.64 and 4.65 with data assertions (11 on
`.eqS`, 2 on `.eqD`) were counted covered although the Lean router
declined their sorted source. The routes of this section and of section
4.69 take them; the counts of section 0 are corrected.

* `GroundEqSRIC`: `kmSGA_ineq` (the definers of the asserted concepts carry
  no inequation), `SRIHypC` (the hypotheses of `AtLeastSRIC`'s model
  directions), **`km_eqSC_consistent_iffN`**, **`km_eqSC_entails_iffN`**:
  KM's run with equality on `kmSGA` (the clauses of `.eqS` plus the
  definers of the asserted concepts) and the facts, tune `TuneOKN`, no run
  hypothesis; the readout of `.eqS`.
* `ComposedXK`: `EqSCOK` (as `EqSOK`, with a complex class assertion),
  `routeXK` (`.eqSC` first, then `routeXJ`), **`gap_of_eqSC`**,
  `not_eqS_of_eqSC`, `not_eqD_of_eqSC`, **`km_composedXK_entails`**,
  **`km_composedXK_consistent`** (under `EqSCHyp`: `SRIHypC`, `TuneOKN`).
* Non-vacuity (`ComposedXK.NV`): the SRIQ probe with `D ⊑ ≤ 1 s.C`
  (`ComposedXH.NV`) and the complex ABox of `AtLeastSRIC.NV` (`t(a, b)`,
  `(∃t.C)(b)`, `(¬D)(a)`): `nv_routeXK`, `nv_gapK`, `nv_eqSCHyp`,
  `xk_incons`, **`nv_composedXK`** (the composed theorem applies with only
  the route's hypotheses and publishes "inconsistent"), `nv_eqSC_bot`
  (KM's run holds the empty clause).

Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s50/ax50b.lean`). **Coverage**: of the 9, 7 covered without conditions
(6 object-only, ore_ont_4775), ore_ont_15682 given the datatype-map
conditions (facets: `DataIntersectionOf` of `DatatypeRestriction`s), and
ore_ont_10109 open (an exact cardinality in an equivalence, as 14379).

### 4.69 `DifferentIndividuals`: KM's ground clauses never fire without merges; complex class assertions (`CBAlg/GroundEqDiffRun.lean`, `GroundEqDiffK.lean`, `GroundEqDiffC.lean`, `ComposedXM.lean`)

Fiftieth session, task 3. Section 4.65 read the `.eqD` answers off KM's run
*without* the ground clauses `a ≈ b → ⊥` of the `DifferentIndividuals`
pairs and argued outside Lean that these clauses never fire.

**The engine step, now proved.** `GroundEqDiffRun` models KM's run *with*
input ground clauses `Dc` (`roundKD`: KM's rules on the whole state, `Dc`
added; `runKD`, `ksatD`). `DcShape`: no head literal, every body literal an
equation `o ≈ t` with an individual `o` of the pairs.

* `stepK_D`, `stepL_D`, `gsuccK_D`: on a state without a head equation
  `o ≈ t'` for those individuals (`NoPosOn`), KM's rules read the same with
  or without `Dc`: every premise of Sup+, Factor, Sup-into-atoms, Hyper,
  Pred, the triggers and the Succ hypotheses needs a head literal, and the
  one rule with a body-equation premise, Sup-, needs a partner with the
  head equation `o ≈ t`.
* **`runKD_eq`**, **`ksatD_eq`** (round by round: the run without `Dc`
  plus clauses of `Dc`), **`ksatD_bot_iff`**, `ksatD_ctx`.
* `GroundEqDiffK`: `diffC` (KM's clause of each pair, oriented by the
  tune's term rank), **`km_eqDK_consistent_iff`**,
  **`km_eqDK_entails_iff`**: the `.eqD` answers read off KM's state *with*
  these clauses, under `NoIndK` of the run without them (the condition
  section 4.65 already took); non-vacuity `NVGroundEqDiffK` on the probe of
  `ComposedXJ.NV`.

**Complex class assertions.** `GroundEqDiffC` (`eqSC_inj_model`,
**`km_eqDC_consistent_iff`**, **`km_eqDC_entails_iff`** on `kmSGA` with the
`a ≈ b → ⊥` clauses, `TuneOKN`, `NoIndK`; `noind_of_noRasC`), `ComposedXM`
(`EqDCOK`, `routeXM` over `routeXK`, **`gap_of_eqDC`**,
**`km_composedXM_entails`**, **`km_composedXM_consistent`** under
`EqDCHyp`), non-vacuity (`ComposedXM.NV`: the complex ABox of
`ComposedXK.NV` without its role assertion and with
`DifferentIndividuals(a, b)`: `nv_routeXM`, `nv_gapM`, `nv_eqDCHyp`, the run
condition by `noind_of_noRasC`, **`nv_composedXM`**).

Axioms `[propext, Classical.choice, Quot.sound]` (`s50/ax50c.lean`,
`ax50e.lean`). **Not done**: dropping the run condition. With merged
individuals the `a ≈ b → ⊥` clause does fire (Sup- with `a ≈ t`), and the
merged model of `GroundEqModelN` satisfies only the body-free part of the
state; the next step is to run the invariants (`kinv_step`, `jinv_step`,
the closure lemmas of a fixed point) on `runKD` — a fixed point of
`roundKD` is one of `roundK`, so `kclosed_of_fixed` applies as it is — and
to state soundness for the models that keep the pairs apart (the step
lemmas of `GroundEqSound` quantify over all models of `O, A`).
`SameIndividual` and negative assertions with number restrictions were not
started (`SameIndividual` with number restrictions and no nominals: 10
forced inputs, 7 of them with a counted data role, 2 also with
`DifferentIndividuals`; no negative assertion without nominals in the
group, `s49_coverage/gid.py`). **Coverage**: with `.eqDC`, 9 more forced
inputs with `DifferentIndividuals` (8 with a counted data role, ore_ont_7789
with a complex class assertion) are covered under the run condition, and
the 2 of section 4.65 (6859, 11592) are now really on a route.

### 4.70 KM's linear-form datatype clauses (`CBAlg/DataRealXA.lean`, `XsdMap2.lean`)

Fiftieth session, task 4. Of the 50 forced-data inputs that failed the
clause-list check of section 4.66 (`dtcheck.py`), the reasons were (log
`s50/logs/feat_*.log`, script `s50/dtfeat.py`): KM's **linear form** for
large vocabularies (`datatypes.rs`, `linear_value_relation_clauses`; the
names `__dt__aux__digit__p__b` and `__dt__aux__profile__k`; 24 inputs; the
"pattern datatypes" of ore_ont_1430 in section 4.66 are these), literals
of other value spaces than strings at negative polarity (numbers, booleans,
date-times), language-tagged literals (9 inputs, ore_ont_8362 among them),
equivalent literal names (`"US"` and `"US"^^xsd:string`), `unsignedLong`,
`long`, `positiveInteger`, and one-literal `DataOneOf` ranges
(ore_ont_10781; with the new check they need no cover of their own).

**Normalization** (`DataRealXA`). In the linear form the helpers `H` are
implied by literals (`l ⊑ H`) and otherwise occur only in bodies
(`H ⊓ H' ⊑ ⊥`, `H ⊑ R`, `H ⊓ R ⊑ ⊥`, `H ⊑ D`); `Realize` is false for it (a
label set may hold `H` without a literal). `normI` reads each helper as the
union of the literals that imply it; `gext_pol` (helpers only at negative
polarity, `GPol`) and **`fmodel_norm`** (`AuxOK`: where helpers may occur
in the sorted source) make the normalized model a model of KM's sorted
source, agreeing on every other name; its label sets are helper-closed
(`auxClosed_norm`). So `Realize` is needed only for helper-closed label
sets (`RealizeA`): **`fentailsX_real_iffA`**, **`fconsistentX_real_iffA`**.
Non-vacuity `DataRealXA.NV` (`DataRealX.NV` with no helper:
`nv_auxOK`, `nv_entails_realA`).

**The map** (`XsdMap2`): values with language-tagged strings (`lstr`, in
no XSD type), types with `positiveInteger`, `long`, `unsignedLong`;
witnesses outside a finite set of values in each value space (`good`,
`wit`, `wit_avoid`, `wit_ok`; integers need fewer than 2³¹ − 2 names).
`Reach` (chains of inclusion clauses), `Excl` (a clash reached by chains
on both sides: the pairwise clash, the profile and the digit forms, the
star of equivalent literals). **`realize_xsd2`**: `RealizeA` when every
disjoint pair of non-helper names is `Excl`, every `DataOneOf` and
`boolean` name has a cover by literals, helpers are implied only by
literals of their extension, `Neg` consists of literals (any space), and
two names with one extension are joined by `Reach`. **`dtSound_xsd2`** as
`dtSound_xsd`. Non-vacuity `XsdMap2.NV`: KM's linear form for two string
literals (digits, a profile, `string`, `integer`) with both literals in
`Neg`: `nv_realize2`, `nv_dtSound2`.

Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s50/ax50d.lean`). **On the corpus** (`tools/cb_differential/s50_coverage/
dtcheck2.py`, the Python mirror of these hypotheses and of `AuxOK`, logs
`s50/logs/dt2_*.log`): of the 50, 45 pass, among them ore_ont_1430, 10781
and 8362 (the three of section 4.66); 5 fail: type names at negative
polarity (`string` in 4410, `boolean` in 2837; 8666, whose typed at-most
filler puts `boolean`, `dateTime`, `integer` in `Neg`), facets
(`DatatypeRestriction`: 14379, open anyway, and 15682). Limits as in
section 4.66: the identification of KM's clause output with `DT`, of the
names with `XN`, and the `Neg` test are by the script.

**Empirical check of the fiftieth session** (`s50/corpus_run.sh`, 300 s
limits, logs `s50/logs/corpus_[abcd].log`): all 93 newly covered corpus
inputs (77 with counted data roles, 8 of `.eqSC` with complex class
assertions, 8 of `.eqDC` with `DifferentIndividuals`, among them
ore_ont_2504, 25 MB; the 9th, 7789, too), not a sample. Default route: 89
agree with HermiT, none disagrees, 4 unchecked (HermiT times out on
ore_ont_15074 and 1194, rejects a malformed literal in 3545 and 13082).
CB-only route (`--route nominals`): 78 agree, none disagrees, 11 refused by
KM's worker limits (time: 15682, 12836, 4410, 7007, 1833, 16511, 4719,
2504; memory: 7610, 2901, 1931; 7610 and 2901 are under 0.5 MB), 4
unchecked as above. Probes `s50_probes/c1`–`c5` (functional data role
against a data assertion; at-most through a data sub-property; functional
data role with an RBox reading off `∀u.{1}`; `DifferentIndividuals` with a
data assertion, consistent, and with a merge into the pair, inconsistent):
default and `nominals` agree with HermiT (`s50/logs/probes_c.log`). The
datatype-map check of ore_ont_2504 (25 MB, pairwise form) did not finish in
this session; it is counted covered under the run condition, its map
unchecked. No engine change.

### 4.71 `DifferentIndividuals` with merged individuals; `SameIndividual` with number restrictions (`CBAlg/GroundEqDiffN.lean`, `ComposedXO.lean`)

Fifty-first session, tasks 2 and 3. Sections 4.65 and 4.69 read `.eqD` and
`.eqDC` off KM's run under the run condition that the final ground state
merges no individuals. Here the condition goes, by the merged model of
section 4.56, and the same argument covers KM's `SameIndividual` units.

**What KM does** (`km ofn`, `s51_probes/s1.ofn`):
`DifferentIndividuals(a, b)` is the ground clause `a ≈ b → ⊥` (section
4.65), `SameIndividual(a, b)` the ground unit `→ a ≈ b`; both enter the
ground context of the nominal CB engine beside the ABox. (The pre-merge of
`SameIndividual` pairs that the default route logs belongs to the
hypertableau bridge, `orchestrate/cb_to_ht.rs`, not to the CB engine.)

**The run with input clauses of equations between individuals**
(`GroundEqDiffN`; `GroundEqDiffRun.runKD`, `ksatD`: KM's rules on the whole
state, the input clauses `Dc` added every round).

* Soundness relative to `Dc`: `SatK` (a clause true in one
  interpretation); `supPK_satD`, `supNK_satD`, `factK_satD`,
  `supRK_satD`, `hypResK_satD`, `predK_satD` (pointwise versions of the
  rule soundness of `GroundEqSound`); `ValidKD` (true in every model of the
  ontology and the ABox in which `Dc` holds), `kvalid_stepD`,
  **`vinv_runKD`**.
* The invariants on the run with `Dc`: `shInv_runKD`, `kinv_runKD` (`Dc`
  oriented), `jinv_runKD` (head literals of `Dc` at the individual level),
  **`ksatD_fixed`** (termination), `fixK_of_fixD` (a fixed point of
  `roundKD` is one of `roundK`, so `kclosed_of_fixed`, `khyp_of_fixed`,
  `kforest_of_fixed` apply), `dc_sub_of_fixD`.
* **`km_eq_modelND`**: the joined model of `km_eq_modelN` also satisfies
  every clause of the state whose literals are all equations between
  individuals (in `valK nf J` an equation `a ≈ b` is true iff
  `nf a = nf b`, and an individual denotes its representative), so the
  `a ≈ b → ⊥` clauses keep the pairs apart and the units merge theirs.
* **`km_eqD_run_consistent_iffN`**: for input clauses of oriented
  equations between individuals (`EqShape`), the ontology, the ABox and
  `Dc` are consistent iff KM's saturated state with `Dc` has no empty
  clause. No hypothesis on the run. `kmKD_consistent_iffN`,
  `kmKD_entails_iff` (query contexts) for KM's setup.
* KM's clauses: `diffC` (section 4.69), `sameC` (`sameCl`: the unit
  oriented by the term rank), `dsC` (both), `diffC_ok`, `sameC_ok`,
  `dsC_ok`, `satK_diffC`, `satK_sameC`, `satK_dsC`, `satK_map`.
* The source: generic readouts `km_eqSG_consistent_iff`,
  `km_eqSG_entails_iff` (`.eqS`), `km_eqSCG_*` (`.eqSC`) for any such `Dc`
  read through a property of the naming; **`km_eqDN_consistent_iff`**,
  **`km_eqDN_entails_iff`**, **`km_eqDCN_*`** (`DifferentIndividuals`),
  **`km_eqSmN_*`**, **`km_eqSmCN_*`** (`SameIndividual` and
  `DifferentIndividuals`, `DSP`), all under `SRIHyp`/`SRIHypC` and
  `TuneOKN` only.

**Router** (`ComposedXO`): `routeXO` sends `EqDRoute` to `.eqD`, `EqDCRoute`
to `.eqDC`, `EqSmOK` (number restrictions, `SameIndividual` of distinct
names, class assertions of class names, no Self, nominals or negative
assertions) to `.eqSm`, `EqSmCOK` (the same with a complex class assertion)
to `.eqSmC`, everything else to `routeXM`. `.eqD` is now read off KM's run
*with* the `a ≈ b → ⊥` clauses (`routeXJ` read the run without them).
**`km_composedXO_entails`**, **`km_composedXO_consistent`** under `EqDHypN`,
`EqDCHypN` (`SRIHyp`/`SRIHypC` and `TuneOKN`; no `run` field). Non-vacuity
(`ComposedXO.NV`): `xjr`, the probe of section 4.64 **with its role
assertion** and `DifferentIndividuals(a, c)` (the case the run condition was
about; `nv_routeXOr`, `nv_eqDHypNr`, **`nv_composedXOr`**); `xm` of section
4.69 (**`nv_composedXOm`**); `xs`, the same probe with
`SameIndividual(a, c)` (`nv_eqSmOK`, `nv_routeXOs`, **`nv_composedXOs`**).
Axioms `[propext, Classical.choice, Quot.sound]` (`s51/ax51.lean`).

**Coverage.** The 14 inputs of `.eqD`/`.eqDC` (3 object-only, 11 forced
data) are covered without the run condition. The 10 forced-data inputs with
`SameIndividual`, number restrictions and no nominals (ore_ont_15871, 4609,
15680, 7818, 16371, 7517, 13483, 10321; with `DifferentIndividuals` too:
5774, 14981) are covered on `.eqSmC` (their data assertions are complex
class assertions of the sorted source; `DataRealX` carries `sames` through,
section 4.67); their datatype maps pass `dtcheck2.py` and their counting
shapes `cscan.py` (`s51/dt_sm10.txt`, `cscan_sm10.json`). Not done:
`SameIndividual` or `DifferentIndividuals` with nominals (131 declined
inputs, H5 with TBox nominals), negative role assertions with number
restrictions (1 input, with nominals).

**Empirical check** (`s51/corpus_run.sh`, 300 s limits, log
`s51/corpus24.log`): all 24 inputs whose coverage changed (the 10
`SameIndividual` inputs and the 14 `DifferentIndividuals` inputs that were
conditional), not a sample. Default route: 24 agree with HermiT, none
disagrees (ore_ont_15871 inconsistent, the rest consistent). CB-only route
(`--route nominals`): 17 agree, none disagrees, 7 refused by KM's worker
limits (time: 3250, 7517, 4719, 4609, 15680, 2504; memory: 1931; the same
kind as section 4.70's refusals; ore_ont_7517, 40 KB, also times out with
its `SameIndividual` assertions removed, so the units are not the cause). Probes `s51_probes/s1`–`s3`
(`SameIndividual` with an at-most restriction over a sub-property;
`SameIndividual` merging an at-most into a `DifferentIndividuals` pair,
inconsistent; `SameIndividual` merging two functional-role sources): default
and `nominals` agree with HermiT. No engine change.

### 4.72 Positive nominals with at-most restrictions: what KM's CB engine does; forced data without individuals (`CBAlg/DataTBoxX.lean`)

Fifty-second session. Task 1 (positive nominals with number restrictions,
the 204 declined inputs) was examined and probed but not proved; task 2
(forced data without individuals, 31 open inputs) is proved for 26.

**What KM's CB engine does with nominals and at-most restrictions**
(`engine.rs`, `build_hyper_resolvent`, `nom_terms`, `nom_terms_covered`;
`docs/NOMINALS-CB.md`). The nominal route runs the calculus of Tena Cucala,
Cuenca Grau and Horrocks (IJCAI 2018): `{o}` is the class `__nom__o` with
`→ __nom__o(o)` and `__nom__o(x) → x ≈ o`; an at-most restriction is the
clause `A(y₀) ∧ … ∧ r⁻(x, yᵢ) ∧ … → ⋁ yᵢ ≈ yⱼ`. When Hyper matches such a
clause in the ground context with `x` an individual and an anonymous
predecessor `y` (the NN case), the Nom rule replaces the equalities by
`⋁ y ≈ o'ₖ` over fresh additional nominals. KM's deviations from the paper:
the disjunction has `K + K''` members (the bound `nom_cover` proves), and the
additional nominals are allocated in one block per exact firing (key: the
ontology clause, the side clause, the selected premises and the
substitution), shared when an earlier firing in the context covers the body
and residual head (`NomCover`); the paper indexes them by nominal labels, so
the same nominal and role always reuse the same ones. `KM_NOM_BUDGET`
(default 4,096) bounds the total; a block that does not fit marks the run
truncated and nothing is published.

**Probes** (`tools/cb_differential/s52_probes/nn1`–`nn11`, `min/m1`–`m5`;
script `s52_coverage/run.sh`; HermiT 1.4 against the default route and the
CB-only route `--route nominals`): `nn1` (`A ⊑ ∃r.{o}`,
`{o} ⊑ ≤ 1 r⁻.A`, `⊤ ⊑ ∃u.(A ⊓ B1)`: `A ⊑ B1`), `nn3` (three pairwise
disjoint `A`-successors under `≤ 2`: `D` unsatisfiable), `nn4` (a functional
inverse into `o` merges two `s`-successors: `C ⊓ D ⊑ ∃s.(B1 ⊓ B2)`), `nn5`,
`nn6` (`hasValue` with `≤ 1 r⁻`, and `InverseFunctional(r)`, with an
asserted witness: `A ⊑ B1`), `nn7` (an anonymous element merged into an
asserted individual: `B ⊑ C`), `nn8` (`≤ 2` and `≥ 3` at `o`:
inconsistent), `nn9` (three forced disjoint `A`-elements under `≤ 2`:
inconsistent), `nn10` (three different asserted `A`-individuals under
`≤ 2`: inconsistent), `nn11` (the unique `A`-element is asserted `B2`:
`C` unsatisfiable): **both routes agree with HermiT on all ten**. `nn2`
(`≤ 2` with two forced disjoint `A`-elements, consistent, `A ⊑ B1 ⊔ B2`):
the default route agrees with HermiT (the hypertableau worker answers);
**the CB-only route does not finish**. Reduced to three axioms
(`min/m3`: `A ⊑ ∃r.{o}`, `{o} ⊑ ≤ 2 r⁻.A`, `⊤ ⊑ ∃u.(A ⊓ B1)`) it runs
900 s without reaching a fixpoint (single thread; log `s52/min/m3long.err`):
the ground context's work-off set grows steadily (31,290 clauses and 40,228
waiting after 40,000 iterations), almost all of it the Eq rule between
disjunctions of equalities among `x`, `o`, the two additional nominals and
the Skolem terms `f(x)`, `f(o)`, `f(oₖ')` (`T → f₂(x) ≈ o₁' ∨ f₂(o) ≈ o₂' ∨
u(o, o₂') ∨ …`). The clause dump at iteration 8,000 holds two additional nominals only,
and `KM_NOM_BUDGET=4` gives no budget warning in 30 s, so this is the equality
blow-up of the calculus on a disjunctive merge, not an unbounded supply of
fresh nominals. With `≤ 1` (`nn1`) the CB route answers at once. **No wrong
answer; the CB-only route does not answer `≤ n` with `n ≥ 2` into a nominal
with forced predecessors.** No engine change (the remedy is a different
treatment of the Nom disjunctions, not a local fix).

**The corpus inputs.** Of the 193 declined inputs with positive nominals and
an object at-most restriction (`s52_coverage/nnrisk.py`, `nnrisk193.txt`;
syntactic, over the role hierarchy with inverses), **99 have no at-most
restriction that can count edges from anonymous elements into a nominal**
(no role `S` with a positive nominal filler, or with any role when a
positive `ObjectOneOf` is not a role filler, has `S⁻` below a role with an
at-most, functional or inverse-functional restriction), so the Nom rule never
fires on them; 94 have that risk (90 because a positive `ObjectOneOf` occurs
outside a role filler, which this test reads as "every role"). The 99 are
the next target: they need the merged model of section 4.56 with
tree elements that point into individuals (the positive route's labels,
section 4.38), and merges of Skolem terms of tree elements into individuals,
but not Nom. The 13 inputs with positive nominals and only at-least or data
at-most restrictions (`sub13.py`) are among the other declined inputs. A
CB-only run (`kmrun.sh`, 180 s, 12 GB, `km43.log`) of the 43 object-only
declined inputs with positive nominals and number restrictions, first 24
done when this was written: 8 answered (all consistent), 11 time-outs, 5
refused by the engine's own limit (exit 4, "did not reach its complete
fixpoint"); HermiT 1.4 itself needs more than 180 s on most of them, and on
the one compared (ore_ont_11005) the answers agree.

**Forced data without individuals** (`DataTBoxX`). On an input without
individuals KM runs the unsorted abstraction `s` (section 4.61): `⊤` ranges
over data nodes too. Section 4.63 related KM's *sorted* source to the real
semantics; here `s` itself is.

* `TBoxR Dm U Dn Neg DT s`: no individuals (assertions, nominals,
  identities); `ShapeOK` of section 4.63 (counting and polarity, read with a
  class name `Dm` that does not occur in `s`); every class axiom
  **object-pure** (`OP`: datatype names only in the filler of a forward
  data role) or a **datatype clause** (`DOnly`: role-free, datatype names
  only); the datatype clauses are `DT`, each false-bodied at a point without
  labels (`dt0`).
* **`fmodelX_copy`**: a real model gives a model of `s` on
  `Obj × Option V`: `(x, none)` the objects, for each value `v` a whole copy
  `(·, some v)` of the object part, and `(e₀, some v)` the data node of `v`.
  The data node carries the object labels of `e₀` and the datatype names of
  `v`, and its roles are those of the copy of `e₀`, so the class axioms hold
  there as at `e₀` (inverse roles and counting included: the copy is
  disjoint from the original), the datatype clauses by `DtSound`, and
  elsewhere by `dt0`. (`copy_op`, `copy_cfree`, `copy_als_ob`,
  `copy_als_dat`, `copy_sk_ob`.)
* **`fmodelR_split`**: a model `M` of `s` gives a real model: `splitI`
  puts every element on the left as an object and again on the right as a
  data node with its datatype names (`split_msorts`: the sort conditions
  `MSorts` of section 4.63), and `realR` of section 4.63 replaces each data
  node by a value realizing its labels (`realizes_split` from `Realize`).
  (`split_op`, `split_cfree`, `split_als_ob`, `split_als_dat`, `split_rb`.)
* **`fentailsX_tbox_real_iff`** (object class names) and
  **`fconsistentX_tbox_real_iff`**: `FEntailsX nom s A B ↔ FEntailsR … s A B`
  and the same for consistency, under `TBoxR`, `Realize` and `DtSound`. With
  the `.tbox` route (KM's answer on `s` is `FEntailsX nom s`) this is the
  chain for an input that forces data and has no individuals.
* Non-vacuity `NV`: the TBox part of section 4.63's `e5` with
  `⊤ ⊑ ∃r.⊤` (read at the data nodes), `∃r⁻.⊤ ⊑ B` and `Functional(u)`, on
  the datatype map of `DataRealX.NV`: `nv_tboxR`, `nv_entails_km`
  (`A ⊑ C` in the unsorted source), `nv_entails_real`,
  `nv_consistent_real` (one object with an `r`-loop), `nv_consistent_km`.

Axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`s52_coverage/ax52.lean`, `cb-algorithm-scratch/s52/ax52.log`).

**Coverage.** Of the 31 open inputs "forced data, TBox only", one has Self
(ore_ont_9240, outside `ShapeOK`; its datatype map also fails). Of the 30
others, 26 pass the datatype-map check (`dtcheck2.py` of section 4.70; 4
fail: `owl:real`, `rdf:XMLLiteral`, facets with `NaN` bounds:
ore_ont_3685, 9054, 12653, 1618), the counting check (`cscan.py`, all
"ok"), `dt0` (`dt0check.py`: every datatype clause of KM's clause list has a
datatype name in its body), and the object-pure test (`mixcheck.py`: no
role-free clause joins a datatype name with a named class; the mixed clauses
are KM's definers of data ranges). In 4 of the 26 a datatype *type* name is
at negative polarity (`negcheck.py`: ore_ont_11357, 12824, 1707, 5604), which
`XsdMap`/`XsdMap2` do not cover (`Neg` must hold literals only; `dtcheck2.py`
reads `Neg` off role clauses in nominal mode and misses these in KM's
TBox clause list): they are covered **given the datatype-map conditions**,
like ore_ont_4410, 2837, 8666. So **22 covered and 4 covered given the
datatype-map conditions**; open 61 → 35.

**Empirical check** (`s52_coverage/tbrun.sh`, 300 s limits, `tb26.log`): all
26 inputs, default route and the CB-only TBox route `cb_plain1`, against
HermiT 1.4. No disagreement: 45 of the 52 runs agree; `cb_plain1` times out
on 5 (ore_ont_15273, 1707, 2950, 6111, 6437; the default route answers them
and agrees), and HermiT times out on ore_ont_3794 (KM answers on both
routes, consistent).

### 4.73 Number restrictions next to nominals when Nom cannot fire: the model with merges (`CBAlg/RedirectEq.lean`, `RedirectEqPos.lean`, `NomCount.lean`, `NVRedirectEq.lean`)

Fifty-third session. Target: the 99 declined inputs of section 4.72 with
positive nominals and an object at-most restriction where no at-most
restriction can count edges from anonymous elements into a nominal, so that
KM's Nom rule never fires. **Result: the model-construction half is proved
and the syntactic test is a checked Lean predicate; the link from KM's
closure conditions to the new obligations is proved for the part the
positive route already had, not for the equality part. The 99 stay
declined; coverage unchanged (1,448).**

**The model with merges** (`RedirectEq`). `Redirect.redirect_model` (the
positive route's model, section 4.38) handles clauses with one neighbour
variable. `RealE` adds merges inside a context: the normal form
`nx e i` of `f_i(x)` in the context of `e` is a representative successor
`f_j(x)`, the predecessor `y`, or an individual `o`, and `f_i(e)` denotes
it (`den`). `RealEOK` lists the obligations: the ground agreement and
interface fields of `RealOK`, the merge fields (`rep`, `parOK`, `yOK`),
`loc` (every clause instance with neighbours among `e`'s admissible targets
holds in `e`'s valuation, head equations and inequations read as identity
of the denoted elements), `inv` (one-neighbour clauses read at the
neighbour: r-Succ and r-Pred) and **`nn`**: no guard of a clause with
several neighbours is matched by the ground role atom of an anonymous
element pointing into an individual (the NN case).

* **`cover_out`**, **`cover_in`**: every role neighbour of an element is
  the denotation of an admissible target whose local role atom is true,
  except an anonymous element pointing into an individual.
* **`redirectE_model`**: under `RealEOK`, for clauses of shape `EShape`
  (Skolem-free bodies, every neighbour variable guarded by exactly one body
  role atom), the interpretation is a model of the clauses with equality
  (`ModelE`), `{o}^I = {ind o}` exactly (merged individuals allowed), and
  the ground model holds at the individuals. Proof: an instance whose
  guarded neighbours are all covered is read at the centre (`loc`); an
  uncovered neighbour is the NN case, which `nn` excludes for clauses with
  several neighbours, so the clause has one neighbour and is read at it
  (`inv`).
* `nn_of_roles`: `nn` from role sets (anonymous elements' ground role atoms
  only along roles `NRo`/`NRi`, no multi-neighbour guard in them).

**The positive route is an instance** (`RedirectEq.realEOK_of_realOK`,
`RedirectEqPos`). Every realisation meeting `RealOK` for `RShape` clauses,
with a parent map, meets `RealEOK` for the clauses read with equality
(`embE`, `toE`); `redirectE_of_real` recovers `redirect_model`'s statement.
**`realOK_of_posRun`** exports the middle step of
`PredK.posnom_model_fullK` (KM's closure conditions `PosRunOK` give
`RealOK`), and **`realEOK_of_posRun`**, **`modelE_of_posRun`** compose:
on nominal sources without number restrictions the new obligations follow
from KM's closure conditions. Non-vacuity `NV.nv_realEOK_posSrc`: the run
state of `NVPosSrc` (section 4.39).

**The test as a checked predicate** (`NomCount`). On the Lean source
(`Src`, `SrcX` through `noNNX`): `occS` (positive occurrences of nominal
names: under which role, or outside a role filler), `cntS` (counted roles:
at-most, `≥ n R.C ⊑ A`, functionality), `edgeS` (role inclusions with their
inverse mirrors, the last letter of a role chain), `nrS` (the closure,
iterated), **`noNN`** (a `Bool`): every positive nominal is a role filler,
`nrS` is closed under `edgeS`, and no counted role is the inverse of a
role in `nrS`. **`noNN_sound`**: then no counted role `T` has `T⁻`
reachable from a filler role (`Reach`). On KM's clausification `trQG`
(section 4.19's general number restrictions): **`hcnt_trQG`** (every clause
that does not have one neighbour comes from an at-most, `≥ n R.C ⊑ A` or
functionality axiom, or is an at-least clause without neighbours, and its
body role atoms are `R(x, zᵢ)` with `R` counted), **`eshape_trQG`** (every
clause has `EShape`), **`nn_trQG`** (`nn` from `noNN` and the run invariant
that anonymous elements carry ground role atoms only along reachable roles),
and **`km_noNN_model`**: for a source with `noNN`, a realisation of KM's
clauses meeting `RealEOK0` (all obligations but `nn`) and that run
invariant gives a model with the exact nominal semantics, without Nom.

Non-vacuity: `NomCount.NV.nv_pass` (a source shaped like ore_ont_16708: a
`hasValue` filler, an exact cardinality on another role, an ABox; `decide`),
`nv_fail` (the probe `nn2`/`min/m3`: `A ⊑ ∃r.{o}`, `{o} ⊑ ≤ 2 r⁻.A`),
`nv_fail_sub` (the filler role lifted by a role inclusion into the inverse
of a functional role), `nv_reach`; **`nv_km_noNN_model`**: every
hypothesis of `km_noNN_model` on one source (`(∃manuf.{sigma})(l1)`,
`Functional(hasEV)`) with an anonymous element carrying `manuf(x, sigma)`.
`NVRedirectEq.nv_model`: `redirectE_model` on the clauses of
`C ⊑ ∃ev.B1 ⊓ ∃ev.B2 ⊓ ≤ 1 ev ⊓ ∃man.{s}` with a realisation in which
`f₂ ↦ f₁` (the at-most clause fires: `f₁(c)`, `f₂(c)` are one element with
`B1` and `B2`) and `f_m ↦ s` (`c`'s `man`-successor is the individual);
`nv_anon_edge`. Axioms of all new theorems `[propext, Classical.choice,
Quot.sound]` or fewer (`tools/cb_differential/s53_coverage/ax53.lean`,
log `ax53.log`).

**What is not proved** (why the 99 stay declined). `km_noNN_model` takes
`RealEOK0` and the anonymous-atom invariant as hypotheses about a
realisation of KM's run; on the positive route these come from KM's closure
conditions (`realEOK_of_posRun`), but for clauses with equality next to
nominals the derivation is open: the local model of a context with equality
over terms `x, y, f_i(x)` *and individuals* (`EqPred`'s candidate model over
that term type, `EqGlobal.hyper_local` with individual targets), the tree of
such contexts below the ground context (`EqGlobal`/`GroundEqForestN` with
ground atoms in tree contexts: the positive route's labels), the predecessor
term `y` against an individual `o` when the parent is `o` (a context that
holds both `R(y, x)` and `R(o, x)` must keep them in step for `loc` at
`o`'s child), and the ground context's merged model (`km_eq_modelN`) with
ground atoms pushed from tree contexts. Until then these inputs are not
"covered under run conditions" in the sense of `.pos` (whose run condition
`PosRunOK` is at the level of closure conditions, not of a realisation).

**The corpus.** Section 4.72's script with the chain edges of `edgeS`
added (`nnriskL.py`: a chain `S₁ ∘ S₂ ⊑ R` adds `S₂ → R` and `S₁⁻ → R⁻`, as
the Lean test does) gives the same 99 of the 193 inputs as `nnrisk.py`. Of the
99, 74 also have no counted role above a filler role in the forward
direction (`strong.py`: no merge `f(x) ≈ o` of a tree element's successor
into an individual is possible either), 25 have forward counting. A reduction
that drops the nominal edges (`C ⊑ ∃S.{o}` to `C ⊑ ∃S.⊤`, sound when nothing
reads `S`-edges into `o`) applies to only 4 of the 99 (`inert2.py`; ranges
and `∀` over the filler roles read them in most), and would need KM to run
on the reduced source; not pursued.

**Empirical check** (`s53_coverage/corpus_run.sh`, the 45 smallest of the 99,
180 s limits, HermiT 1.4, log `corpus45.log`): the default route agrees with
HermiT on 44, and on ore_ont_3262 HermiT times out (KM: consistent); the
CB-only route `--route nominals` agrees on 38 and times out on 7
(ore_ont_13799, 1478, 11895, 6967, 7668, 6020, 3262); no disagreement. The
other 54 (283 KB to 52 MB) were not run.

### 4.74 The Nom test was too weak: roles below a filler role, merges, parents (`CBAlg/NomCount2.lean`; probes `s54_probes/g1`–`g4`)

Fifty-fourth session. Target: derive `RealEOK0` and the run invariant
`hro`/`hri` of `km_noNN_model` from KM's closure conditions for the 99
inputs of section 4.73, then cover them. **Result: the derivation is not
there, and for 42 of the 99 it cannot be, because KM's run does not have the
invariant: the syntactic test of sections 4.72–4.73 lets through inputs on
which an anonymous element does point into a nominal along a counted role.
KM answers those right (it runs Nom); the gap was in the test, not in the
engine. A corrected test, checked in Lean, keeps 57 of the 99. Coverage
unchanged: 1,448 covered, 225 declined, 35 open.**

**Why the old test is too weak.** `noNN` closes the filler roles of positive
nominals *upwards* and forbids a counted role whose inverse is in that set.
Three ways an anonymous element reaches a nominal along a role outside that
set, each a probe (`tools/cb_differential/s54_probes`, KM default and
`--route nominals` against HermiT 1.4, all agree):

* `g4`: `A ⊑ ∃s.B`, `s ⊑ r`, `⊤ ⊑ ∀r.{o}`, `InverseFunctional(s)`,
  `C ⊑ ∃t.(A ⊓ D) ⊓ ∃t.(A ⊓ ¬D)`. The universal sends the `s`-successor of
  every `A` to `o`, so both `A`-elements are `s`-predecessors of `o`, and the
  inverse functionality merges them: `C ⊑ ⊥`. The role `s` lies *below* the
  filler role `r`. Both KM routes and HermiT: `C` unsatisfiable. Passes the
  old test (`NV.nv_g4_old`), even the "strong" variant of section 4.73.
* `g1`: `A ⊑ ∃t.{o}`, `A ⊑ ≤ 1 t`, `A ⊑ ∃r.B`, `r ⊑ t`,
  `InverseFunctional(r)`, the same `C`: the at-most merges the
  `r`-successor into `o` (counting at the tree element, along a role above a
  filler role), and then the NN count at `o`. `C ⊑ ⊥` everywhere.
* `g2`: `C ⊑ ∃t.A`, `A ⊑ ∃t⁻.{o}`, `A ⊑ ≤ 1 t⁻`, `D(o)`: the at-most merges
  the *parent* into `o`, so `C ⊑ D`. Here an anonymous element itself
  becomes the individual, which `RealE` cannot even represent
  (`RealEOK0.nonRoot`). `C ⊑ D` everywhere.
* `g3` (control): `g1`'s TBox with two asserted `A`s, one `D` and one `¬D`:
  inconsistent everywhere (a merge in the ground context, not NN).

Whether Nom itself fired on the probes was not measured (KM's `KM_STATS`
block is not reached on the `classify` path; no engine change). Answers:
`s54_probes/probes.log` (`--route nominals`).

**The corrected test** (`NomCount2`). `dnS`: the filler roles closed
*downwards* (every successor that a nominal can catch was created along one
of them); `nr2S`: that closed upwards (the roles such a successor carries).
**`noNN2`** (a `Bool`): every positive nominal is a role filler; no counted
role in `nr2S` (no merge into an individual); no counted role whose inverse
is in `nr2S` (no count at the individual); no creation role `S` (positive
existential, negative universal, at-least) with `S⁻` in `dnS` (no parent
sent into a nominal). **`noNN2_sound`** (the propositional reading with
`Down`, `Reach2`), **`nn_of_noNN2`**, **`fwd_of_noNN2`** (under the
weakened run invariant no guard of a clause with several neighbours meets an
individual at an anonymous element, in either direction: no merge
`f(x) ≈ o`, `y ≈ o`), **`nn_trQG2`**, **`km_noNN2_model`** (as
`km_noNN_model`, with the run invariant along `Reach2` roles, which `Reach`
roles satisfy: `reach_reach2`). Non-vacuity: `nv_g4_old`/`nv_g4_new`,
`nv_g1_old`/`nv_g1_new`, `nv_g2_old`/`nv_g2_new` (each probe passes `noNN`
and fails `noNN2`, by `decide`), `nv_pass2`, `nv_joint2`,
**`nv_km_noNN2_model`** (every hypothesis on section 4.73's joint witness).
Axioms (`s54_coverage/ax54.lean`, log `ax54.log`): `km_noNN2_model`,
`nv_km_noNN2_model` `[propext, Classical.choice, Quot.sound]`; the test
lemmas `[propext, Quot.sound]`; the `decide` witnesses none.

**The corpus** (`s54_coverage/nnrisk2.py`, the same reading as the Lean
test, results `nnrisk2_99.txt`, passing list `pass57.txt`): 57 of the 99
pass. Of the 42 that fail, 37 have a counted role among the roles a caught
successor carries (`merge`; 25 of them are section 4.73's forward-counting
inputs, 12 more come from the downward closure), 3 also an NN count, 20 a
creation role whose inverse is below a filler role (`parent`; the test is
conservative here, the universal must actually fire at such a child). Of the
57, 27 are among section 4.73's 45 smallest (no disagreement with HermiT
there; three of the seven CB-only time-outs are among them: ore_ont_13799,
6967, 6020).

**What is still not proved** (unchanged in kind from section 4.73): the
obligations `RealEOK0` and the run invariant (now along `Reach2`) from KM's
closure conditions for contexts with equality next to individuals. The
argument for the run invariant on `noNN2` sources, not yet in Lean: a ground
role atom `R(x, o)` at an anonymous element comes from a role inclusion
applied to another such atom (`R` stays in `nr2S`), or from a successor
`f(x)` caught by a nominal; that successor was created along a role in
`dnS` and carries only roles above it (no merge touches it: its roles are
not counted), so `R ∈ nr2S`; the parent is never caught (no creation role
has its inverse in `dnS`). Formalising this needs a support (rank) argument
over KM's Hyper and Eq in a context with individual terms, i.e. handover
item 47 (1)–(3).

### 4.75 The local step with individuals (`CBAlg/EqLocalInd.lean`); the 57 against HermiT

Fifty-fifth session. Target: derive the obligations `RealEOK0` and the run
invariant (`hro`/`hri` along `Reach2`) of `NomCount2.km_noNN2_model` from KM's
closure conditions for the 57 inputs that pass `noNN2`, add a router route
for them read under run conditions as `.pos` is, and move them to covered.
**Result: one of the five steps of handover item 47 is proved (the local
step); the 57 stay declined; coverage unchanged (1,448 / 225 / 35).**

**The local step** (`EqLocalInd`, handover item 47 (1)). A context of KM's
nominal calculus is written over the terms `x`, `y`, `f_j(x)` and the
individuals `o` (`IT`), with predicate atoms over one rewritable term (so
`B(o)`, `R(x, o)`, `R(o, x)` are predicate atoms over `o`) and equations
(`EqPred.MA` over `IT` and `EqGlobal.PS`); `encX` reads the realisation's
atoms in it.

* `HyperClI`: closure under Hyper with the ontology clauses for every
  neighbour map into `y`, the successors and the individuals; a body atom
  over an individual is not resolved but kept in the conclusion's body (as
  the positive route's `HyperCl IsGB` does: KM resolves it later by Join, or
  answers it through r-Succ and r-Pred); head equations and nontrivial head
  inequations as in `EqGlobal.hyperG`.
* **`hyper_localI`**: `EqGlobal.hyper_local` over these terms.
* **`loc_of_local`**: if `e`'s valuation and the normal forms `nx e i` are
  read from one candidate model `(nf, J)` of the context (`hV`, `hnx`), that
  model satisfies the context's clauses, the context meets `HyperClI`, the
  true atoms over `x`, `y` and representative successors have productive
  clauses, `nf` fixes `x`, `y` and the individuals, and distinct targets of a
  head inequation denote distinct elements (`hdne`), then `RealEOK0.loc`
  holds at `e`, for clauses of shape `EShape`. Skolem terms are read through
  their normal forms (`val_inst`); a head equation true in the context means
  equal normal forms, so equal denotations.
* **`local_model`**: `EqPred.pred_model_red` on such a context, with the
  individuals (and below a child's root, `x` and `y`) in the interface fixed
  by `J₀` (the ground model and the parent's view); **`loc_of_closed`**
  composes it with `loc_of_local`.

Non-vacuity (`EqLocalInd.NV`): **`nv_loc_ind`**, every hypothesis of
`loc_of_local` on the context of an `A`-element with `Functional(r)`, two
`r`-successors merged (`f₁ ≈ f₀`), a successor caught by a nominal
(`f₂ ≈ o`, so `s(x, o)`) and `∃s.B ⊑ D` read at the individual with `B(o)`
from the ground model (Hyper keeps `s(x, o) ∧ B(o)` in the body): `loc` at
the individual gives `D(x)`; `hcl5` checks `HyperClI` for every neighbour
map. **`nv_local_model`**: `local_model` on `→ f₀ ≈ o`, `→ B(f₀)`, `→ B(o)`
(closed, `S6_closed`; a literal order `ord6`): the model sends `f₀` to `o`.
**`nv_loc_closed`**: `loc_of_closed` on the first context. Axioms of all new
theorems `[propext, Classical.choice, Quot.sound]`
(`tools/cb_differential/s55_coverage/ax55.lean`, log `ax55.log`); the module
and the root file compile against the existing build (`s55/lenv.sh`, no Lake).

**What is still missing for the 57** (each a proof gap; no probe shows a
wrong answer):

1. *The tree* (item 47 (2)): the realisation built from such local models
   below the ground context, giving `rep` and `yOK` (idempotence of `nf`,
   `y` as a normal form only below a child's root), `parOK`, `ifc` (the
   interface of a child read off its parent, `EqGlobal.facts_child` with
   individual terms), the supports of interface atoms that `loc_of_local`
   takes (KM's Succ and r-Succ hypothesis clauses), and `hdne`. On KM's
   clauses (`trQG`) head inequations are only between Skolem terms
   `f_i ≉ f_j` of one at-least restriction; `hdne` needs that two distinct
   normal forms among `f_a`, `y`, `o` never denote one element, which fails
   when the parent is the individual `o` (the `y` against `o` problem of
   item 47 (2)) unless `noNN2` keeps such pairs apart (both successors are
   created along the same role; if that role is below a filler role it is
   not counted, so neither is merged into `y`).
2. *Ground agreement* (`gnd`, `rootC`, `rootRo`, `rootRi`, `nomExact`):
   every tree context's ground atoms equal the ground context's merged model
   (`km_eq_modelN`), now with ground atoms arriving by r-Succ from tree
   contexts; on the positive route this is `ground_forestK`, for
   `ItrueOver` valuations, not for `EqPred`'s.
3. *`inv`* (r-Succ and r-Pred for one-neighbour clauses read at the
   neighbour), as `inv_of_rulesB_fullK` on the positive route, now with
   equality in the sending context.
4. *The run invariant* (item 47 (3)): a ground role atom `R(x, o)` at an
   anonymous element only along `Reach2` roles. The argument of section 4.74
   is a support (rank) induction over KM's Hyper and Eq in a context with
   individual terms; it needs the derivations, not only the closed state.
5. *The route*: with 1–4, `km_noNN2_model` gives a model, and a route `.nn2`
   read under run conditions as `.pos` is (`PosRunOK` plus the equality
   fields) would cover the 57.

**The test, checked again.** `s54_coverage/nnrisk2.py` rejects all four
probes of section 4.74 (`g1`: merge and NN; `g2`: merge and parent; `g3`:
merge and NN; `g4`: NN), as `noNN2` does in Lean (`nv_g1_new`, `nv_g2_new`,
`nv_g4_new`). It is not vacuous: four new probes
(`tools/cb_differential/s55_probes/q1`–`q4`, log `probes.log`) pass it and need
both a merge and a nominal for their answer: `A ⊑ ∃r.{o}`, `{o} ⊑ ∀r⁻.E`,
`A ⊑ ∃t.B ⊓ ∃t.C ⊓ ≤ 1 t`, `E ⊑ ∀t.D`, `B ⊓ C ⊓ D ⊑ F` gives `A ⊑ ∃t.F`
(`q1`), inconsistency with `A(a)` and `F ⊑ ⊥` (`q3`), and `Q ⊑ ∃t.A` with
`B ⊓ C ⊓ D ⊑ ⊥` gives `Q`, `A` unsatisfiable (`q4`); without the at-most or
without the universal at `o` none of these answers holds. `q2` (`t ⊑ r`)
fails the test (merge). KM's default and CB-only routes agree with HermiT on
all four. Looked at and not a gap: role chains (a chain caught at its last
letter is in `dnS`; a parent caught through a chain needs a creation role
whose inverse is in `dnS`), ranges with nominals (a filler of the range's
role), nominals under complements and unions (polarity carried), exact
cardinalities with a nominal filler (counted, so rejected).

**The 57 against HermiT as a set** (`tools/cb_differential/s55_coverage/`,
`corpus_run_par.sh`, list `l57.txt`, log `corpus57.log`; 300 s limits,
five in parallel, HermiT 1.4 with 8 GB): default route 56 agree, and HermiT
runs out of memory on ore_ont_15687 (22 MB; KM: consistent, unchecked);
CB-only route `--route nominals` 52 agree, 4 stop at the engine's time
limit (ore_ont_13799, 6967, 6020, 10929; the first three also in session
53), and on ore_ont_15687 the CB-only worker aborts on a 64 GB allocation
(no answer). No wrong answer; no engine change.

## 5. Where the Rust engine departs from the model

None of these is known to lose an answer; each needs its own argument before
a refinement proof can go through.

1. **Reachability concepts are not pushed without r-Succ**
   (`Pred::is_succ_trigger` excludes `__trans__`/`__chain__` concepts when
   `sig.rsucc` is off). The model pushes every maximal atom over `f(x)`.
   **Reduced to a checked property of the final state**: completeness holds
   for any state in which the current successor holds a *covering clause*
   for each such atom (`completeness` for `ClosedG`, section 4.8); a
   function-free successor clause whose Pred image the predecessor's clause
   contains is one (`covers_pred`), and this is how such a concept reaches
   the predecessor. `KM_CHECK_SUCC_COVER` checks the cover for every maximal
   atom over a Skolem term on the final state of a run: on every run below
   in which only this departure and the trigger skip are active, every atom
   is covered. Not proved for all runs (that is a refinement statement
   about the engine's history).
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
   not pushed when the current successor already holds `→ C(x)`.
   **Proved at the model level**: a unit `→ C(x)` in the *current* successor
   is a covering clause (`covers_unit`), so the theorems of section 4.8
   apply. The engine-side remainder is that the successor the edge points to
   at the end still holds the unit after a later re-targeting (larger core);
   `KM_CHECK_SUCC_COVER` found no run where it does not (see the test below).
4. **Class-hypothesis dropping** (`redundant_class_hypotheses`): a
   conditional trigger `p` is not offered when a kept trigger `q` of the same
   condition class derives it by a one-premise clause `q → p`.
   **Proved when the condition matches** (`covers_partner`): if the
   predecessor's clause `c` with `p` maximal has a partner clause with `q`
   maximal whose body and other head atoms lie in `c`'s, the hypothesis for
   `q` and the successor clause `q → p` cover `p`. Until 2026-11-28 the
   engine did not meet this: it recorded the condition of the *first* clause
   that pushed `p` and never looked at later clauses with `p` maximal, which
   on real runs had no partner (e.g. a later unit `→ Q_0(f(x))`, gen.py seed
   64; a Pred result `→ Q_2(f(x)) ∨ Q_6(f(x))` without the recorded `Q_8(x)`,
   seed 20). No published answer changed. **Fixed** (engine.rs
   `cond_mixed`): every clause with a pushed trigger maximal is compared
   with the recorded condition; a trigger pushed under a second condition is
   never dropped, and its hypothesis is sent to the current successor at
   once. `covers_class_drop` proves that a trigger whose pushing clauses all
   share the recorded condition is covered by its kept partner. Unit test:
   `class_trigger_subsumption_keeps_triggers_of_mixed_condition` (asserts no
   uncovered atom). After the fix the run-time check finds no uncovered atom
   on any consistent ontology among the formerly failing seeds (section 8).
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
`KM_NO_SHARE`, and all four together). No answer differed. Four runs with
`KM_NO_CLASS_SUBSUMPTION` exceeded the 20 s limit (seeds 40, 330, 446, 492).
The extra subclass line: `KM_NO_SHARE=1` (not a default) lists `C3 ⊑ C2`
for a class `C3` that both runs report unsatisfiable (`s2.ofn` of that run).
This is a difference in the published output of route `cb_plain1` with that
switch (JSON and `--lines`), not a semantic one: `C3 ⊑ C2` holds because
`C3` is unsatisfiable, and `Engine::subsumptions` lists for an unsatisfiable
class whatever units were derived before the empty clause, which depends on
the processing order. The default route's output is the same with and
without the switch. Making it canonical (only `owl:Nothing` for an
unsatisfiable class, or every class) is a one-line change in
`Engine::subsumptions`, not made here.

Cover check (2026-11-28, `tools/cb_differential/run2.sh`, `gen2.py` aimed
at the departures and the original `gen.py`): see section 8 for the
numbers.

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
9. **Predecessor triggers restricted to atoms some body reads.** calc.rs
   ranked a role atom over `y` at the bottom only when it is a predecessor
   trigger (section 4.14); the completeness proof with equality ranks every
   atom over `y` there. The hoped-for invariant (a role atom over `y` enters
   a context only as a unit) is **false** with number restrictions: for
   `Q ⊑ ∃T⁻.D`, `Functional(T)`, `R ⊑ T`, `D ⊑ ∃R.⊤ ⊔ C` the context of `D`
   derives `T(x,y) → f(x) ≈ y ∨ C(x)` and, by Eq into `R(x,f(x)) ∨ C(x)`,
   `D(x) ∧ T(x,y) → C(x) ∨ R(x,y)` (`KM_DUMP_WO` on
   `tools/cb_differential/chain_probes/ord1.ofn`); `R` is read only
   forwards, so `R(x,y)` ranked above `C(x)`. No answer was wrong (the
   paper's calculus allows this order; our proof does not). **Fixed in the
   engine** (commit `f09e6252`): every atom over `y` (`B(y)`, `R(x,y)`,
   `R(y,x)`) is at the bottom of the order (calc.rs `is_pred_bottom`; the
   CB certificate export lists the same set; `KM_PR_ORDER_TRIGGERS_ONLY=1`
   restores the old order). The other half of the old note was inaccurate:
   the engine's Pred pool takes every clause whose head is function free
   (engine.rs `pred_pool_eligible`), not only clauses over triggers, which
   is what the model's Pred does. Unit test
   `non_trigger_role_over_y_below_concepts_over_x`; engine unit tests 3,270
   pass, the same 21 checker-dependent tests fail as before. Differential
   rerun against `ht_full` (route `cb_plain1`, 20 s limit, binary of
   `f09e6252` against the binary before it): `gen2.py` seeds 0–299, 288
   compared, no answer differs from `ht_full` or from the old order, total
   time 71.3 s against 70.3 s, one extra time-out (seed 163: 22.2 s against
   20.8 s, same answers at 120 s); `gen_eq.py`: see section 9, sixth-session
   addendum.

## 6. What remains

1. Equality: done end to end for ALCHI plus cardinality axioms in normal
   form (sections 4.10, 4.13), with every `B` read off from one run and a
   concrete instance with the engine's order and the central strategy
   (section 4.14; the order gap of section 5, item 9 is closed by an engine
   change). Inverse roles and complex fillers in number restrictions: done
   (section 4.19), also with the RBox. Open: KM's native cardinality
   options, the extra definer KM puts on the restriction itself, and the
   `x ≈ y` predecessor trigger (Self and reflexive roles).
2. Nominals: the ground context, Join, r-Succ, r-Pred, Nom, and the order
   rules R2/R3 (`CompletenessExchange.lean` covers the propositional exchange
   core only).
3. `R(x,x)` atoms (Self, reflexive, irreflexive roles), data properties,
   datatypes, keys.
4. The frontend beyond ALCHI: cardinalities (per-definer meaning and side
   conditions done, section 4.12; whole-ontology composition open),
   transitivity (soundness of the markers and no answer lost for the admitted
   shapes done, section 4.12), non-transitive super-roles and role chains
   through KM's `__ria__` automata (sections 4.15–4.17: `build` sound for
   every RBox and complete whenever its fail-closed flag is unset, no rank
   needed; one closure for `__ria__`, `__trans__` and `∀` markers; open: the
   DFA families of `chain_consumer_automaton_clauses` (universals over chain
   targets, inverse letters); the composition with `FrontQEnd` and `EqRust`
   is done, section 4.18), n-ary connectives, sharing details of `q`, the absorption options (the polarity
   pass is done, section 4.9); a check that the Rust clausifier emits exactly `tr`'s clauses
   (today by reading the code; a differential test against `km ofn` would
   make it mechanical).
5. The deviations of section 5: for class-hypothesis dropping (fixed), the
   trigger skip and unpushed reachability
   concepts, a refinement proof that the final state holds the covering
   clauses (today checked per run by `KM_CHECK_SUCC_COVER`); in general a
   refinement proof of the Rust engine against `ClosedG` and
   `state_*_iff` (section 4.8).
6. The open items of docs/PROVED-ROUTE-PLAN.md that concern the reference
   procedure (OWL-syntax regularity transported to `HKSRegular`, query
   completeness, refused constructs, `pizza.ofn` admission) were **not**
   worked on in this branch.

7. Eighth session: items 3–6 of the work plan (nominals and ABox in the
   ground context, Self and reflexive/irreflexive roles, data properties,
   final-state covers) were **not** modelled in Lean; they were probed
   against `ht_full` and HermiT only (section 9, eighth-session addendum),
   without a wrong answer. The SRIQ theorems of sections 4.18–4.19 assume
   the marker families and `TrAdm` per ontology; the refinement statement
   that preprocess.rs emits exactly those families is open.

8. Ninth session: nominals in the TBox (the ground context with r-Succ,
   r-Pred, Join and Nom; individuals in ordinary contexts), equality and
   Nom in the ground context, and the end-to-end SROIQ-minus-Self theorem
   are **not** done; done is the ABox with an individual-free ALCHI TBox
   (section 4.20). Items 2–5 of the work plan (Self and reflexive or
   irreflexive roles with the `x ≈ y` trigger, data properties, the
   deterministic `__riaf__`/`__riab__` families, `transitive_chain_compose_clauses`
   and `role_automaton_reachability_clauses`, a proof that preprocess.rs
   emits exactly the modelled clause shapes for every input, and the
   final-state covers) remain open as in item 7.

9. Tenth session: done are the ABox shortcuts (section 4.21) and an RBox
   with an ABox of class-name and role assertions (section 4.22). Still
   open, in the order of the work plan: TBox nominals (r-Succ, r-Pred, Join,
   Nom, individuals in ordinary contexts and the order rules R2/R3) with
   their completeness, soundness, termination and readouts; equality, number
   restrictions, Nom and identity assertions in the ground context; negative
   role assertions (they are a TBox nominal clause in KM); the composed
   SROIQ-minus-Self theorem; Self, reflexive and irreflexive roles, data
   properties, the remaining marker families and the frontend refinement
   (item 7).

10. Eleventh session: done are nominals of negative polarity, negative role
   assertions over named roles and `DifferentIndividuals` with an ALCHI
   TBox and ABox (section 4.23). Still open, in the order of the work plan:
   positive TBox nominals (DL8 firing in ordinary contexts with `x ≈ o`,
   r-Succ, r-Pred, Join, Nom, condition (*), the order rules R2/R3, the
   paper's completeness argument adapted to the engine); `SameIndividual`,
   number restrictions and Nom in the ground context; negative assertions
   together with chains and transitivity (and the `ht_full` wrong answer
   on them, section 4.23); the composed SROIQ-minus-Self theorem.

11. Twelfth session: done are negative role assertions with chains and
   transitivity (section 4.24, with the raw chain clauses argued but not
   mechanised), the DL8 argument with equality atoms in the model, and the
   `SameIndividual` quotient (with an RBox end to end). **Not done** and
   still first in the work plan: positive nominals. What the proof needs,
   from reading the engine and the paper: (a) a context clause language
   with individual terms and `x ≈ o`, `y ≈ o` atoms (the `DL8Inert`
   language is a start, but it has no contexts); (b) the ground context
   receiving hypotheses from ordinary contexts (r-Succ), so `ShapeGr.body`
   (no bodies in the ground context) no longer holds and the candidate model
   of the ground context must be chosen against the hypotheses announced
   by realised elements; (c) the model construction that identifies an
   element whose context derives `x ≈ o` with `o` (Join case 3 and
   condition (*) of r-Succ), which is where the paper's argument is
   longest. No counterexample was found on twelve positive-nominal probes.
   Also open: number restrictions and Nom in the ground context (equality
   between individuals beyond the eager quotient), `DifferentIndividuals`
   together with an RBox (the copy construction of `NomNeg` should extend:
   pulling roles back along a map keeps every Horn role axiom), and the
   composed SROIQ-minus-Self theorem (item 3 of the work plan; the pieces
   with the engine's real order exist for the fragments of sections
   4.18–4.24, but not one statement over their union).

12. Thirteenth session: done are `DifferentIndividuals` with an RBox, the
   raw chain clauses (as a theorem about `P`-valid closed states; the
   projection of the engine's state to the Lean language is argued), one
   composed statement over the TBox route and the ground route with the
   router's choice, and the model-theoretic merging step for positive
   nominals (section 4.25). **Still open, first in the work plan**: the
   engine-side completeness for positive nominals (r-Succ into the ground
   context with bodies, r-Pred, Join, the candidate model of the ground
   context chosen against the hypotheses of realised elements, and a proof
   that the resulting model is `Uniform` so that `merge_modelN` applies),
   with its soundness, termination and readouts; number restrictions and
   Nom in the ground context; `SameIndividual` and the ABox shortcuts
   inside the composed statement; positive nominals and number
   restrictions with an ABox inside it.

13. Fourteenth session: done are the name-uniform merging lemma for KM's
   normal form and the composed statement with `SameIndividual` and the
   positive-ABox shortcut (section 4.26). **Still open, first in the work
   plan**: the engine-side completeness for positive nominals. Concretely:
   (a) a context clause language with individual terms, `x ≈ o` and the
   ground atoms that Eq produces from `f(x) ≈ o`; (b) the forest of
   `Forest.lean` with Skolem successors redirected to individuals when the
   predecessor's state derives `f(x) ≈ o`; (c) the ground context's
   candidate model chosen against the hypotheses that realised elements
   push (r-Succ, the merge hypotheses), and a proof that the labels at
   `o` and at each redirected successor agree, which is `AUniform`; then
   `posnomS_*` gives the readouts. Also open: number restrictions and Nom
   in the ground context (item 2), positive nominals and number
   restrictions with an ABox inside the composed statement, collapsed
   `DifferentIndividuals` pairs and nominal individuals merged by
   `SameIndividual`, and the mechanised projection of the engine state for
   the raw chain clauses (item 4; not started: it needs a model of the
   engine's rules on the superset language, without which the statement is
   the tautology that a closure restricted to a sub-language is closed).

14. Fifteenth session: done are the reduction of the engine-side
   completeness for positive nominals to `SyncOK` with the exact readouts
   under it, the run-level readout, collapsed `DifferentIndividuals`,
   several nominal individuals in one `SameIndividual` class, and the
   `⊤ ⊑ {o}` step (section 4.27). **Still open, first in the work plan**:
   a proof that the engine's state satisfies `SyncOK`. Concretely: model
   individual terms in ordinary contexts (`B(o)` atoms after the Eq
   rewrite of `f(x)`), r-Succ into a ground context with bodies (so
   `ShapeGr.body` is dropped), r-Pred and Join, and choose the ground
   context's candidate model against the hypotheses that realised elements
   push; then (ctx) and (rootSucc) are the agreement of the rewritten atoms
   with that model. (root) needs equality between individuals in the
   ground context (`nv_sync_fails`), which is item 2 (number restrictions,
   Eq and Nom in the ground context; not started). Also open: KM's query
   contexts with merge hypotheses (deviation (i)) in place of the
   fresh-witness readout; a composed statement with the positive route
   (the readouts here are over a closed state or a `GroundProc` run, not
   the `Composed` tuning).

15. Sixteenth session: item 1 of the work plan changed shape. `SyncOK`
   is **not** derivable from the engine's rules (`nv_sync_not_derivable`,
   section 4.28); what Eq on `f(x) ≈ o` with DL8-Pred gives is
   redirection (`redir_sat`). **Still open, first in the work plan**: (R2)
   a ground model that agrees with the residues of all realised contexts
   (r-Succ hypotheses, r-Pred; `agree_of_residue` reduces agreement to
   this), (R3) Hyper and Join over ground facts at `x` with `y = o`, and
   inverse roles at `o`, (R4) the redirected forest and its model proof;
   then the readouts for positive nominals without `SyncOK`. Not started
   this session: KM's query contexts with merge hypotheses (item 2),
   number restrictions, Eq between individuals and Nom in the ground
   context (item 3), the positive route in the composed statement
   (item 4; adding it under `SyncOK` would compose a hypothesis that
   engine states do not meet, so it waits for R2–R4).

16. Seventeenth session: done are R4 over an abstract realisation
   (`redirect_model`: the redirected interpretation is a model with the exact
   nominal semantics, no `SyncOK`), the local obligation `loc` from a closed
   context (`loc_of_closed`, through `redir_sat` and `inst_sat_redir`), and
   the inverse obligation and the individual-neighbour instances from closure
   conditions of the extended clause set (`inv_of_closed`, `locO_of_closed`)
   (section 4.29). **Still open, first in the work plan**: (R2) ground
   agreement with supports for ground atoms (the paper's `Γ_o` from the query
   context's model, ground heads pushed up by Pred, r-Pred with `n = 0`),
   which is what an instantiation of `Real` with the forest of a closed state
   needs; a refinement statement that the engine's r-Succ/r-Pred (with (*),
   the announcement guard and the demand-gated offers) reach `InvCl` and
   `LocOCl`; then the readouts for positive nominals without `SyncOK`. Not
   started: KM's query contexts with merge hypotheses, number restrictions,
   Eq between individuals and Nom in the ground context, the positive route in
   the composed statement.

17. Eighteenth session: done are ground agreement down a tree with the
   paper's choice of ground atoms (`ground_step`, `ground_forest`: ground
   atoms as interface atoms fixed at the root, Pred with ground atoms), the
   individual-neighbour instances with offered hypotheses in place of
   supports (`locOG_of_closed`), and `InvCl` from r-Succ with condition (*),
   Hyper in the ground context and r-Pred stated separately (`inv_of_rules`)
   (section 4.30). **Still open, first in the work plan**: the root side of
   R2 (the ground context's clauses true in the query model's ground atoms;
   for KM through the announcement guard, i.e. lifting the exchange
   projection argument), `deliver` over extended atoms, a refinement of the
   engine's rules to `PredGCl`, `RSuccCl`, `RPredCl` and the demand gate,
   the realisation of section 4.29 from the forest of a closed state, and
   with it the readouts for positive nominals without `SyncOK`. Not started:
   query contexts with merge hypotheses (the equality literals of (*) need
   `x ≈ o` in the extended language), number restrictions, Eq between
   individuals and Nom in the ground context, merged individuals and
   non-individual elements in nominals, the positive route in the composed
   theorem. No counterexample on twelve probes aimed at KM's guard and
   demand gate.

18. Nineteenth session: done is the root side of R2 for KM's delivery
   (`root_ground`, `root_forest`, section 4.31): the exchange projection
   lifted to the announcement guard and the discharge condition, with the
   push condition `PushOK` as its one new hypothesis (necessary:
   `nv_push_needed`); no input found where KM misses it (20 probes). Found:
   the interface of a successor in KM includes `r(x, o)`, `r(o, x)` (the Pred
   pool takes every function-free head and calc.rs puts `r(x, o)` below
   `B(o')` for `o < o'`), so `IfcX` is not a lower set of KM's order; the fix
   in Lean is an `XA` with Skolem–individual role atoms. **Still open, first
   in the work plan**: `PushOK` from the engine's rules (the merged-successor
   route), that `XA` extension and `ground_step` over it, `deliver` over
   extended atoms, ground premises with bodies in the ground context's Hyper,
   the refinement of Pred/r-Succ/r-Pred and the demand gate to `PredGCl`,
   `RSuccCl`, `RPredCl` (engine.rs model), the realisation of section 4.29
   from a closed state's forest and the readouts without `SyncOK`; then
   `x ≈ o` atoms and merge hypotheses, number restrictions, Eq and Nom in the
   ground context, the positive route in the composed theorem. Not started
   this session: items 3–5 of the work plan.

19. Twentieth session: done are KM's interface with Skolem–individual role
   atoms (`XB`, `ifcB_lower`: a lower set of every term-major rank, so the
   order condition holds for calc.rs), ground agreement over it
   (`ground_forestB`, `root_forestB`), the delivery step over any atom type
   (`deliverG`, `ground_forestD`), every `RealOK` field from the forest and
   closure conditions over `XB` (`realOK_of_forest`), and the end-to-end
   model for positive nominals without `SyncOK` (`posnom_model`, section
   4.32). **Still open, first in the work plan**: `PushOK` (no counterexample
   in 34 probes, sessions 19–20), the refinement of engine.rs's rules to
   `PredGClG`, `DeliverCl` (for `R(x, o)`: through Join), `LocClB`, `RSuccCl`,
   `HyperCl`, `RPredCl` and the demand gate; ground premises with bodies in
   the ground context's Hyper; the individuals' own valuations from the
   ground context (`rootC`, `rootRo`, `rootRi`, goodness at individuals);
   the iff readout (soundness side over `XB`) and the positive route in the
   composed theorem; then `x ≈ o` atoms and merge hypotheses, number
   restrictions, Eq and Nom in the ground context.

20. Twenty-first session: done are the root side from KM's r-Succ rule
   instead of `PushOK` (`root_ground_rsucc`: pushed, blocked by (*), or
   covered by the exchange cut; KM does not meet `PushOK` itself, because
   the cut skips covered pushes, and the weaker `PushCut` suffices), delivery
   for `R(x, o)` from Pred provenance (`deliverCl_of_pred`), and ground
   premises with bodies in the ground context's Hyper (`inv_full`,
   `posnom_model_full`), section 4.33; nine probes agree with HermiT.
   **Still open, first in the work plan**: that a closed state meets
   `RSuccPushCl` after later subsumption in the ground context; the
   provenance `PredOrig` and the ground supports `GSupp` from engine.rs (and
   the link `RSuccPushCl` ⇒ `GSupp` on announced atoms); the refinement of
   `LocClB`, `RSuccCl`, `RPredCl` and the demand gate; the receiver's
   supports of ground atoms in `posnom_model`'s root hypothesis; the
   structural fields (H4), the iff readout and the positive route in the
   composed theorem (which needs a source-level frontend for positive
   nominals over `XB`); then `x ≈ o` atoms and merge hypotheses, number
   restrictions, Eq and Nom in the ground context.

21. Twenty-second session: done is one model of KM's loop with subsumption
   deletion (section 4.34): every "subsumed at the end" closure survives
   deletion; the r-Succ hypothesis survives only up to subsumption
   (`RSuccCl` fails after deletion, `nv_rsuccCl_lost`), and the end-to-end
   model is re-proved with the weaker `RSuccClS` (`posnom_model_fullS`); the
   exchange cut decided at scan time gives `RSuccPushCl` at the end although
   the cover is later strengthened (`rsuccPushCl_of_run`); `GSupp` follows
   from r-Succ (`root_ground_gsupp`, `hgs_of_root`); the query context
   supports its ground atoms (`root_suppQ`); and the counter-model readout
   (`posnom_readout`). No counterexample (four probes agree with HermiT); no
   engine change. **Still open, first in the work plan**: fairness of
   engine.rs's scheduling as a refinement statement (today the run's
   hypothesis), `PredOrig` from the engine, the demand gate, the structural
   fields (H4) of `posnom_model_full`, the soundness direction of the
   readout over `XB`, a source-level frontend for positive nominals and the
   positive route in the composed theorem; then `x ≈ o` atoms and merge
   hypotheses, number restrictions, Eq and Nom in the ground context.

22. Twenty-third session: done are the soundness side of the readout over
   KM's extended atoms (section 4.35: every side clause of the nominal-mode
   rules is valid, every rule conclusion is valid, `run_validB`), the two-way
   readouts `posnom_entails_iff` and `posnom_consistent_iff`, and fairness as
   a local activation obligation with closure at quiescence (section 4.36,
   `fired_before`, `hyperCl_of_fair`, `predArr_of_fair`); the parts of
   engine.rs that meet the obligation are listed as trusted. New finding: KM
   resolves a ground body atom in Pred when the parent has a provider instead
   of copying it, so `PredGClG` (verbatim copy) is not what KM derives (no
   counterexample; probes `sb3`–`sb5` agree with HermiT). Engine change: the
   off-by-default `KM_DIAG_LOOP` report. **Still open, first in the work
   plan**: `PredGClG` with KM's resolve-when-provided choice (completeness
   through the provider's r-Succ/r-Pred support); `PredOrig` from the engine
   and the demand gate; the structural fields (H4) of `posnom_model_full`;
   the readout convention `hB` and `hcomp` of the two-way readouts from the
   engine model; a source-level frontend for positive nominals and the
   positive route in the composed theorem; then `x ≈ o` atoms and merge
   hypotheses, number restrictions, Eq and Nom in the ground context.

23. Twenty-fourth session: done are KM's Pred and r-Pred with ground body
   atoms resolved when the receiver provides them (section 4.37: `PredKCl`,
   `RPredCl (FreeK …)`, the new obligation `ProvSupp`, and the model
   construction re-proved as `posnom_model_fullK`), the run-state bundle
   `PosRunOK` with its two readouts, a source-level frontend for positive
   nominals and the positive route as one statement for ALCHI with nominals
   and for SROIQ without Self and number restrictions through KM's
   encodings (section 4.38: `km_posnom_entails`, `km_posnom_sroiq_entails`,
   and the consistency versions). A deleted cover is now exercised
   (`cover_probes/cv6`–`cv8`). No
   counterexample (probes `sb8`–`sb12`, `cover_probes/cv1`–`cv8` agree with
   HermiT); no engine change. `cargo test --release --no-fail-fast` for the
   engine (log `$HOME/tmp/cb-algorithm/s24/ctest.log`): 3,884 pass, 12
   ignored, 21 fail — the same 21 library tests as before (hypertableau and
   CLI certificate tests that need the external Lean checkers,
   `KM_HT_LEAN_*`); the engine source is unchanged since `20a916d4`.
   **Still open, first in the work plan**: `ProvSupp` from the engine (delivered ground supports, an induction over
   their bodies); the body part of the readout convention; `PredOrig` from
   the engine and the demand gate; the structural fields (H4); the router;
   ground-context Hyper with
   Skolem terms; then `x ≈ o` atoms and merge hypotheses, number
   restrictions with nominals (H5), true equality literals (H3).

24. Twenty-fifth session (section 4.39): `ProvSupp` from KM's r-Pred by
   induction over the bodies of rank-decreasing ground supports
   (`provSupp_of_rpred`), the readout convention (head and body part) from
   one rank condition on the query context's candidate model
   (`km_posnom_entails_rank`), `PosRunOK` over the source-level clause
   types on `Front.tr` of a real source (`nv_posRunOK_src`), and the router
   dispatching positive-route sources to the positive route
   (`km_composedP_entails`, `km_composedP_consistent`: one statement for all
   CB routes, SROIQ without Self and without number restrictions under
   nominals). No counterexample (`readout_probes/rb1`–`rb8` agree with
   HermiT); no engine change. **Still open, in order**: `ProvSupp`'s first
   disjunct at non-root elements (announced ground atoms supported through
   delivery); `PredOrig` from the engine (a provenance invariant over the run:
   every parent clause with a maximal `f_i` atom is Succ-covered or a Pred
   image) and the demand gate; the structural fields (H4) from a realisation
   of the forest; a `PosRunOK` instance with a non-trivial tree over source
   types; the rank condition of the readout from calc.rs's root order;
   ground-context Hyper with Skolem terms; `x ≈ o` atoms and merge
   hypotheses, number restrictions with nominals (H5), true equality
   literals (H3), Self, data properties.

25. Twenty-sixth session (section 4.40): Self, reflexive and irreflexive
   roles end to end for ALCHI (`km_self_entails_iff`) and for any clause set
   with equality whose counted roles have no loops (`km_selfE_entails_iff`),
   by eliminating the loop atom. No counterexample (`self_probes/sf1`–`sf14`,
   `sl1`–`sl5`, `sc4`, `data_probes/dp1`–`dp6` agree with HermiT; the other
   `sc` probes are refused as non-simple Self, correctly); no engine change.
   **Still open, in order**: number restrictions on loop roles (`x ≈ z`
   atoms in `OClauseE`, the `x ≈ y` trigger); Self through the SRIQ markers
   and in the router; number restrictions with nominals (H5: merge
   hypotheses, `x ≈ o` atoms, Eq and Nom in the ground context, the Nom
   rule's extra nominals); true equality literals at elements (H3) and
   ground-context Hyper with Skolem terms; data properties beyond the
   abstraction (section 4.40); and the engine-state conditions owned by
   `goal/cb-refine`.

26. Twenty-seventh session (section 4.41): Self through the SRIQ encoding
   (`km_sriqgx_entails_iff`; without side condition for SRI with Self and
   for negative Self with number restrictions), Self in the router
   (`km_composedX_entails`; Self with individuals declined), the engine's
   Hyper with `z ↦ x` as Hyper on the loop-free instances (`HyperSelf`),
   value singletons as nominals (`DataSing`). No counterexample (seventeen
   probes agree with HermiT); no engine change. **Still open, in order**:
   number restrictions on loop roles (`x ≈ z` atoms in `OClauseE`, the
   `x ≈ y` trigger; probes `sf10`, `sf11`, `sf14`, `x7` agree); the
   source-level loop-role condition for positive Self with number
   restrictions (section 4.41); Self with individuals; number restrictions
   with nominals (H5: merge hypotheses, `x ≈ o` atoms, Eq and Nom in the
   ground context, the Nom rule's extra nominals; probes `h1`–`h4` agree);
   true equality literals at elements (H3) and ground-context Hyper with
   Skolem terms; the run-level steps of `HyperSelf` (the other rules on loop
   atoms, the no-foreign-loop invariant); KM performing the singleton
   encoding (or declining kept singletons) on the CB route; the engine-state
   conditions owned by `goal/cb-refine`.

27. Twenty-eighth session (section 4.42): the loop-role condition from the
   source (`km_sriqgx_src_entails_iff`, in the router
   `km_composedXL_entails`): no counted role is a told super-role of a
   positive Self role or its inverse. Value singletons: KM's CB route keeps
   the singleton clause as an unguarded ordinary clause (neither encoded nor
   declined), so a kept singleton is outside the completeness theorems.
   No counterexample (seven probes agree with HermiT); no engine change.
   **Still open, in order**: number restrictions on loop roles (`x ≈ z`
   atoms in `OClauseE` and the `x ≈ y` trigger, a change to the equality
   pipeline `EA`/`EqGlobal`/`EqProc`/`EqRust`, whose context terms have no
   `x` among the neighbours; the engine already sends `x ≈ y` to the
   predecessor as the paper's trigger, engine.rs `pred_pool_eligible`;
   probes `l2`–`l5`, `l7`, `sf10`, `sf11`, `sf14`, `x7` agree); number restrictions with nominals (H5); true equality
   literals at elements (H3) and ground-context Hyper with Skolem terms;
   Self with individuals (the two-copy model of the loop elimination
   duplicates nominals, so it needs a new model construction); the
   run-level steps of `HyperSelf`; the singleton encoding in the frontend
   or a completeness proof of the local instantiation; the engine-state
   conditions owned by `goal/cb-refine`.

28. Twenty-ninth session (section 4.43): value singletons. A kept singleton
   lost `A ⊑ ⊥` silently (`s29_probes/v2`); the CB reader now declines every
   unguarded clause (published as `DROPPED`), the frontend elides the
   singletons of decided values on every input, and the EL/CB residue merge
   keeps the engine's dropped count. Lean: `DataSingRoute`
   (`km_reader_entails_iff`: exact answers for every clause set the reader
   accepts). Cost: `v4`-type inputs (two successors of one element sharing an
   undecided value) are now published as incomplete instead of answered;
   `ht_full` answers them, the production route has no fallback to it.
   Started, not checked: `HyperSelfRun` (the Hyper step of the
   no-foreign-loop invariant of `HyperSelf`: a foreign head loop needs a
   foreign body loop; draft at `$HOME/tmp/cb-algorithm/s29/HyperSelfRun.lean.draft`,
   it did not compile at the last attempt, two case fixes pending).
   **Still open, in order**: number restrictions on loop roles (`x ≈ z` in
   `EqGlobal`: `ShapeE.eqF` forbids equality atoms with `x`, and the local
   models `LocalOK` never map a term to `x`, so the change is to the model
   construction, not only to the rules); number restrictions with nominals
   (H5); true equality literals (H3) and ground-context Hyper with Skolem
   terms; Self with individuals; the run-level steps of `HyperSelf`; a
   fallback from a declined CB answer to `ht_full`.

29. Thirtieth session (sections 4.44, 4.45): the run-level steps of the loop
   elimination (`HyperSelfRun`: Hyper keeps "no foreign loop" under
   `LoopOK`; Pred, Succ, the offer and Eq treat a loop like the renamed
   concept atom, with KM's one-position rewrite needing two steps on a
   loop); Self with an ABox on the ground route, from the source and in the
   router (`GroundSelf`, `ComposedXA`). No counterexample (twelve probes
   agree with HermiT), no engine change. **Item 2 (number restrictions on
   roles with loops) not started in Lean**, for this reason: probe
   `s30_probes/l8` (`Functional(r)`, `A ⊑ ∃r.Self`, `s ⊑ r`, `A ⊑ ∃s.C`,
   `∃s.Self ⊑ B`, so `A ⊑ B` and `A ⊑ C`, which KM finds) shows that adding
   the instances with an equation variable sent to `x` to `elimSE` loses
   answers: the successor merged into `x` must turn its other role atoms
   into loops, which only the context's Eq rule does (`R(x, f(x))` rewritten
   by `f(x) ≈ x` into `R(x, x)`). So the change is to `EqGlobal` as planned:
   `ShapeE.eqF` must admit `f(x) ≈ x` and `x ≈ y`; `Facts.nfF` and `gden`
   must let a Skolem term have normal form `x` (the node itself); Pred must
   carry `x ≈ y` up as `f(x) ≈ x` (`IsI` and `upA` on equations); and the
   local model's predicate for `R(x, x)` must coincide with the loop concept
   (a renamed `supR` that turns `R(x, s)` with `s ↦ x` into `(.inr R)(x)`,
   or a coherence condition on `pred_model`'s `J`). **Still open, in order**:
   that change (item 2); number restrictions with nominals (H5); true
   equality literals (H3) and ground-context Hyper with Skolem terms; Self
   with individuals beyond `SelfAOK` (RBox, nominals, negative and identity
   assertions); the engine-state conditions owned by `goal/cb-refine`.

30. Thirty-first session (sections 4.46, 4.47): number restrictions on
   roles with loops through the merge role (`FrontSelfQ`; SRIQ with Self
   without the loop-role condition, `km_sriqgxq_*`; router
   `km_composedXQ_*`), and Self with an ABox and an RBox on the ground route
   (`GroundSelfSRI`, router `km_composedXR_*`). No counterexample (nineteen
   probes agree with HermiT), no engine change. **The merge-role theorem is
   about the Lean engine model's run on `elimQ`, which KM does not build**:
   the run-level link to KM's run on loop atoms with `f(x) ≈ x` (item 29's
   `EqGlobal` change, or an engine change that builds `elimQ`) is open.
   **Still open, in order**: that link; number restrictions with nominals
   (H5); true equality literals (H3) and ground-context Hyper with Skolem
   terms; Self with nominals, identity or negative assertions, or number
   restrictions together with individuals; the whole-run induction over
   loop atoms (`HyperSelfRun` has the per-rule steps) and the two-step loop
   rewrite; the engine-state conditions owned by `goal/cb-refine`.

31. Thirty-second session (section 4.48): KM's one-position loop rewrite
   is completed by closure (`LoopRw.full_rw`, with KM's literal order
   transcribed), the renamed KM state satisfies the predicate part of
   `EqPred.Closed` (`km_closed_supR`; `EqPred.Closed.supR` now accepts the
   full rewrite, `nv_not_supR` shows it must), and the whole run on loop
   atoms keeps "no foreign loop, no equation with `x`" (`LoopRun.der_inv`),
   so every Hyper inference of every run is the model's Hyper on `elimSE`
   (`der_hyper_elimSE`). No counterexample (eight probes agree with HermiT),
   no engine change.

   **Item 1 (KM's own run for number restrictions on roles with loops) is
   not done; why, precisely.** KM's run on such roles derives `f(x) ≈ x` (a
   successor merged into its node) and, in a successor, `x ≈ y` (the node
   merged into its predecessor), and rewrites `R(x, f(x))` and `R(f(x), x)`
   into the loop `R(x, x)`. Proving that run exact needs three changes, each
   to proved code that everything with equality depends on:
   (a) `EqPred`: a predicate atom is a symbol over one term and Eq keeps the
   symbol, so after `f(x) ↦ x` the atoms `R(x, f(x))` and `R(f(x), x)` would
   become two atoms `(.o R)(x)`, `(.i R)(x)` with independent values, while
   KM has the one atom `R(x, x)`. The model needs a symbol map at the
   rewritten term (`κ : P → Tm → P`, both to the loop concept at `x`), the
   valuation `J (κ q (nf u)) (nf u)`, the invariant that the state's atoms
   over `x` are canonical, and the 400-line candidate-model step redone with
   `κ`. (b) `EqGlobal`: `ShapeE.eqF` must admit equations with `x`;
   `Facts.nfF` goes; a Skolem term with normal form `x` denotes the node
   itself (`gden`); `IsI`/`upA` must carry `x ≈ y` up as `f(x) ≈ x` and the
   child's interface value of `x ≈ y` must be false exactly when the child
   exists; the loop at a node is read from the loop concept; and `ModelE`
   needs the ontology instances with a neighbour variable at `x`, whose
   equations have an `x` side, which `OClauseE` (terms `OT`, no `x`) cannot
   express, so a new clause type runs through `EqProc` (procedure, shape
   invariants) and `EqRust` (the rank construction `rlr_*`). (c) A frontend
   theorem that KM's clauses with loop atoms and these instances have the
   source's models. Several thousand lines; this session did the parts that
   do not depend on it (the rewrite completion is ingredient (a)'s Eq case
   for loops at Skolem terms).

   **The minimal engine change that would make the merge-role theorems of
   section 4.46 apply to KM's own run** (proposed, not made): on the CB
   route, when a role with loops in KM's clause set (Self, reflexive or
   irreflexive axioms) or one of its super-roles occurs in a clause with an
   equation in the head, give the engine Lean's `FrontSelfQ.elimQ` of the
   clause set instead of the clauses with loop atoms: (i) for every clause
   and every set `T` of its neighbour variables the instance with `T` sent
   to `x`, an instance whose head equation has both sides sent to `x` left
   out; (ii) every loop `R(x, x)` replaced by a fresh concept `R_self(x)`;
   (iii) a head equation with one side sent to `x` replaced by the head
   atom `E(x, t)` of a fresh role `E`; (iv) the clauses
   `E(x,z) ∧ B(z) → B(x)`, `E(x,z) ∧ R(x,z) → R_self(x)`,
   `E(x,z) ∧ R(z,x) → R_self(x)` for every concept and role,
   `E(x,z₁) ∧ E(x,z₂) → z₁ ≈ z₂` and `E(x,z) → E(z,x)`. The place is a
   pass over the clause list between the clausifier and the engine on the
   CB route (where the clauses for `cb_source`/orchestrate are assembled),
   not preprocess.rs; the cost is `2^k` instances for a clause with `k`
   neighbour variables (`k ≤ n + 1` for `≤ n`). With it,
   `km_selfQ_*` and `km_sriqgxq_*` are statements about KM's run.

   **Still open, in order**: item 1 (one of the two routes above); number
   restrictions with nominals (H5); true equality literals (H3) and
   ground-context Hyper with Skolem terms; Self with nominals, identity or
   negative assertions, or number restrictions with individuals; the other
   closure fields of the renamed KM state (Eq into equations, Factor, Succ,
   Pred against `EqRust`'s rank, `hcomp` of `km_closed_supR_ord`); the
   engine-state conditions owned by `goal/cb-refine`.

32. Thirty-third session (section 4.49): item 1 done by the engine change
   (the `selfq` pass hands the engine `elimQ` when no loop-role set meets
   `LoopOK`; `SelfQRust` checks the Rust output against Lean's `elimQ` on 27
   probes; `SelfQRoute` proves both branches exact), and the `hcomp` item
   done for the `EqPred` fields: `LoopRwOrd.km_closed_supR_rlr` and
   `LoopRwEq.km_closed_rlr` (the renamed KM state is `EqPred.Closed` for
   `EqRust`'s rank, given KM's closure under its Eq rules and Factor). No
   counterexample (100 Self probes and `s33_probes/k1`–`k7` agree with
   HermiT). Not done, and why: the Lean model of the run is still the
   model's saturation, not engine.rs (owned by `goal/cb-refine`); the
   renamed-state result covers the `EqPred` fields, not `EqGlobal.ClosedE`'s
   Succ and Pred against `EqRust`'s rank; the pass is not applied in the
   certificate modes and on inputs outside `elimQ`'s language (individuals,
   equations with `x`: 7 corpus files with Self keep the unproved run on
   loop atoms there).

   **Still open, in order**: number restrictions with nominals (H5); true
   equality literals (H3) and ground-context Hyper with Skolem terms; Self
   with nominals, identity or negative assertions, or number restrictions
   with individuals (the two-copy model breaks nominal singletons: a Skolem
   successor equal to its nominal element must stay in the nominal's copy,
   while a loop at that element must go to the other copy; a merge-role or
   ground-context argument is needed); the `EqGlobal` Succ/Pred fields of
   the renamed state; the engine-state conditions owned by `goal/cb-refine`.

33. Thirty-fourth session (section 4.50): at-least restrictions with an ABox
   end to end on the ground route (`AtLeastGround`: inequation clauses
   dropped, by a copy model; `ComposedXN`: in the router), with the engine
   change `ineqdrop.rs` that makes KM's ground run the run of the theorem.
   No counterexample (`s34_probes/a1`–`a14` agree with HermiT; over all 398
   probe files the pass applies on 9, all in `s34_probes`, and leaves every
   other input unchanged; the `nominals` route's differences from HermiT
   elsewhere are refusals and the known HermiT 1.4 misses with equivalent
   roles and chains, unchanged; log `$HOME/tmp/cb-algorithm/s34/probes_all.log`). The data-property
   test failures come from 2703625f (section 4.50, "Tests"); not fixed.
   **Still open, in order**: at-most restrictions, functionality and
   left-hand at-least restrictions with individuals, and every number
   restriction with TBox nominals (H5 proper: merging in the ground
   context, `x ≈ o` atoms, Eq and Nom, `K + K''` extra nominals); at-least
   restrictions with negative nominals (DL8 inert, `NomNeg`) and with an
   RBox of chains (marker encoding composed with `trQA`); true equality
   literals at elements (H3) and ground-context Hyper with Skolem terms;
   Self with nominals, identity or negative assertions, or number
   restrictions with individuals; the `EqGlobal` Succ/Pred fields of the
   renamed state (LoopRwEq); the selfq pass's admitted language (7 corpus
   Self files); the router fix for kept value singletons.

34. Thirty-fifth session (sections 4.51, 4.52): the data-property regression
   of 2703625f fixed by guarded local singletons (frontend `SingletonMode`,
   reader `localized_value_singletons`), proved exact for fully decided
   values (`DataSingLocal.local_subsumption_iff`) and for the probe value
   (`fresh_subsumption_iff`); 62 of 62 data-property tests pass. At-least
   restrictions with negative nominals end to end (`AtLeastNomNeg`,
   `ineqdrop` drops inert DL8). Engine finding: asymmetric two-neighbour
   bodies lose one Hyper assignment (worked around; owned by
   `goal/cb-refine`). Not covered by a theorem: a value whose only undecided
   relation is to the probe value (localized by the frontend, `t5` of
   `data_properties_cli`), and the link of the two-sorted language to KM's
   clause stream.
   **Still open, in order**: at-most restrictions, functionality and
   left-hand at-least restrictions with individuals, and number
   restrictions with TBox nominals of positive polarity (H5 proper: merging
   in the ground context, `x ≈ o` atoms, Eq and Nom, `K + K''` extra
   nominals); at-least restrictions with an RBox of chains or transitivity
   (marker encoding composed with `trQA`); undecided values on the CB route
   (`s29_probes/v1`, `v2`, `v4`: the nominal of `DataSing` on the `nominals`
   route); the Hyper finding of section 4.51; true equality literals (H3)
   and ground-context Hyper with Skolem terms; Self with nominals, identity
   or negative assertions, or number restrictions with individuals; the
   `EqGlobal` Succ/Pred fields of the renamed state (LoopRwEq); the selfq
   pass's admitted language (7 corpus Self files).

35. Thirty-sixth session (sections 4.53, 4.54): at-least restrictions with
   an RBox of chains and transitivity and an ABox end to end
   (`AtLeastSRI`) and in the router (`ComposedXS`); the DL8 check of
   273d63b5 was unsound (`{o}(a)` let through, `s36_probes/p1`) and is
   replaced by the Lean condition `NomShrink.SafeC`/`SafeF`, which also
   admits KM's definer shapes for negative nominals (hasValue and
   conjunction on the left). Why H5 proper was not started: every case
   left (at-most and functionality at an individual, `≥ n r.B ⊑ A` with
   role assertions, positive nominals) needs a Skolem term of an
   individual merged with an individual or two individuals merged in the
   ground context (probe-level argument: `A ⊑ ∃r.B`, `≥ 2 r.B ⊑ ⊥`,
   `A(a)`, `r(a,b)`, `B(b)` is consistent only with `f(a) = b`, so no copy
   or shrink model avoids equality); that is the equational ground model
   (`EqFlat`/`EqPred` over ground terms) plus the forest with merged
   successors and Nom, a multi-session construction.
   **Still open, in order**: H5 proper (equality in the ground context:
   merging, `x ≈ o` atoms, Eq and Nom, `K + K''`); complement definers of a
   nominal (`n3`, `n5`: the excluded middle `→ Q(x) ∨ N(x)` with `Q` read
   in another body needs a growing shrink); complex class assertions with
   an RBox; the probe-value-only undecided case (`t5`) and the link of the
   two-sorted data model to KM's clause stream; H3 and ground-context Hyper
   with Skolem terms; Self with nominals, identity, negative assertions or
   number restrictions with individuals; the `EqGlobal` Succ/Pred fields
   of the renamed state (LoopRwEq); the selfq pass's admitted language
   (7 corpus Self files).

36. Thirty-seventh session (section 4.55): complex class assertions with an
   RBox end to end (`AtLeastSRIC`) and in the router (`ComposedXSC`). Probes
   `s37_probes/k1`–`k10` agree with HermiT on the default and `nominals`
   routes; `ht_full` answers `k2` and `k10` wrongly ("consistent"), a
   hypertableau-route bug left to the `konclude-*` branches. Why the
   complement definers of nominals (`s35_probes/n3`, `n5`) were not done:
   KM writes `¬{o}` as `Q` with `Q(x) ∧ N(x) → ⊥` and `→ Q(x) ∨ N(x)`;
   after the shrink of `N` to `{o}` the second clause forces `Q` to grow on
   the removed elements, and `Q` is read in other definer bodies
   (`B(x) ∧ Q(x) → Q_1(x)` in `n3`, `Q_2 ∧ Q_3 → Q_1` in `n5`), so every
   definer above it must be recomputed from its definition. That is the
   source-level argument of `AtLeastNomNeg` (reduct, shrink, Skolem
   expansion), which already covers `n3` and `n5` as sources
   (`SrcAtlNeg`); what is missing is either a clause-level recomputation
   theorem over KM's definer system, or a source-level polarity flag from
   the frontend to `ineqdrop` (the pass sees clauses only).
   **Still open, in order**: H5 proper (equality in the ground context:
   merging, `x ≈ o` atoms, Eq and Nom, `K + K''`); complement definers of a
   nominal (above); complex class assertions on the Self routes
   (`GroundSelfSRI` keeps `AtomicAB`); the probe-value-only undecided case
   (`t5`) and the link of the two-sorted data model to KM's clause stream;
   H3 and ground-context Hyper with Skolem terms; Self with nominals,
   identity, negative assertions or number restrictions with individuals;
   the `EqGlobal` Succ/Pred fields of the renamed state (LoopRwEq); the
   selfq pass's admitted language (7 corpus Self files); the `ht_full`
   bug of `k10`.

37. Thirty-seventh session, second part (section 4.56): H5 proper started:
   the candidate model of the ground context with merging
   (`GroundEq.ground_eq_model`, `nv_ground_merge`: `f(a)` merged into `b`),
   on `EqPred.pred_model_red`, and step 2, Hyper at the individuals
   (`geq_hyper`, `nv_geq_hyper`); probes `x1`–`x6` show that KM handles the
   Eq-produced role atom (no engine bug); the link of KM's ground state to
   the encoded clauses for Eq (`GroundEqKM.encClosed`,
   `km_ground_eq_model`, `nv_km_merge`); the Hyper part of the link is open
   (KM's order read from calc.rs; why the encoding breaks the transfer and
   three ways on, section 4.56); step 3 has a handover there. Steps 3–5 of the plan of section
   4.56 are open (the forest below irreducible Skolem terms; the `y ≈ o`
   interface; rule soundness, run and readout; individual merges).
   Complement definers of nominals (item 36) were not started; what was
   found: KM's `polarity_definers` pass (docs/NOMINALS-CB.md section 11)
   already removes the excluded middle `→ Q ∨ N` when `Q ≡ ¬N` occurs in
   bodies only in its definition and in complement constraints, and after
   that the clauses would pass `NomShrink.SafeC`. On `n3` it declines
   because of the backward clause `B(x) ∧ Q₂(x) → Q₁(x)` of the conjunction
   definer `Q₁ ≡ B ⊓ ¬{o}`, which KM emits although `Q₁` occurs only
   positively (filler of `≥ 2 r`); on `n5` because of `Q₂ ∧ Q₃ → Q₁` for
   `¬{a, o} = ¬{a} ⊓ ¬{o}`. Two routes: a clause-level grow-and-shrink
   theorem where `Q` and the definers above it grow on the removed
   elements of `N` (least fixpoint over clauses at `x`), or a
   Plaisted–Greenbaum step that drops backward clauses of definers that
   occur only positively, after which the existing polarity pass and
   `SafeC` apply.
38. Forty-first session (sections 4.56, 4.57): the router gap closed in the
   open: sources with number restrictions and nominals, negative or
   identity assertions, or an at-most restriction with an RBox are now
   declined (`ComposedXD`; KM's Rust router sends them to its nominal
   portfolio, where the CB engine is the fallback and answers two of 21
   probes, all right). H5 merges: KM's merge equations read from its ground
   state; the locality invariant up to merge classes holds on KM's whole
   run (`GroundEqMerge.linv3_ksat`). Open: the model with merged
   individuals (the per-clause invariant of the forty-first handover), the
   encoding, dropping `NoIndK`.
39. Forty-second session (section 4.56): merges in non-unit clauses. KM's
   runs (632 dumps) produce literals that join two individuals merged only
   conditionally, Factor among the rules, but each is justified by merge
   clauses whose individual-level side literals sit in its own clause; the
   justification invariant holds on KM's whole run (`GroundEqJust.jinv_ksat`)
   and gives the property the merged model needs (`jinv_prod`). Open: the
   model with merged individuals, the encoding, dropping `NoIndK`.
40. Forty-third session (section 4.56): the ground context's candidate
   model with merged individuals, built on KM's atoms (`GroundEqN.model_n`,
   `GroundEqNK.km_model_n`), with a productive equation for every reducible
   term, and Hyper at the individuals (`GroundEqNHyp.km_geq_hyperN`); new
   order condition `SymMono`, realised by `GroundEqNRank.glrS`. Found: KM
   never gives the successor context of a Skolem term of a merged
   individual the facts of its representative (probe `s43_probes/p1c`); no
   wrong answer (9 probes agree with HermiT). Open: which Skolem terms the
   joined model may use (KM's function-major Skolem ids), the joined model,
   dropping `NoIndK`.

41. Forty-seventh session (sections 0, 4.58–4.60): the coverage list by
   input feature (section 0, with corpus and probe counts and the scripts
   in `tools/cb_differential/s47_coverage`); positive nominals with an
   ABox now on the positive route (`ComposedXP`, 52 corpus inputs, were
   silently vacuous); complex class assertions without number restrictions
   on KM's ground run (`ComposedXC`, 27 inputs, were silently vacuous);
   inert data erased (`DataInert`), and inert data in KM's unsorted
   abstraction (`DataInertX`, 42 inputs covered). Covered now 1,217 of
   1,708 admitted corpus inputs, declined 79, open 412. No engine bug (15
   probes, all agree with HermiT).

   **Handover for the next session (written at the end of the
   forty-seventh), in order of the inputs affected:**
   (1) *Data (395 open).* Done in the second part of the session: inert
   data without individuals (42, section 4.61). Next: (1a) the 73 inert
   inputs with individuals run on the sort encoding of `sorts.rs`
   (marker `D`, `⊤ ⊑ C` relativised to `¬D ⊑ C`, sort clauses, partly
   released by `inert_sorts.rs`): model the pass on `SrcX` (the sorted
   source) and prove that a model of the sorted source restricted to its
   `¬D` elements, with the data roles emptied, is a model of the unsorted
   one, and conversely (`D` empty); then `DataInertX` applies. (1b) The 322
   inputs that force values: the abstraction's one-sorted models against
   the two-sorted real models (`DataValueSingletonElision`, `DataSingLocal`
   give the reading for decided values; undecided values and `t5` open),
   again through the sort encoding when individuals are present.
   (2) *Number restrictions with nominals, identity or negative assertions
   (46), at-most with an RBox and an ABox (21).* Both declined openly.
   Breakdown of the 46 (polarity scan): 30 have at-most restrictions,
   identity or negative assertions and nominals of both polarities (full
   SHOIQ ABoxes), 4 at-most with positive nominals, 3 at-most with identity
   and no nominal, 5 at-least with positive nominals (2 with identity, 3
   without), 3 at-least with identity and mixed nominals, 1 at-most with
   mixed nominals; **none** is at-least with negative nominals only, so
   putting `AtLeastNomNeg` (section 4.52) into the router gains no corpus
   input. The first step with inputs is H5 with identity assertions
   (`DifferentIndividuals`, `SameIndividual` on the `.eq` route: the
   merged ground model of section 4.56 with `ind a ≠ ind b` as a ground
   clause), then H5 with an RBox (21), then H5 with TBox nominals and H3.
   (3) *Self with nominals or identity, or with X and individuals (12);
   Self with complex assertions and an RBox (3).* For the 3: generalise
   `GroundSelfSRI` from `AtomicAB` to `ABoxOK` as `AtLeastSRIC` did for
   `AtLeastSRI`.
   (4) Cross-cutting: run conditions of `.pos`/`.posA` (`PosRunOK`) from
   the engine, the certificate wire with `TuneOKN`, r-Pred of hypothesis
   consequences, `LoopRwEq` Succ/Pred fields, the selfq language, the
   engine follow-ups of the forty-fourth handover.

42. Forty-eighth session (sections 0, 4.62, 4.63): inert data with
   individuals through KM's sort encoding (`DataSortX`: the `¬D` part of a
   model of the sorted source is a model of the erasure; 40 corpus inputs
   covered, 35 on declined routes); forced data without counted data roles
   against the real two-sorted semantics (`DataRealX`, under the
   datatype-map conditions `Realize` and `DtSound`; 20 corpus inputs). The
   data rows are now counted on the sorted source, which moves 293 data
   inputs from "open" to "declined" (the router declines the sorted
   source). Covered 1,277 of 1,708, declined 372, open 59. No engine bug:
   probes `e1`–`e5` and the 60 newly covered corpus inputs agree with HermiT
   wherever both answer (three KM resource refusals on the CB-only route,
two inputs HermiT cannot read; sections 4.62, 4.63).

   **Handover for the next session (written at the end of the
   forty-eighth), in order of the inputs affected:**
   (1) *At-most restrictions with an RBox and an ABox* are now the largest
   declined group: 118 corpus inputs (21 object-only, 11 inert data, 86
   forced data; in the data ones the at-most is mostly
   `FunctionalDataProperty` and the RBox `SubDataPropertyOf`). Next: H5
   (`.eq`, section 4.56) with an RBox, starting with RBoxes whose only
   inclusions are between data roles (they never meet an object at-most).
   (2) *Number restrictions with nominals or identity* (46 object-only,
   22 + 2 inert data, 163 forced data; breakdown of the forced ones:
   nominals and identity 85, nominals 56, identity only 22). Task 3 of this
   session (H5 with `DifferentIndividuals`/`SameIndividual`: the merged
   ground model of section 4.56 with `ind a ≠ ind b` as a ground clause)
   was not started.
   (3) *Data still open* (42): forced data in TBox-only inputs (35; KM runs
   the unsorted abstraction there; a theorem needs the restriction of
   `DataRealX` without `D`, or a proof that `⊤` axioms on data nodes are
   harmless when data roles are only forced), counted data roles on `.eq`
   (6: value singletons with H5), Self with an ABox (1). `Realize` and
   `DtSound` for KM's datatype map in general (XSD numeric intervals,
   strings, finite datatypes, `DataOneOf`, facets): proved for the probe's
   integers only; a Lean model of `datatypes.rs`'s map with a Helly lemma
   for the numeric hierarchy would discharge them for the 20 inputs.
   (4) Cross-cutting, unchanged from item 41 (4).

43. Forty-ninth session (sections 0, 4.64–4.66): at-most restrictions with
   an RBox and an ABox on KM's run with equality (`.eqS`, `GroundEqSRI`,
   `ComposedXH`; 37 corpus inputs, were declined); `DifferentIndividuals`
   with number restrictions (`.eqD`, `GroundEqDiff`, `ComposedXJ`; 5 inputs
   under the run condition `NoIndK`); KM's datatype map for its XSD types
   (`XsdMap`: `Realize` and `DtSound` from clause-list properties checked on
   KM's output; 30 of the 33 covered forced-data inputs no longer need the
   conditions). Covered 1,319 of 1,708, declined 258, open 131 (72 of the
   open are counted data roles whose sorted source the router now takes).
   `vs_hermit.py` without transitive closure. No engine bug.

   **Handover for the next session (written at the end of the
   forty-ninth), in order of the inputs affected:**
   (1) *Counted data roles with forced data* (72 on `.eqS`, 6 on `.eq`):
   `DataRealX` merges data nodes with equal values, which a counted data
   role forbids. Next: read data functionality on the sorted source as a
   number restriction over the data role and show that a model of the
   sorted source can choose pairwise different values for the data
   successors a `≤ n` counts (values are plentiful in every type of
   `XsdMap` except `boolean` and `DataOneOf`), so the merge is never forced;
   or keep distinct data nodes distinct (`realR` injective on the nodes
   under one object).
   (2) *Number restrictions with nominals or negative assertions* (43
   object-only, 163 forced): unchanged from item 42 (2); `SameIndividual`
   with number restrictions (renaming `RepOK` composed with `.eqS`).
   (3) The run condition of `.eqD` (`NoIndK` with role assertions) from the
   engine: KM could report whether its final ground state has an
   equation with an individual on its larger side; or prove `.eqD` with the
   `a ≈ b → ⊥` clauses inside the run (`TuneOKN`, merged individuals).
   (4) Data still open (42, item 42 (3)); the 3 datatype-map failures of
   section 4.66 (patterns, one-literal `DataOneOf`, language tags).
   (5) Five CB-only resource refusals (three memory, on inputs over
   50 MB; two time, on small ones: ore_ont_3250, 38 KB, and 11157: "worker engine exceeded its time limit" on `--route nominals`
   while HermiT answers in about 1 s; the default route answers correctly):
   a performance problem of the nominal CB engine with at-most
   restrictions, an RBox and `DifferentIndividuals`, not a wrong answer.
   (6) Cross-cutting, unchanged from item 41 (4).

44. Fiftieth session (sections 0, 4.67–4.70): counted data roles in the
   forced-data theorem (`DataRealX`: functionality, at-most, at-least of at
   most one; 77 corpus inputs, were open); at-most with an RBox and complex
   class assertions (`.eqSC`, 8; also the honest route for the 11 forced
   inputs counted on `.eqS` before); `DifferentIndividuals` with complex
   class assertions (`.eqDC`, 9 more under the run condition, and the 2
   counted on `.eqD` before) and the Lean proof that KM's `a ≈ b → ⊥`
   clauses never fire under the run condition (`GroundEqDiffRun`); KM's
   linear-form datatype clauses (`DataRealXA`, `XsdMap2`; 45 of the 50
   inputs that failed the check of section 4.66 now pass). Covered 1,413
   of 1,708, declined 240, open 55. No engine bug: all 93 newly covered inputs against HermiT, no disagreement (section 4.70).

   **Handover for the next session (written at the end of the
   fiftieth), in order of the inputs affected:**
   (1) *Data still open* (36): forced data in TBox-only inputs (35; KM runs
   the unsorted abstraction there; needs the restriction argument of
   `DataRealX` without `D`, or a proof that `⊤` axioms on data nodes are
   harmless when data roles are only forced), Self with an ABox (1).
   (2) *Number restrictions with nominals or negative assertions* (43
   object-only, most of the 161 declined forced-data inputs): unchanged
   from item 42 (2). `SameIndividual` with number restrictions (10 forced
   inputs): compose `RepOK` with `.eqSC`/`.eqDC`.
   (3) *The run condition of `.eqD`/`.eqDC`* (14 inputs): run the
   invariants (`kinv_step`, `jinv_step`, `shInv`) on `runKD` of
   `GroundEqDiffRun` (a fixed point of `roundKD` is one of `roundK`, so the
   closure lemmas apply as they are), use the merged model of
   `GroundEqModelN` (it satisfies the body-free clauses, which include the
   `a ≈ b → ⊥` ones), and state soundness for the models that keep the
   pairs apart (`GroundEqSound`'s step lemmas quantify over all models of
   `O, A`; a pointwise version is needed). Probe
   `s50_probes/c5` (a merge into a `DifferentIndividuals` pair): KM answers
   right on both routes.
   (4) Exact cardinalities on data roles in equivalences (2: 14379, 10109):
   distinct values for distinct data nodes under one object (`realR`
   injective there; values are plentiful except in `boolean` and finite
   ranges). Datatype map with type names at negative polarity (4410, 2837,
   8666) and facets (15682).
   (5) CB-only resource refusals: unchanged in kind (worker time or memory
   limits, never a wrong answer); see section 4.70's check.
   (6) Cross-cutting, unchanged from item 41 (4).

45. Fifty-first session (sections 0, 4.71): a per-input recount with the
   blocking feature of every declined and open input and KM's Rust route
   for each (table at the top of section 0); `DifferentIndividuals` with
   merged individuals, the run condition of `.eqD`/`.eqDC` gone
   (`GroundEqDiffN`, `ComposedXO`); `SameIndividual` with number
   restrictions and no nominals (`.eqSm`, `.eqSmC`; 10 forced-data inputs,
   were declined). Correction: ore_ont_9422 (asymmetric role, inert data)
   was counted covered. Covered 1,412 → 1,422 of 1,708, declined 235 → 225,
   open 61; no covered input rests on a run condition any more. No engine
   bug.

   **Handover for the next session (written at the end of the
   fifty-first), in order of the inputs affected:**
   (1) *Positive nominals with number restrictions* (204 declined: 72
   without identity, 65 with `DifferentIndividuals`, 66 with
   `SameIndividual`, 1 with a negative assertion; 191 with an object
   at-most restriction). This is H5 with TBox nominals: a clause
   `A(x) → r(x, a)` fires at Skolem elements, so the ground context gets
   role atoms from tree elements to individuals and merges of Skolem terms
   into individuals (the NI case). The pieces that exist: the positive route
   (sections 4.38, 4.58: nominals by labels), the merged model
   (`km_eq_modelN`, section 4.56), input clauses of equations between
   individuals (`GroundEqDiffN`). A first step that is smaller: the 13 inputs
   without an object at-most restriction (9 with at-least restrictions
   only, 4 with data at-most only), where no merge involves a nominal.
   (2) *Forced data without individuals* (31 open): KM runs the unsorted
   abstraction; needs the restriction argument of `DataRealX` for the
   TBox-only case (a data node of the abstraction can copy the object
   structure of one object, so `⊤` axioms hold there too).
   (3) *Self with individuals and X, nominals or identity* (19), DL-safe
   rules and keys (13), asymmetric or disjoint object properties (11, not in
   `SrcX`), Self with complex class assertions and an RBox (3), exact data
   cardinalities in equivalences (2: distinct values for distinct data
   nodes under one object), forced data with Self and an ABox (1).
   (4) Cross-cutting, unchanged from item 41 (4); the published route
   theorems are not yet the ones the certificate wire refers to.

46. Fifty-second session (sections 0, 4.72): positive nominals with object
   at-most restrictions read and probed (Nom rule; eleven NN probes agree
   with HermiT where KM answers; the CB-only route does not finish on
   `≤ 2` into a nominal with forced predecessors, `s52_probes/min/m3`, an
   equality blow-up, no wrong answer, no engine change); a syntactic split
   of the 193 declined inputs (99 cannot trigger Nom, 94 can); forced data
   without individuals proved (`DataTBoxX`: the unsorted abstraction has the
   real answers). Covered 1,422 → 1,448, declined 225, open 61 → 35.

   **Handover for the next session (written at the end of the
   fifty-second), in order of the inputs affected:**
   (1) *Positive nominals with number restrictions* (204 declined). Start
   with the 99 inputs of `nnrisk193.txt` with `risk: False`: no at-most
   counts edges from anonymous elements into a nominal, so KM's run never
   fires Nom; what is needed is H5's merged model (`km_eq_modelN`) with
   tree elements that carry role atoms into individuals (the positive
   route's labels, section 4.38) and merges `f(x) ≈ o` of a tree element's
   Skolem successor into an individual (functional roles at tree elements
   pointing to a nominal). The 94 with risk need the Nom rule's completeness
   (the paper's labels; KM's per-firing blocks would have to be related to
   them) and, in practice, a CB engine that terminates on `min/m3`.
   (2) The CB-only route on the 43 object-only declined inputs: `km43.log`
   has 24 of 43; the rest of the run was still going.
   (3) As item 45 (3): Self with individuals and X (19), DL-safe rules and
   keys (13), asymmetric or disjoint roles (11), Self with complex class
   assertions and an RBox (3), exact data cardinalities in equivalences (2),
   forced data with Self (2: with an ABox, and ore_ont_9240 without), the
   four datatype maps outside `XsdMap2` (ore_ont_3685, 9054, 12653, 1618).
   (4) Cross-cutting, unchanged.

47. Fifty-third session (sections 0, 4.73): the 99 inputs where Nom cannot
   fire. Proved: the model with merges and nominals (`redirectE_model`),
   the checked test (`noNN`, `noNN_sound`), its use on KM's clauses
   (`hcnt_trQG`, `eshape_trQG`, `nn_trQG`, `km_noNN_model`), and the
   positive route as an instance (`realEOK_of_posRun`), each with a
   non-vacuity witness. Not proved: the obligations `RealEOK0` and the
   anonymous-atom invariant from KM's closure conditions for contexts with
   equality next to individuals. Coverage unchanged (1,448 / 225 / 35).
   Empirical: 45 smallest of the 99, no wrong answer (CB-only: 38 agree,
   7 time-outs; default: 44 agree, HermiT times out on one).

   **Handover for the next session (written at the end of the
   fifty-third), in order:**
   (1) *The local step with individuals.* Instantiate `EqPred` (or
   `EqPredC`, canonical encodings as in the ground context) over the terms
   `x`, `y`, `f_i(x)` and the individuals, with the predicate symbols of
   `EqGlobal.PS` (ground atoms `B(o)`, `R(x, o)`, `R(o, x)` are predicate
   atoms over the term `o`); generalise `EqGlobal.hyper_local` to neighbour
   targets among these terms; read off `RealE.nx` from the normal form and
   `RealE.V` from the candidate valuation; derive `RealEOK0.loc`.
   (2) *The tree.* `EqGlobal.nodeFrom`/`GroundEqForestN` with such nodes
   below the ground context, giving `rep`, `parOK`, `yOK`, `ifc`, `gnd`;
   the predecessor `y` of a child of an individual `o` against the term `o`
   (keep `R(y, x)` and `R(o, x)` in step, or rewrite `y` to `o` in such
   contexts).
   (3) *The run invariant* `hro`/`hri` of `km_noNN_model`: ground role atoms
   in tree contexts arise only from Eq on `f_i(x) ≈ o` with `{o}(f_i(x))`
   (a nominal filler) and from role inclusions; on the 74 inputs without
   forward counting of filler roles (`strong.py`) no other merge into an
   individual happens, so they are the first target; the 25 others also
   merge tree successors into individuals by counting at the tree element.
   (4) Then a router route for `noNN` sources, read under run conditions as
   `.pos` is, and the coverage count.
   (5) As item 46 (1)–(4) otherwise.

48. Fifty-fourth session (sections 0, 4.74): the run invariant of item 47
   is false for 42 of the 99 inputs (probes `s54_probes/g1`, `g2`, `g4`: a
   nominal under a universal catches successors along sub-roles; a counted
   role merges a successor or the parent into the individual); KM agrees
   with HermiT on all probes, no engine bug. Corrected test `noNN2`
   (`NomCount2`, checked by `decide`, `km_noNN2_model`); 57 of the 99 pass
   (`s54_coverage/pass57.txt`). Coverage
   unchanged (1,448 / 225 / 35).

   **Handover for the next session (written at the end of the
   fifty-fourth), in order:** item 47 (1)–(4) for the 57 `noNN2` inputs,
   with the run invariant along `Reach2` (section 4.74 sketches its
   argument: role inclusions keep `nr2S`, a caught successor carries only
   roles above its creation role in `dnS`, no merge touches it, no parent
   is caught). The 42 others need the Nom rule's completeness (with the 94
   of item 46 (1)).

49. Fifty-fifth session (sections 0, 4.75): the local step of item 47 (1)
   is proved (`EqLocalInd.loc_of_local`, `local_model`, `loc_of_closed`,
   witnesses `nv_loc_ind`, `nv_local_model`, `nv_loc_closed`). The 57
   `noNN2` inputs stay declined; coverage unchanged (1,448 / 225 / 35).
   The test rejects the probes of session 54 and admits four new
   merge-and-nominal probes (`s55_probes/q1`–`q4`, KM agrees with HermiT).
   The 57 as a set: default 56 agree (HermiT out of memory on 1), CB-only 52
   agree (4 time-outs, 1 abort on a 64 GB allocation, ore_ont_15687).

   **Handover for the next session (written at the end of the
   fifty-fifth), in order:** section 4.75's list 1–5: the tree with
   individual terms (`EqGlobal.nodeOf`/`facts_child` over `IT`, giving
   `rep`, `parOK`, `yOK`, `ifc`, interface supports, `hdne`), ground
   agreement with r-Succ atoms, `inv` with equality, the run invariant as a
   derivation invariant, then the route. Engine follow-up (not a wrong
   answer): the CB-only worker's 64 GB allocation on ore_ont_15687.

## 7. Building and checking

```bash
cd lean
lake build ContextCalculus.CBAlg.RustInstances
```

`#print axioms` for `completeness`, `saturate_fixed`, `closed_of_fixed`,
`unsat_iff`, `entails_iff`, `consistent_iff`, `km_unsat_iff`,
`km_entails_iff`, `km_consistent_iff`, `km_default_entails_iff`,
`km_sequoia_entails_iff`, `completeness0`, `tr_entails_iff`,
`tr_unsat_iff`, `tr_consistent_iff`, and (2026-11-28) `completeness_hyp`,
`completeness0_hyp`, `covers_of_hyp`, `covers_unit`, `covers_partner`,
`covers_pred`, `state_unsat_iff`, `state_entails_iff`,
`state_consistent_iff`, `pol_model_bwd`, `polRun_entails`, `polRun_unsat`,
`polRun_consistent`, `polRun_guarded`, `km_alchi_pol_entails_iff`,
`km_alchi_pol_unsat_iff`, `km_alchi_pol_consistent_iff`:
`[propext, Classical.choice, Quot.sound]`; `tr_guarded`, `perFSetup_wf`,
`pol_model_fwd`: `[propext, Quot.sound]`. Since 2026-11-28 (second
session) also `supPos_valid`, `supNeg_valid`, `factor_valid`, `ineq_valid`,
`hyperE_valid`, `iterate_fixed`, `nv_closed`, `nv_shape`, `nv_completeness`,
`nv_completeness0`, `nv_not_entails`, `nv_sat`:
`[propext, Classical.choice, Quot.sound]`; `holdsE_rwA`, `OF_covers`:
`[propext]`; `layer_choice`, `flat_model`: `[propext, Classical.choice,
Quot.sound]`. Third session: `EqFlat.step`, `pred_model`, `nv_pred_model`,
`node_facts`, `modelE_sat`, `completenessE`, `entailsE_iff`, `unsatE_iff`,
`nv_completenessE`, `nv_entailsE`, `nv_unsatE`, `atLeast_skolem`,
`atLeastRec_iff`, `atMost_iff`, `nv_atLeast`, `nv_trans_marker`,
`nv_forall_marker`: `[propext, Classical.choice, Quot.sound]`;
`atLeast_sound`, `atLeastCl_ineq`, `trans_marker_sound`,
`forall_marker_sound`: `[propext, Quot.sound]`; `functional_iff`:
`[propext]`. Fourth session: `saturateE_fixed`, `closedE_of_fixed`,
`validE_run`, `shapeE_of`, `kmE_unsat_iff`, `kmE_entails_iff`,
`kmE_consistent_iff`, `trQ_entails_iff`, `trQ_unsat_iff`,
`trQ_consistent_iff`, `entailsE_map`, `km_q_entails_iff`, `km_q_unsat_iff`,
`km_q_consistent_iff`: `[propext, Classical.choice, Quot.sound]`;
`trQ_guarded`, `trQ_ineq`: `[propext, Quot.sound]`; `close_model`,
`entails_trans_iff`, `unsat_trans_iff`, `nv_entails_trans`, `eP_wf`,
`nv_kmE_unsat`, `nv_kmE_entails`: `[propext, Classical.choice,
Quot.sound]`. Fifth session: `rlr_ext`, `rlr_ordOK`, `rlr_compat`,
`kmE_entails_iff_eng`, `kmE_unsat_iff_eng`, `kmE_consistent_iff_eng`,
`rustSetupE_wf`, `km_q_rust_entails_iff`, `km_q_rust_unsat_iff`,
`km_q_rust_consistent_iff`, `nv_rust_sat`, `nv_rust_entails`,
`ria_marker_sound`, `nv_ria_sound`: `[propext, Classical.choice,
Quot.sound]`; `closeR_model`, `entails_ria_iff`, `unsat_ria_iff`,
`consistent_ria_iff`, `rO_adm`, `nv_entails_ria`, `nv_ria_entails`:
`[propext, Quot.sound]`; `rA_sound`: `[propext]`. Sixth session:
`bld_sound`, `km_ria_sound`, `bld_comp`, `bld_moves`, `km_ria_lang`,
`nv_bld_sound`, `nv_km_ria_lang`: `[propext, Classical.choice, Quot.sound]`;
`bld_t1`: `[propext]`. Seventh session: `nc_of_rcut`, `km_rep_lang`,
`nv_km_rep_lang`, `c8_no_rank`: `[propext, Classical.choice, Quot.sound]`;
`bld_comp_nc`, `bld_moves_nc`, `repCfg_comp`, `closeAll_model`,
`entails_all_iff`, `unsat_all_iff`, `consistent_all_iff`, `uO_adm`,
`nv_all_entails`: `[propext, Quot.sound]`; `eqv1_nc`, `c8_cut`: `[propext]`
(`decide +kernel`, no `native_decide`). Eighth session: `km_gen_rust_entails_iff`,
`sriq_entails_iff`, `sriq_unsat_iff`, `sriq_consistent_iff`,
`km_sriq_rust_entails_iff`, `markSound_mkS`, `km_sriq_enc_entails_iff`,
`km_sriq_enc_unsat_iff`, `km_sriq_enc_consistent_iff`, `nv_sriq_entails`:
`[propext, Classical.choice, Quot.sound]`; `closeS_model`, `adm_frS`,
`mkS_guarded`: `[propext, Quot.sound]`; `closeR_modelE`, `sNc`, `sAut_eq`: `[propext]`;
`trQG_entails_iff`, `km_qg_rust_entails_iff`, `km_qg_rust_unsat_iff`,
`km_qg_rust_consistent_iff`, `nv_qg_unsat`, `km_sriqg_enc_entails_iff`,
`km_sriqg_enc_unsat_iff`, `km_sriqg_enc_consistent_iff`, `nv_sriqg_unsat`:
`[propext, Classical.choice, Quot.sound]`. Ninth session: `forest_model`,
`ground_complete`, `ground_consistent_iff`, `hyperG_valid`, `predG_valid`,
`entailsA_iff`, `gsaturate_fixed`, `closedGr_of_fixed`,
`gsat_consistent_iff`, `gsat_entails_iff`, `gsat_entailsA_iff`,
`km_ground_consistent_iff`, `km_ground_entailsA_iff`, `abox_consistent_iff`,
`km_abox_entails_iff`, `km_abox_run_consistent`, `km_abox_run_entails`,
`nv_ground_bot`, `nv_ground_consistent`, `nv_abox_run`:
`[propext, Classical.choice, Quot.sound]`. Tenth session: `sigI_model`,
`sep_entails_iff`, `sep_unsat_iff`, `class_consistent_iff`,
`atomic_consistent_iff`, `pos_modelA`, `pos_entails_iff`, `pos_unsat_iff`,
`km_abox_sep_entails`, `km_pos_abox_entails`, `km_pos_abox_unsat`,
`km_atomic_abox_consistent`, `nv_pos_abox`, `nv_atomic_abox`, `src_of_kmA`,
`kmA_of_src`, `sri_abox_consistent_iff`, `sri_abox_entails_iff`,
`km_sri_abox_run_consistent`, `km_sri_abox_run_entails`, `nv_sri_abox`:
`[propext, Classical.choice, Quot.sound]`; `precheck_sound`, `mem_sound`,
`nv_precheck`: `[propext]`. Eleventh session: `model_shrink`,
`nom_consistent_iff`, `nom_entails_iff`, `copy_modelN`,
`diff_consistent_iff`, `diff_entails_iff`, `km_nom_run_consistent`,
`km_nom_run_entails`, `km_nomD_run_consistent`, `km_nomD_run_entails`,
`nv_nom_bot`, `nv_nom_free`, `nv_neg_bot`, `nv_diff_free`:
`[propext, Classical.choice, Quot.sound]`; `trTN_guarded`:
`[propext, Quot.sound]`; `ext_shrink`: `[propext]`. Twelfth session:
`src_of_kmN`, `kmN_of_src`, `nsri_consistent_iff`, `nsri_entails_iff`,
`km_nsri_run_consistent`, `km_nsri_run_entails`, `nv_nsri_bot`,
`nv_nsri_free`, `nv_nsri_entails`, `km_same_run_consistent`,
`km_same_run_entails`, `nv_same_run`: `[propext, Classical.choice,
Quot.sound]`; `quot_consistent_iff`, `quot_entails_iff`, `nv_der_B`,
`nv_inert`: `[propext, Quot.sound]`; `guard_consumer`, `der_inv`,
`der_drop`, `der_no_eq`, `nv_quot`: `[propext]`. Thirteenth session: `rmodel_copy`, `copy_modelS`, `nsriD_consistent_iff`, `nsriD_entails_iff`, `km_nsriD_run_consistent`, `km_nsriD_run_entails`, `nv_nsriD_bot`, `nv_nsriD_free`, `nv_raw_closure`, `stateP_entails_iff`, `stateP_unsat_iff`, `groundP_consistent_iff`, `groundP_entailsA_iff`, `km_composed_consistent`, `km_composed_entails`, `nv_composed_tbox`, `nv_composed_ground`, `nv_nom1_nonuniform`: `[propext, Classical.choice, Quot.sound]`; `nv_raw_unit`, `rbox_closure`, `rawG_valid`, `gext_quot`, `quot_model`, `merge_modelN`, `posnom_consistent_iff`, `posnom_entails_iff`, `nv_nom1_8`: `[propext, Quot.sound]`; `nv_nom1_entails`: `[propext]` (file `$HOME/tmp/cb-algorithm/ax13.lean`). Fourteenth session (file `$HOME/tmp/cb-algorithm/ax14.lean`): `nv_aUniform_strict`, `pos_fconsistentI`, `pos_fentailsI`, `km_composedI_consistent`, `km_composedI_entails`, `nv_composedI_skip`, `nv_composedI_tbox`: `[propext, Classical.choice, Quot.sound]`; `quot_modelS`, `merge_modelNS`, `posnomS_consistent_iff`, `posnomS_entails_iff`, `nv_nom1_8A`, `nv_nom1_not_aUniform`, `fconsistentI_iff`, `fentailsI_iff`: `[propext, Quot.sound]`; `gext_quot_bool`, `nv_nom1_shallow`: `[propext]`. `lake build ContextCalculus` completes (9126 jobs, log `$HOME/tmp/cb-algorithm/full14.log`). Fifteenth session (file `$HOME/tmp/cb-algorithm/ax15.lean`, log `$HOME/tmp/cb-algorithm/s15/full15.log`): `forest_names`, `forest_aUni`, `sync_ctx_of_clauses`, `ground_complete_uni`, `model8A_of_clauses`, `clauses_of_N`, `validN_of_validG`, `posnom_ground_consistent_iff`, `entailsN_iff_fresh`, `posnom_ground_entails_iff`, `gsat_consistentU_iff`, `consistentAU_iff_N`, `nv_ground_uni`, `nv_sync_fails`, `nv_collapsed`, `nv_repN`, `nv_merged_entails`: `[propext, Classical.choice, Quot.sound]`; `fconsistentN_iff`, `fentailsN_iff`, `singleton_consistent_iff`, `singleton_entails_iff`, `nv_not_repOK`, `nv_singleton`: `[propext, Quot.sound]`; `collapsed_diff_inconsistent`, `collapsed_diff_entails`, `forced_singleton`: no axioms. `lake build ContextCalculus` completes (9131 jobs).
Sixteenth session (file `$HOME/tmp/cb-algorithm/ax16.lean`, log `$HOME/tmp/cb-algorithm/s16/full16.log`): `redir_sat`, `redir_conc`, `agree_of_residue`, `nv_sync_not_derivable`, `nv_redir`, `nv_redir_conc`, `nv_agree_residue`: `[propext, Classical.choice, Quot.sound]`. `lake build ContextCalculus` completes (9132 jobs).
Seventeenth session (file `$HOME/tmp/cb-algorithm/ax17.lean`, log `$HOME/tmp/cb-algorithm/s17/full17.log`): `redirect_model`, `inst_sat_redir`, `loc_of`, `loc_of_closed`, `nv_redirect_model`, `inv_of_closed`, `locO_of_closed`, `hyper_sat_gen`, `nv_inv_closed`: `[propext, Classical.choice, Quot.sound]`; `okN`: `[propext, Quot.sound]`. `lake build ContextCalculus` completes (9137 jobs).
Eighteenth session (file `$HOME/tmp/cb-algorithm/ax18.lean`, log `$HOME/tmp/cb-algorithm/s18/ax18.log`): `local_satG`, `produced_suppG`, `ifc_of_pred`, `ground_step`, `ground_forest`, `locOG_of_closed`, `nv_ground_step`, `nv_ground_forest`, `nv_locOG`, `star_of_supp`, `invCl_of_rules`, `hyper_sat_supp`, `inv_of_rules`, `nv_inv_rules`: `[propext, Classical.choice, Quot.sound]`; `ground_tree`: `[propext, Quot.sound]`; `nv_locOG_body`: `[propext]`. `lake build ContextCalculus` completes (9141 jobs).
Nineteenth session (file `$HOME/tmp/cb-algorithm/ax19.lean`, log `$HOME/tmp/cb-algorithm/s19/ax19.log`): `sat_mapC`, `closedMaximal_of_join`, `iface_sat`, `root_ground_rank`, `root_ground`, `root_ground_paper`, `rootV_good`, `root_forest`, `root_groundX`, `join_SG`, `nv_root_ground`, `nv_push_needed`: `[propext, Classical.choice, Quot.sound]`; `ann_down`: `[propext, Quot.sound]`. `lake build ContextCalculus` completes (9143 jobs).

Twentieth session (file `$HOME/tmp/cb-algorithm/ax20.lean`, log `$HOME/tmp/cb-algorithm/s20/ax20.log`): `ground_stepG`, `ground_forestG`, `rootG_good`, `ground_forestB`, `root_forestB`, `loc_of_clB`, `inv_of_rulesB`, `realOK_of_forest`, `forest_model`, `forest_sat`, `deliverG`, `ground_forestD`, `posnom_model`, `nv_old_not_lower`, `nv_no_supp_c1`, `nv_root_forestB`, `nv_realOK`, `nv_forest_sat`, `nv_posnom_model`, `nv_deliverCl`, `nv_deliver`: `[propext, Classical.choice, Quot.sound]`; `termMajor_of_lv`, `ifcX_not_lower`: `[propext, Quot.sound]`; `ifcB_lower`, `real_gnd_ifc`, `upB_ng`: `[propext]`. `lake build ContextCalculus` completes (9147 jobs, log `$HOME/tmp/cb-algorithm/s20/full20.log`).

Twenty-first session (file `$HOME/tmp/cb-algorithm/ax21.lean`, log `$HOME/tmp/cb-algorithm/s21/ax21.log`): `iface_sat_cut`, `root_ground_cut_rank`, `root_ground_cut`, `pushCut_of_rsucc`, `pushCut_of_pushOK`, `root_ground_rsucc`, `root_groundX_rsucc`, `nv_root_ground_rsucc`, `nv_rsucc_needed`, `deliverG`, `coversG_of_pred`, `deliverCl_of_pred`, `posnom_model`, `nv_deliverCl`, `nv_deliver`, `nv_deliverCl_pred`, `inv_full`, `hyperCl_of_full`, `inv_of_rulesB_full`, `realOK_of_forest_full`, `posnom_model_full`, `nv_inv_full`, `nv_not_hyperCl`: `[propext, Classical.choice, Quot.sound]`; `upB_injOn`: `[propext]`. `lake build ContextCalculus` completes (9151 jobs, log `$HOME/tmp/cb-algorithm/s21/full21.log`).

Twenty-second session (file `$HOME/tmp/cb-algorithm/ax22.lean`, log `$HOME/tmp/cb-algorithm/s22/ax22.log`): `mono_of_steps`, `starOK_of_later`, `rsuccClS_of_run`, `hyp_prem`, `inv_fullS`, `rsuccPushCl_of_run`, `gsupp_of_hyp`, `gsupp_ann_of_rsucc`, `gsupp_all`, `root_ground_gsupp`, `gsupp_mapC`, `root_suppQ`, `hgs_of_root`, `inv_of_rulesB_fullS`, `realOK_of_forest_fullS`, `posnom_model_fullS`, `nv_rsuccCl_lost`, `nv_cover_replaced`, `nv_posnom_readout`: `[propext, Classical.choice, Quot.sound]`; `posnom_readout`: no axioms. `lake build ContextCalculus` completes (9153 jobs, log `$HOME/tmp/cb-algorithm/s22/full22.log`).

Twenty-third session (file `$HOME/tmp/cb-algorithm/ax23.lean`, log `$HOME/tmp/cb-algorithm/s23/ax23.log`): `resA_validB`, `instR_validB`, `inst_validB`, `inv_validB`, `pred_validB`, `entailsNom_of_validB`, `not_consistentNom_of_validB`, `posnom_entails_iff`, `posnom_consistent_iff`, `nv_chain`, `nv_entails_iff`, `nv_not_entails_iff`, `nv_consistent_iff`, `fired_before`, `subsumed_at`, `hyperCl_of_fair`, `predArr_of_fair`, `nv_hyperCl_of_fair`, `nv_unfair`, `predG_step_validB`, `rpred_step_validB`, `hyperFull_step_validB`, `loc_step_validB`: `[propext, Classical.choice, Quot.sound]`; `eq_cn_validB`, `eq_out_validB`, `nomEq_validB`, `nomSelf_validB`, `nomX_validB`, `run_validB`: `[propext, Quot.sound]`. `lake build ContextCalculus` completes (9157 jobs, log `$HOME/tmp/cb-algorithm/s23/full23.log`).

Twenty-fourth session (files `$HOME/tmp/cb-algorithm/s24/ax_a.lean`, `ax_b.lean`): `ifc_of_predK`, `ground_forestK`, `inv_fullK`, `posnom_model_fullK`, `provSupp_of_deliv`, `predK_step_validB`, `rpredK_step_validB`, `posRun_model`, `posRun_entails_iff`, `posRun_consistent_iff`, `pos_entails_iff`, `pos_consistent_iff`, `km_posnom_entails`, `km_posnom_consistent`, `posS_entails_iff`, `posS_consistent_iff`, `km_posnomS_entails`, `km_posnom_sroiq_entails`, `km_posnom_sroiq_consistent`, `nv_predK_not_predG`, `nv_provSupp_needed`, `nv_ifc_predK`, `nv_posnom_model_fullK`, `nv_posRunOK`, `nv_posRun_entails`: `[propext, Classical.choice, Quot.sound]`; `tr_rshape`, `rshape_map`, `mkS_rshape`, `hB_of_least`: `[propext, Quot.sound]`; `nv_pos_entails`: `[propext]`. `lake build ContextCalculus` completes (9162 jobs, log `$HOME/tmp/cb-algorithm/s24/full24.log`).

Twenty-fifth session (file `$HOME/tmp/cb-algorithm/s25/ax_a.lean`): `provSupp_of_rpred`, `gsuppR_of_produced`, `provSupp_of_rpred_produced`, `nv_provSupp_rpred`, `readout_of_rank`, `posnom_entails_iff_rank`, `posRun_entails_iff_rank`, `km_posnom_entails_rank`, `nv_readout_rank`, `nv_posRunOK_src`, `nv_km_posnom_entails`, `routeP_pos`, `km_composedP_entails`, `km_composedP_consistent`, `nv_routeP`: `[propext, Classical.choice, Quot.sound]`; `fmodelI_posR`, `fentailsI_posR`, `fconsistentI_posR`: `[propext, Quot.sound]`; `tr_src`: `[propext]`. `lake build ContextCalculus` completes (9169 jobs, log `$HOME/tmp/cb-algorithm/s25/full25.log`).

Twenty-sixth session (file `$HOME/tmp/cb-algorithm/s26/ax.lean`): `elimS_entails_iff`, `elimS_unsat_iff`, `elimS_consistent_iff`, `trX_entails_iff`, `trX_unsat_iff`, `trX_consistent_iff`, `km_self_entails_iff`, `km_self_unsat_iff`, `km_self_consistent_iff`, `nv_self_entails`, `nv_self_unsat`, `nv_self_inv`, `elimSE_entailsE_iff`, `elimSE_unsatE_iff`, `elimSE_consistentE_iff`, `km_selfE_entails_iff`, `km_selfE_unsat_iff`, `km_selfE_consistent_iff`, `nv_selfE_entails`, `nv_selfE_inj`: `[propext, Classical.choice, Quot.sound]`; `elimS_guarded`, `elimSE_guardedE`, `elimSE_ineqOK`: `[propext, Quot.sound]`. `lake build ContextCalculus` completes (9173 jobs, log `$HOME/tmp/cb-algorithm/s26/full26.log`).

Twenty-seventh session (file `$HOME/tmp/cb-algorithm/s27/ax.lean`, log `$HOME/tmp/cb-algorithm/s27/ax.log`): `sriqgx_entails_iff`, `sriqgx_unsat_iff`, `sriqgx_consistent_iff`, `km_sriqgx_entails_iff`, `km_sriqgx_unsat_iff`, `km_sriqgx_consistent_iff`, `km_srix_entails_iff`, `km_srix_unsat_iff`, `km_sriqgx_neg_entails_iff`, `km_sriqgx_neg_unsat_iff`, `nv_srix_entails`, `nv_sriqgx_neg_unsat`, `km_composedX_entails`, `km_composedX_consistent`, `nv_routeX`, `nv_selfHyp`, `sing_entails_iff`, `sing_unsat_iff`, `sing_consistent_iff`, `km_sing_entails_iff`, `nv_sing`, `nv_sing_merge`: `[propext, Classical.choice, Quot.sound]`; `loopOK_noCard`, `loopOK_negX`, `instE_inst`, `hyper_fwd`, `hyper_bwd`, `hyperE_fwd`, `hyperE_bwd`, `nv_hyperSelf`, `sing_rshape`: `[propext, Quot.sound]`; `trX_injective`, `nv_fentailsX`: `[propext]`; `fentailsX_self`: no axioms. `lake build ContextCalculus` completes (9179 jobs, log `$HOME/tmp/cb-algorithm/s27/full26.log`).

Twenty-eighth session (file `$HOME/tmp/cb-algorithm/s28/ax.lean`, log `$HOME/tmp/cb-algorithm/s28/ax.log`): `km_sriqgx_src_entails_iff`, `km_sriqgx_src_unsat_iff`, `km_sriqgx_src_consistent_iff`, `selfHyp_of_src`, `km_composedXL_entails`, `km_composedXL_consistent`, `nv_sriqgx_src_entails`, `nv_routeXL`, `nv_selfHypS`: `[propext, Classical.choice, Quot.sound]`; `loopOK_src`, `headUp_trG`, `noVar_mkS`, `loopOK_cardG`: `[propext, Quot.sound]`; `nv_fentailsXL`: `[propext]`. `lake build ContextCalculus` completes (9182 jobs, log `$HOME/tmp/cb-algorithm/s28/full28.log`).

Twenty-ninth session (file `$HOME/tmp/cb-algorithm/s29/ax.lean`): `rustSetupE_wf_of_reader`, `km_reader_entails_iff`, `km_reader_unsat_iff`, `km_reader_consistent_iff`: `[propext, Classical.choice, Quot.sound]`; `guardedE_iff`, `singCl_declined`, `withSing_declined`, `guarded_of_reader`, `nv_reader`: `[propext, Quot.sound]`. `lake build ContextCalculus.CBAlg.DataSingRoute` completes. The full `lake build ContextCalculus` was **not** run: a `lake env lean` call under memory pressure (git could not allocate) made lake delete `lean/.lake/packages/LeanSearchClient` to re-clone it, and the clone failed; the package (rev `c5d5b8fe`) must be restored before the next build. (Restored before the thirtieth session: `lake build ContextCalculus` completes, 9183 jobs, log `$HOME/tmp/cb-algorithm/s30/full.log` of the first build.)

Thirtieth session (file `$HOME/tmp/cb-algorithm/s30/ax.lean`, log `$HOME/tmp/cb-algorithm/s30/ax.log`): `km_aboxX_run_consistent`, `km_aboxX_run_entails`, `aboxX_consistent_iff`, `aboxX_entails_iff`, `km_selfA_consistent_iff`, `km_selfA_entails_iff`, `elimA_consistent_iff`, `elimA_entails_iff`, `nv_selfA`, `nv_aboxX_run`, `km_composedXA_entails`, `km_composedXA_consistent`, `nv_selfAHyp`, `nv_routeXA`: `[propext, Classical.choice, Quot.sound]`; `hyperGS_fwd`, `instGS_ren`, `hyperE_fwd_noForeign`, `nv_noForeign`, `ren_rw`, `loop_of_up`: `[propext, Quot.sound]`; `loop_head_guard`, `eq_guard`, `hyper_noForeign`, `ren_up`, `ren_down`, `ren_offer`, `ren_rw_loop`, `loop_of_down`, `loop_of_rw`, `nv_run`, `ren_injective`: `[propext]`. `lake build ContextCalculus` completes (9186 jobs, log `$HOME/tmp/cb-algorithm/s30/full.log`).

Thirty-first session (files `$HOME/tmp/cb-algorithm/s31/ax.lean`, `ax2.lean`, logs `ax.log`, `ax2.log`): `twoC_modelE`, `red_smodelE`, `elimQ_entailsE_iff`, `elimQ_unsatE_iff`, `elimQ_consistentE_iff`, `km_selfQ_entails_iff`, `km_selfQ_unsat_iff`, `km_selfQ_consistent_iff`, `km_sriqgxq_entails_iff`, `km_sriqgxq_unsat_iff`, `km_sriqgxq_consistent_iff`, `km_composedXQ_entails`, `km_composedXQ_consistent`, `nv_sriqgxq_entails`, `nv_routeXQ`, `nv_selfHypQ`, `nv_not_selfHypS`, `src_of_kmAX`, `kmAX_of_src`, `sriX_abox_consistent_iff`, `sriX_abox_entails_iff`, `km_sriX_abox_run_consistent`, `km_sriX_abox_run_entails`, `km_composedXR_entails`, `km_composedXR_consistent`, `nv_sriX_abox`, `nv_routeXR`, `nv_selfRHyp`: `[propext, Classical.choice, Quot.sound]`; `selfQ_modelE`, `elimQ_guardedE`, `elimQ_ineqOK`, `kmSGX_hneF`: `[propext, Quot.sound]`; `nv_not_loopSrc`, `nv_fentailsXQ`, `nv_usx_inconsistent`: `[propext]`. `lake build ContextCalculus` completes (9193 jobs, log `$HOME/tmp/cb-algorithm/s31/full.log`).

Thirty-second session (file `$HOME/tmp/cb-algorithm/s32/ax1.lean`, log `ax1.log`): `pred_model` (with the generalised `Closed.supR`), `closedE_of_fixed`, `full_rw`, `exists_kmax`, `above_l`, `km_supRF`, `km_closed_supR`, `bnd_of_isMax`, `km_closed_supR_ord`, `der_inv`, `der_hyper_elimSE`, `nv_closed`, `nv_supRF`, `nv_not_supR`, `nv_der`, `nv_hyper`: `[propext, Classical.choice, Quot.sound]`; `nv_loopOK`: `[propext, Quot.sound]`; `ren_fullRw`: `[propext]`. `lake build ContextCalculus` completes (9197 jobs, log `$HOME/tmp/cb-algorithm/s32/full.log`; the first attempt failed with "cannot allocate memory" while forking `lean`, the rerun completed).

Thirty-third session (file `$HOME/tmp/cb-algorithm/s33/ax.lean`): `km_selfRoute_entails_iff`, `km_selfRoute_unsat_iff`, `km_selfRoute_consistent_iff`, `nv_route_merge`, `km_closed_supR_rlr`, `km_closed_rlr`, `nv_closed_rlr`, `nv_rlr`: `[propext, Classical.choice, Quot.sound]`. `SelfQRust` (27 `decide` checks) builds in 37 s. `lake build ContextCalculus` completes (9203 jobs, log `$HOME/tmp/cb-algorithm/s33/full.log`).

Thirty-fourth session (file `$HOME/tmp/cb-algorithm/s34/ax.lean`, log `ax.log`): `atl_consistent_iff`, `atl_entails_iff`, `km_atl_abox_run_consistent`, `km_atl_abox_run_entails`, `nv_atl_bot`, `nv_atl_entails`, `km_composedXN_entails`, `km_composedXN_consistent`, `nv_routeXN`, `nv_atlHyp`, `nv_xn_bot`: `[propext, Classical.choice, Quot.sound]`; `consistentAE_iff`, `entailsAE_iff`, `modelE_cp`, `trQA_neOnly`, `nv_atl_neOnly`: `[propext, Quot.sound]`. Unit tests `ineqdrop::tests::drops_only_skolem_inequations` and `reasoner::tests::unguarded_value_singleton_is_dropped_and_counted` pass. `lake build ContextCalculus` completes (9207 jobs, log `$HOME/tmp/cb-algorithm/s34/full.log`).

Thirty-fifth session (files `$HOME/tmp/cb-algorithm/s35/ax.lean`, `ax2.lean`, logs `ax.log`, `ax2.log`): `decidedReading_localInj`, `local_singleton_sound`, `local_consistency_iff`, `local_subsumption_iff`, `fresh_localize`, `fresh_subsumption_iff`, `locCl_accepted`, `reader_locals`, `km_local_entails_iff`, `km_local_unsat_iff`, `km_local_consistent_iff`, `nv_locCl`, `shrink_modelN`, `atlN_consistent_iff`, `atlN_entails_iff`, `km_atlN_run_consistent`, `km_atlN_run_entails`, `nv_atlN_bot`: `[propext, Classical.choice, Quot.sound]`; `modelE_locCl`, `nv_local_needed`, `nv_local_unsat`, `nv_fresh_needed`, `nv_dl7_needed`: `[propext, Quot.sound]`; `nv_gate_fails`, `nv_hyps`, `nv_fresh_shape`, `nv_fresh_unsat`, `ext_shrink_rev`, `ghold_shrink`, `nv_atlN_src`, `nv_atlN_inconsistent`: `[propext]`; `eval_reading_iff`, `reading_models_local`: `[Classical.choice]`; `real_model_local`: no axioms. Unit tests `frontend::datatypes::tests::local_singletons_for_decided_values`, `reasoner::tests::unguarded_value_singleton_is_dropped_and_counted` (extended), `ineqdrop::tests::drops_only_skolem_inequations` (extended) pass; `cargo test --release --no-fail-fast`: 3,892 pass, the 21 known checker-dependent failures (hypertableau and CLI certificate tests), log `$HOME/tmp/cb-algorithm/s35/full_test.log`. `lake build ContextCalculus` completes (9210 jobs, log `$HOME/tmp/cb-algorithm/s35/full.log`).

Thirty-sixth session (file `$HOME/tmp/cb-algorithm/s36/ax.lean`, log `ax.log`): `src_of_kmGA`, `kmGA_of_src`, `sriqgA_consistent_iff`, `sriqgA_entails_iff`, `km_atlS_abox_run_consistent`, `km_atlS_abox_run_entails`, `nv_atlS_hyps`, `nv_atlS_entails`, `nv_atlS_consistent`, `clause_shI`, `model_shI`, `consistentP_iff`, `entailsP_iff`, `km_pin_run_consistent`, `km_pin_run_entails`, `nv_pin_bot`: `[propext, Classical.choice, Quot.sound]`; `kmSG_neOnly`, `nv_safe`: `[propext, Quot.sound]`; `nv_old_fails`: `[propext]`. The `#print axioms` run for `km_composedXS_entails`, `km_composedXS_consistent`, `nv_routeXS`, `nv_atlSHyp` (file `ax2.lean`) did **not** complete: `lake env lean` re-cloned the shared package `plausible` (revision 86210d4a, the manifest's) into `lean/.lake/packages` and its build directory is now missing; the run was stopped there and the package was not rebuilt (shared cache, left to the coordinator). These four use no `sorry` and no new axiom (grep), and build. Unit test `ineqdrop::tests::drops_only_skolem_inequations` (extended) passes; `cargo test --release --no-fail-fast`: 3,892 pass, the same 21 known checker-dependent failures (`full_test.failed`). `lake build ContextCalculus` completes (9216 jobs, log `$HOME/tmp/cb-algorithm/s36/full.log`), before the package incident.

Thirty-seventh session (files `$HOME/tmp/cb-algorithm/s37/ax.lean`, `ax2.lean`, `ax3.lean`, logs `ax.log`, `ax2.log`, `ax3.log`). Lake was not used: the shared package cache's `plausible` has no build, so every file was compiled with `lean` directly, `LEAN_PATH` pointing at the shared packages' build directories and at the private build of `plausible` 86210d4 (`/mnt/data1/leechuck/km-work/plausible-build`), script `$HOME/tmp/cb-algorithm/s37/lenv.sh`. `src_of_kmGAC`, `kmGAC_of_src`, `sriqgAC_consistent_iff`, `sriqgAC_entails_iff`, `km_atlSC_abox_run_consistent`, `km_atlSC_abox_run_entails`, `k_trAdm`, `k_enc`, `nv_atlSC_bot`, `nv_atlSC_entails`, `km_composedXSC_entails`, `km_composedXSC_consistent`, `fconsistentX_atlSC`, `nv_routeXSC`, `nv_not_atlS`, `nv_atlSCHyp`, and the four left over from the thirty-sixth session (`km_composedXS_entails`, `km_composedXS_consistent`, `nv_routeXS`, `nv_atlSHyp`): `[propext, Classical.choice, Quot.sound]`; `trGA_atomic`, `kmSGA_atomic`, `kmSGA_neOnly`, `kmSGA_guarded`, `encOK_mono`, `nv_not_atomic`, `k_incons`: `[propext, Quot.sound]`; `aboxOK_of_atomic`, `k_ab`: `[propext]`. The four new modules compile; the root file `lean/ContextCalculus.lean` with the new imports compiles against the existing build (log `$HOME/tmp/cb-algorithm/s37/root.log`). No full `lake build`; no engine change, so no `cargo test`.

Thirty-seventh session, second part (files `$HOME/tmp/cb-algorithm/s37/ax4.lean`, `ax5.lean`, `ax6.lean`): `encClosed`, `km_ground_eq_model`, `isMaxK_of`, `kS_closed`, `kS_shape`, `kS_enc`, `nv_km_merge`: `[propext, Classical.choice, Quot.sound]`; `enc_rw`, `encK_inj`: `[propext, Quot.sound]`; `geq_hyper`, `gS2_hyp`, `gS2_ord`, `nv_geq_hyper`: `[propext, Classical.choice, Quot.sound]`; `body_enc`: `[propext, Quot.sound]`; `holdsO_iff_instG`: no axioms; `EqPred.pred_model_red`, `EqPred.pred_model`, `ground_eq_model`, `gS_ord`, `gS_closed`, `nv_ground_merge`: `[propext, Classical.choice, Quot.sound]`; `holdsG_of_val`: `[propext]`; `evG_gI`, `holdsG_c_iff`, `evG_eq_iff`, `role_of_out`, `role_of_inn`: no axioms. After the change to `EqPred.lean` all 123 modules that import it were recompiled in dependency order with `lean` directly (script `$HOME/tmp/cb-algorithm/s37/rebuild.py`, log `rebuild1.log`, per-module logs `rebuild/`): no failure.

Thirty-eighth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s38/ax1.lean`, script `lenv.sh` there, a copy of the s37 one; `$HOME/tmp` is on a nearly full disk): `EqPredC.stepC`, `EqPredC.pred_modelC`, `ground_eq_modelC`, `geq_hyperC`, `encClosedC`, `km_hypClosed`, `km_ground_eq_modelC`, `km_geq_hyper`, `nv_reencode`, `kS_closedC`, `kS_hyp`, `nv_km_geq_hyper`: `[propext, Classical.choice, Quot.sound]`; `cnG_ok`: `[propext, Quot.sound]`; `holdsG_iffC`: `[propext]`. The new modules compile; the root file with their imports compiles (logs `s38/root.log`, `s38/root2.log`, `s38/root3.log`). `EqPred.lean` is unchanged. No engine change, so no `cargo test`. Second part (`s38/ax2.lean`): `start_facts`, `facts_childF`, `node_factsF`, `tree_facts`, `est_shapeF`, `nv_tree_facts`, `nv_start_iface`: `[propext, Classical.choice, Quot.sound]`. Third part (`s38/ax3.lean`): `prodK`, `isMaxKC_of`, `ground_start`, `ground_tree_facts`, `kS3_closed`, `kS3_forest`, `gS3_ord`, `nv_ground_tree`, `km_ground_eq_modelC` (after the added conclusion): `[propext, Classical.choice, Quot.sound]`. Fourth part (`s38/ax4.lean`): `local_sat`, `tree_agree`, `tree_sat`, `ind_sat`, `jI_model`, `jI_fact`, `km_eq_model`, `kS3_hyp`, `nv_km_eq_model`: `[propext, Classical.choice, Quot.sound]`.

Thirty-ninth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s39/ax1.lean`, `ax2.lean`, `ax3.lean`; `lenv.sh` as before, no Lake): `nv_y_merge`, `yS_closed`, `kY_forest`, `kY_hyp`, `supPK_valid`, `supNK_valid`, `factK_valid`, `supRK_valid`, `hypResK_valid`, `predK_valid`, `km_eq_consistent_iff`, `kY_valid`, `nv_km_eq_consistent`, `ksat_fixed`, `kinv_runK`, `vinv_runK`, `linv_runK`, `km_eq_run_consistent_iff`, `km_eq_run_conc_consistent_iff`, `kE_wf`, `nv_km_eq_run`, and after the `KHypClosed` change again `nv_km_eq_model`: `[propext, Classical.choice, Quot.sound]`. Modules recompiled after the change: `GroundEqC`, `GroundEqForest`, `NVGroundEqC`, `GroundEqModel`, `NVGroundEqForest`, `NVGroundEqModel`; the root file with the five new modules compiles against the build (log `s39/root.log`). No engine change, so no `cargo test`.

Fortieth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s40/ax1.lean`, `ax2.lean`, `ax3.lean`, logs `ax1.log`, `ax2.log`, `ax3.log`; `lenv.sh` as before, no Lake): `sumI_modelE`: `[propext, Quot.sound]`; `entailsAE_sep`, `consistentAE_map`, `entailsE_of_fixed`, `unsatE_of_fixed`, `glrN_ord`, `gtrN_inj`, `gtrN_low`, `kmK_wf`, `kmK_consistent_iff`, `kmK_entails_iff`, `eq_route_consistent_iff`, `eq_route_entails_iff`, `km_composedXE_entails`, `km_composedXE_consistent`, `nv_routeXE`, `nv_tuneOK`, `nv_eqHyp`, `nv_consistent`, `nv_eq_run`, `nv_composedXE`, `linv2_step`, `linv2_runK`, `klocal_of_linv2`, `km_eq_run_noind_consistent_iff`, `km_eq_run_noind_entails_iff`, `skEq_runK`, `km_eq_run_skeq_consistent_iff`, `nv_noind`, `nv_km_eq_run_role`, `nv_not_conc`, and after the guard change `km_composedXN_entails`, `km_composedXN_consistent`, `km_composedXS_entails`, `km_composedXS_consistent`, `km_composedXSC_entails`, `km_composedXSC_consistent`, `nv_composedXN`, `nv_composedXS`, `nv_composedXSC`: `[propext, Classical.choice, Quot.sound]`. Modules recompiled after the guard change: `ComposedXN`, `ComposedXS`, `ComposedXSC`, `GroundEqRoute`, their NV files and `NVGroundEqRoute` (log `s40/rebuild_guard2.log`); the root file with the four new modules compiles. No engine change, so no `cargo test`.

Forty-first session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s41/ax41.lean`, `ax42.lean`; `s40/lenv.sh`, no Lake): `gapRoute_iff`, `routeXD_ground_noX`, `km_composedXD_entails`, `km_composedXD_consistent`, `nv_gap`, `nv_routeXD_decline`, `nv_routeXD_ground`, `nv_composedXD`, `linv3_step`, `linv3_runK`, `linv3_ksat`, `linv2_of_linv3`, `nv_linv3_ksat`, `nv_s7_linv3`, `nv_s7_not_linv2`: `[propext, Classical.choice, Quot.sound]`; `mrgK_noind`: `[propext, Quot.sound]`. The root file with the four new modules compiles (`s41/root2.log`). No engine change, so no `cargo test`.

Forty-second session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s42/lean/ax43.lean`, log `ax43.log`; `$HOME/tmp/cb-algorithm/s37/lenv.sh`, no Lake): `il_of_max`, `il_of_smax`, `jm_mono`, `jinv_step`, `jinv_runK`, `jinv_ksat`, `jm_sound`, `jinv_prod`, `linv3_of_jinv`, `nv_jinv_ksat`, `nv_sN_jinv`, `nv_sN_prod`, `nv_sN_not_unit`: `[propext, Classical.choice, Quot.sound]`; `lr_lt_IL`, `locK3_of_IL`: `[propext]`. The root file with the two new modules compiles (`s42/lean/root.log`). No engine change, so no `cargo test`.

Forty-third session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s43/ax2.lean`, log `ax43.log`; `s40/lenv.sh`, no Lake): `stepN`, `model_n`, `ordK_lkC`, `kclosedN_of`, `km_model_n`, `glrS_ord`, `glrS_sym`, `geq_hyperN`, `km_geq_hyperN`, `nv_km_model_n`, `kS_closed`, `kS_not_noind`, `kS2_hyp`, `nv_km_geq_hyperN`, `loc_suppN`, `loc_prodE`, `owner_nf`, `role_rep`, `role_rep'`, `kS3_closed`, `kS3_jinv`, `nv_role_rep` (`s43/ax3.lean`): `[propext, Classical.choice, Quot.sound]`. The root file with the seven new modules compiles. No engine change, so no `cargo test`.

Forty-fourth session (file `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s44/ax44.lean`, log `logs/ax44.log`, copies in `tools/cb_differential/s44_probes/skolem_owner`; `s40/lenv.sh`, no Lake): `owner_rep`, `rep_nf_cases`, `gtrO_low`, `gtrO_owner`, `gtrO_inj`, `nv_owner_rep`, `nv_gtrN_not_owner`, `gtrO_lt`, `glrO_ord`, `glrO_sym`: `[propext, Classical.choice, Quot.sound]`. `CBLiveStateWire` and `CBSourceLiveInsertionDerivation` (decoder for the owner-major packing, field `comp_fn_bits`) recompile. Engine change (owner-major `comp_term`, `eq_from_pred` at every rewrite position): `cargo test --release --no-fail-fast --lib` and the integration tests that touch nominals, merges or the live-state wire (`abox_assertions`, `bridge_nominal_merge_reuse`, `cb_live_state`, `cb_nn1811`, `cb_nominal_merge_import`, `merge_hypotheses`, `nominal_cb_predecessor`, `nominal_ground_body`, `nominal_label_relay`, `nominal_seq_order`, `r3_disjunctive_equality`, `source_incremental_nominals`): lib 3,284 pass, 22 fail = the 21 known checker-dependent failures (the list of `s36/full_test.failed`) and `orchestrate::tests::composite_layout_uses_source_individuals_before_nominal_clause_augmentation`, whose expected widths were function-field widths after the change (fixed: 17, 19, 15, 17, 17; rerun passes, `s44/logs/t2.log`); every integration test listed passes (`s44/logs/sel_test.log`). The full integration suite (121 test binaries, one LTO link each) was not run: a first attempt ran out of memory at `-j 4`, a second at `-j 1` was stopped after an hour of linking.

Forty-fifth session (file `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s45/ax45.lean`, log `logs/ax45.log`, copy in `tools/cb_differential/s45_probes/ground_hyp`; `s45/lenv.sh`, no Lake): `kclosedC_noBody`, `khyp_noBody`, `kforest_noBody`, `jinv_noBody`, `kshapeN_noBody`, `km_model_nH`, `km_geq_hyperNH`, `owner_repH`, `noBody_kH`, `kH_shapeH`, `kH_not_shapeN`, `nv_km_model_nH`, `ground_startN`, `ground_tree_factsN`, `nv_ground_tree_n`: `[propext, Classical.choice, Quot.sound]`. The root file with the four new modules compiles (`s45/logs/root.log`). Engine change: a diagnostic line under `KM_DUMP_WO` (`== sig`) and `calc::seq_order_state` made `pub(crate)`; the release build passes, `cargo test` was not run (no behaviour change outside the dump).

Forty-sixth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s46/ax46.lean`, `ax46b.lean`, `ax46c.lean`, logs `s46/logs/ax46*.log`; `s46/lenv.sh`, no Lake): `tree_sat`, `ind_sat`, `role_gelt`, `skol_alive`, `jI_model`, `jI_fact`, `jI_eq`, `km_eq_modelN`, `nv_km_eq_modelN`, `gtrN_owner1`, `kS2_forest`, `km_eq_consistent_iffN`, `kshapeH_of`, `km_eq_run_consistent_iffN`, `km_eq_run_entails_iffN`, `tuneOKN_O`, `kmK_consistent_iffN`, `kmQ_consistentKN`, `eq_route_consistent_iffN`, `eq_route_entails_iffN`, `km_composedXEN_entails`, `km_composedXEN_consistent`, `nv_eqHypN`, `nv_consistent_m`, `nv_eq_run_m`, `nv_composedXEN`, `nv_km_eq_run_entailsN`, and after the offer rule the changed `kinv_step`, `kvalid_step`, `linv_step`, `kshape_of`, `km_eq_run_consistent_iff`, `km_eq_run_conc_consistent_iff`, `linv2_step`, `skEq_step`, `km_eq_run_noind_consistent_iff`, `kforest_noBody`, `km_composedXE_consistent`, `nv_composedXE` (`ax46d.lean`): `[propext, Classical.choice, Quot.sound]`. After the offer rule was added to `StepK`, the 26 modules downstream of `GroundEqRun` were recompiled in order and the root file compiles (`s46/rebuild.sh`, `s46/logs/rebuild.log`). Engine: no change. `cargo test` run once for the forty-fifth session's dump-only change (`-j 2`, logs `s46/logs/lib_test.log`, `sel_test.log`, `rerun7.log`): lib 3,278 pass, 28 fail = the 21 known checker-dependent failures and 7 `orchestrate::abox_rows`/`orchestrate::realize` tests that call the `km` binary, which did not exist yet when the lib tests ran first in a fresh target directory (they fall back to the test binary and parse its output: `Json("expected value")`); with `target/release/km` built by the integration tests all 7 pass (`rerun7.log`). The 12 integration tests of the forty-fourth session's list all pass. No behaviour change found.

Forty-seventh session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/ax47.lean`, `ax47b.lean`, `ax47c.lean`, logs `s47/logs/ax47*.log`; `s47/lenv.sh`, no Lake): `smodelPS_of_fmodelX`, `fmodelX_of_smodelPS`, `fentailsX_posA`, `fconsistentX_posA`, `fentailsX_gc`, `fconsistentX_gc`, `nv_gc_incons`, `eval_erase_mono`, `eval_empty_erase`, `models_erase`, `models_of_erase`, `real_subsumption_iff`, `real_consistent_iff`, `clause_subsumption_iff`, `clause_consistent_iff`, `NV.nv_entails`, `nv_fentails_posA`, `nv_fconsistent_posA`: `[propext, Quot.sound]` or fewer; `routeXD_of_posA`, `km_composedXP_entails`, `km_composedXP_consistent`, `nv_old_route`, `routeXP_of_gc`, `km_composedXC_entails`, `km_composedXC_consistent`, `nv_gcRoute`, `nv_atlSCHyp0`, `nv_gc_bot`, `nv_composedXC`: `[propext, Classical.choice, Quot.sound]`. The root file with the five new modules compiles (`s47/logs/root.log`). Engine: no change.

Forty-eighth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s48/ax48.lean`, `ax48b.lean`, logs `s48/logs/ax48.log`, `ax48b.log`; `s48/lenv.sh`, no Lake): `fmodelX_sorted`, `fmodelX_restrict`, `fentailsX_sorted_iff`, `fconsistentX_sorted_iff`, `fentailsX_sorted_erase_iff`, `fconsistentX_sorted_erase_iff`, `NV.nv_sorted`, `NV.nv_entails`, `NV.nv_consistent` (`DataSortX`), `fmodelX_of_real`, `fmodelR_of_sorted`, `fentailsX_real_iff`, `fconsistentX_real_iff`, `NV.nv_sorted`, `NV.nv_realize`, `NV.nv_dtSound`, `NV.nv_entails_real` (`DataRealX`): `[propext, Classical.choice, Quot.sound]`; `realizes_exists`: `[propext, Classical.choice]`; `fmodelX_set`, `NV.nv_entails_km`: `[propext]`. The root file with the two new modules compiles (`s48/logs/root.log`). Engine: no change.

Forty-ninth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s49/ax49.lean`, `ax49b.lean`, `ax49c.lean`, logs `s49/logs/ax49*.log`; `s49/lenv.sh`, no Lake): `km_eqS_consistent_iff`, `km_eqS_entails_iff`, `km_eqS_consistent_iffN`, `km_eqS_entails_iffN`, `gap_of_eqS`, `km_composedXH_entails`, `km_composedXH_consistent`, `nv_routeXH`, `nv_gap`, `nv_eqSHyp`, `nv_eqS_entails`, `nv_composedXH`, `km_eq_model_inj`, `km_eq_run_inj`, `kmK_inj`, `kmK_noind`, `eqS_inj_model`, `noind_of_noRas`, `km_eqD_consistent_iff`, `sgEntails_of_diff`, `km_eqD_entails_iff`, `gap_of_eqD`, `km_composedXJ_entails`, `km_composedXJ_consistent`, `nv_routeXJ`, `nv_gapD`, `nv_eqDHyp`, `nv_composedXJ`, `helly_x`, `realize_xsd`, `nv_realize_xsd`, `nv_dtSound_xsd`: `[propext, Classical.choice, Quot.sound]`; `GroundEqSRI.kmSG_ineq`, `dtSound_xsd`: `[propext, Quot.sound]`. The root file `lean/ContextCalculus.lean` with the five new modules compiles (`s49/logs/root.log`).

Fiftieth session (files `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s50/ax50.lean`, `ax50b.lean`, `ax50c.lean`, `ax50d.lean`, `ax50e.lean`; `s50/lenv.sh`, no Lake): `fmodelX_of_real`, `fmodelR_of_sorted`, `fentailsX_real_iff`, `fconsistentX_real_iff`, `NVC.nv_inconsistent_real`, `NV.nv_entails_real` (`DataRealX` with counted data roles), `km_eqSC_consistent_iffN`, `km_eqSC_entails_iffN`, `gap_of_eqSC`, `km_composedXK_entails`, `km_composedXK_consistent`, `nv_routeXK`, `nv_gapK`, `nv_eqSCHyp`, `nv_composedXK`, `nv_eqSC_bot`, `stepK_D`, `runKD_eq`, `ksatD_eq`, `ksatD_bot_iff`, `ksatD_ctx`, `diffC_shape`, `km_eqDK_consistent_iff`, `km_eqDK_entails_iff`, `nv_eqDK_consistent`, `nv_eqDK_entails`, `km_eqDC_consistent_iff`, `km_eqDC_entails_iff`, `noind_of_noRasC`, `gap_of_eqDC`, `km_composedXM_entails`, `km_composedXM_consistent`, `nv_routeXM`, `nv_gapM`, `nv_eqDCHyp`, `nv_composedXM`, `fentailsX_real_iffA`, `fconsistentX_real_iffA`, `NV.nv_entails_realA`, `realize_xsd2`, `nv_realize2`: `[propext, Classical.choice, Quot.sound]`; `als_dat_up`, `NVC.nv_sorted`, `GroundEqSRIC.kmSGA_ineq`, `dtSound_xsd2`, `nv_dtSound2`: `[propext, Quot.sound]`; `NVC.nv_inconsistent_km`, `fmodel_norm`: `[propext]`; `als_dat_down`: `[Classical.choice]`; `datc_mono`: none. The root file `lean/ContextCalculus.lean` with the nine new modules compiles (`s50/logs/root.log`).

Fifty-first session (file `/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s51/ax51.lean`; `s51/lenv.sh`, no Lake): `km_eqD_run_consistent_iffN`, `kmKD_consistent_iffN`, `kmKD_entails_iff`, `km_eqDN_consistent_iff`, `km_eqDN_entails_iff`, `km_eqDCN_consistent_iff`, `km_eqDCN_entails_iff`, `km_eq_modelND`, `km_eqSmN_entails_iff`, `km_eqSmCN_consistent_iff`, `km_composedXO_entails`, `km_composedXO_consistent`, `NV.nv_composedXOr`, `NV.nv_composedXOm`, `NV.nv_composedXOs`, `NV.nv_routeXOr`: `[propext, Classical.choice, Quot.sound]`. The root file `lean/ContextCalculus.lean` with the two new modules compiles (`s51/logs/root.log`).

Fifty-fifth session (file `tools/cb_differential/s55_coverage/ax55.lean`, log `ax55.log`; `cb-algorithm-scratch/s55/lenv.sh`, no Lake): `hyper_localI`, `loc_of_local`, `local_model`, `loc_of_closed`, `NV.hcl5`, `NV.nv_loc_ind`, `NV.nv_local_model`, `NV.nv_loc_closed`, `NV.ord6`: `[propext, Classical.choice, Quot.sound]`. The root file compiles with the new import.

## 8. Cover check on real runs (2026-11-28)

`KM_CHECK_SUCC_COVER=1` (engine.rs `check_succ_cover`) checks, on the final
state of each engine run, that the current successor of every context holds
a covering clause (`SuccCovers`, section 4.8) for every maximal head atom
over a Skolem term, and prints the counts on the engine worker's stderr.
`km classify` runs the engine as a worker and drops its stderr, so
`tools/cb_differential/run2.sh` sets `KM_ENGINE` to a wrapper that copies
it to a file (the script's `WRAP` variable). Runs on route `cb_plain1`, 20 s
limit, the binary of commit `8aac2ab5` (release profile without LTO):

| generator | ontologies checked | runs with an uncovered atom | answer differences |
|---|---|---|---|
| `gen.py` (as in section 5) | 400 | 26 | none (seeds 40, 330: time limit) |
| `gen2.py` (more told subclasses, shared fillers, disjunctive existentials) | 400 | 9 | none (seed 177: time limit; equal at 60 s) |

Logs: `$HOME/tmp/cb-algorithm/run2-gen*.log`; kept inputs:
`$HOME/tmp/cb-algorithm/diff2-gen*/keep*.ofn`.

Before the fix of section 5, item 4: every failing run on a consistent
ontology re-run with `KM_NO_CLASS_SUBSUMPTION=1` has no uncovered atom, so
those failures come from class-hypothesis dropping. Two failing runs (gen.py
seeds 227, 264) were on inconsistent ontologies: the engine stops once the
`⊤` context holds the empty clause, so the state is not closed, and the check
now skips such runs. **After the fix** (commit `e28acd53`), the 36 kept inputs
re-run: 31 with no uncovered atom, 3 inconsistent (skipped), and 2 (gen.py
330, gen2.py 177) beyond 60 s. Those two are the inputs that already ran out
of time with `KM_NO_CLASS_SUBSUMPTION=1`, so the fix costs time on them. The
answers of the other 34 are unchanged. On the same runs the
trigger skip and the unpushed reachability concepts are active and every
atom they concern is covered, so for these runs the theorems of section 4.8
apply to those two departures. Typical failure, gen.py seed 20, query `C0`:
the clause `→ Q_2(f(x)) ∨ Q_6(f(x))` has `Q_6(f(x))` maximal, `Q_6` was
dropped for `Q_5` (`Q_5 → Q_6`), but the only clause with `Q_5(f(x))`
maximal is `→ Q_5(f(x)) ∨ Q_8(x)`, whose `Q_8(x)` is not in the first clause.

## 9. CB against the hypertableau route (2026-11-28, second session)

Earlier differential tests compared the CB route only with itself (section
5). `tools/cb_differential/run_ref.sh` compares KM's CB route with KM's
hypertableau route `ht_full`, an independent procedure, on random small
ontologies (20 s limit per run, binary of commit `e28acd53`, outputs
normalised by `norm.py`):

| ontologies | CB route | compared | disagreements | skipped (time limit or unsupported) |
|---|---|---|---|---|
| `gen_eq.py`: number restrictions (n ≤ 3), functional and inverse-functional roles, inverses, role inclusions; 300 | `cb_plain1` | 264 | 0 | 36 (31 CB time-outs) |
| `gen2.py`: transitivity, inverses, role inclusions (section 5); 300 | `cb_plain1` | 289 | 0 | 11 (all CB time-outs) |
| `gen_mix.py`: nominals and ABox, Self with reflexive/irreflexive roles, data properties; first 91 (run stopped) | `nominals` | 60 | 0 | 31 (14 CB time-outs on nominal inputs, most others `ht_full` refusing data properties) |

No answer differs. After the `lteq` change (binary of commit `171324c2`)
the first two batches were rerun on the same seeds: no answer differs from
`ht_full`, and the skipped seeds are exactly the same (36 and 11), so the
change did not alter time-outs at the 20 s limit. The engine's unit tests:
3,269 pass; the 21 that fail (hypertableau and CLI certificate tests that
need an external Lean checker) fail identically on the unchanged engine.
The CB time-outs on inputs of five to ten axioms are a
performance observation, not a correctness one. The layer simulations of
section 4.10 are `eq_layer_sim.py` and `eq_layer_closed.py`.

Fifth session probes (`tools/cb_differential/nominal_probes/n1`–`n8`,
default route, binary of 171324c2, against HermiT 1.4 through the oracle of
branch `goal/konclude-ht-algorithm`): existentials to a nominal shared by two
classes, `hasValue` with a universal over the inverse at the nominal,
inverse-functional roles into a nominal, an enumerated class, Self with
reflexive and irreflexive roles, a transitive ABox chain read by a nominal
consumer, `≤ 1` with `hasValue` forcing a filler onto a nominal, `≤ 1` with
two different nominals. All eight agree; no counterexample. The nominal
calculus itself (section 6, item 2) is still not modelled in Lean.

Sixth-session addendum (2026-11-28, logs `$HOME/tmp/cb-algorithm/ord/d-*.log`,
`d8-*.log`; route `cb_plain1`, 20 s limit). Order change (binary of
`f09e6252` against the binary before it, both against `ht_full`):
`gen2.py` seeds 0–299: 288 compared, 0 differences, one extra time-out
(seed 163, 22.2 s against 20.8 s); `gen_eq.py` seeds 0–262 (run still going
when this was written): 232 compared with `ht_full`, 236 with the old order,
0 differences, no extra time-out, total time 48.9 s against 45.6 s (about
7 % slower). Builder fix (binary of `67d76343` against `f09e6252`):
`gen2.py` seeds 0–154: 149 compared, 0 differences, same time (30.6 s
against 30.5 s). No `gen*.py` generator produces told-equivalent roles, so
these runs do not exercise the fix; the probes of section 4.16 do.

Seventh-session addendum (2026-11-28, log `$HOME/tmp/cb-algorithm/d9/gen2.log`;
route `cb_plain1`, 20 s limit, binary of `f736a38d`, the merged role
automata, against `ht_full`): `gen2.py` seeds 0–149, 141 compared, **0
differences**, 9 skipped: 6 CB time-outs (seeds 33, 44, 74, 110, 145, 148)
and 3 new refusals (seeds 6, 12, 20: both routes decline because a chain
consumer is now dropped; see the coverage regression in section 4.17).
Probes after the change: `chain_probes` (17 files), `trans_probes` (6) and
`univ_probes/u1`–`u5` agree with `ht_full` on the default route and on
`cb_plain1`; `c8` and `u4`, `u6` are marked `DROPPED` (section 4.17).

Eighth-session addendum (2026-11-28, log `$HOME/tmp/cb-algorithm/d10/gen2.log`;
route `cb_plain1`, 20 s limit, binary of `f736a38d` against `ht_full`):
`gen2.py` seeds 150–299, 134 compared, **0 differences**, 16 skipped: 6 CB
time-outs and 10 seeds that both routes refuse (a chain consumer dropped
by the fail-closed builder, as seeds 6, 12, 20 in the seventh session).
Together with seeds 0–149 the merged role automata have been compared on
275 random ontologies without a wrong answer. The hand-written probes of
section 4.19 (`sriq_probes/`: `s1`–`s7`, `q1`–`q7`, `a1`–`a3`, Self,
reflexive, irreflexive and data-property probes `x1`–`x8`, nominal probes
with inverse number restrictions `n1`–`n4`) agree with `ht_full` where it
answers and with HermiT 1.4 on all of them.
