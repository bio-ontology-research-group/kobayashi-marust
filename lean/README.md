# Lean formalization of the disjunctive context calculus

Lean 4 (`v4.30.0-rc2`) development accompanying `../engine`.
`Basic.lean` is self-contained (Lean core only); `CompletenessProp.lean` uses
mathlib.

## Production certification capstones

Each of ELC, HT, and CB has a checker theorem: evidence accepted by its Lean
checker is exact for the normalised clause set it encodes. The routing
composition (`KMSupervisorInstance`) is sound for every source and complete,
up to resource exhaustion, on the EL and ALC fragments of the common clause
source, through two executable reference procedures that run after the
production workers decline (v1.6.0; the earlier completeness premises are
gone).

The separate OWL reference path now also formalizes OWL syntax and semantics,
normalization, SHI and SHIQ(D) procedures, and SROIQ(D) knowledge bases within
the checked C2a nominal fragment. For example, `OWLFrontend/SRIComplete.lean`
proves publication on SHI, and `OWLFrontend/SROIQDC2aReference.lean` proves
exact consistency answers and characterizes publication by the fragment and
translation checks. Role-automaton closure, simple counting roles, C2a, and
supported data ranges are explicit conditions; their theorems do not establish
totality on every legal OWL 2 DL input. Model-hint acceptance can certify some
inputs outside the complete reference fragments without proving totality of
the model producer. The Rust frontend and optimized workers are not thereby
proved equivalent to the Lean procedures, and runtime checks remain optional.
See `../docs/CERTIFICATION-ROADMAP.md` and `../docs/RELEASE-1.7.0.md` for the
distinct source and publication boundaries.

Conditional checker tests (for example `source_exact_lean_checker_accepts_real_cb_publication`
in `engine/tests/cb_live_state.rs`) read the checker path from a `KM_*_TEST_*_CHECKER`
variable and skip with a message when it is unset. The `run-*-certification-gate.sh`
scripts export these variables from `lean/.lake/build/bin`; the CB gate also sets
`KM_REQUIRE_LEAN_CHECKERS=1`, which turns a missing checker variable into a failure.

The capstones are:

- `ELCompletionPublication.lean` and `ELCompletionExecutablePublication.lean`
  prove an accepted V5 ELC publication exact for its normalized and residual
  source.
- `HypertableauCertificationSurface.lean` exposes exact global and taxonomy
  publications for ordinary, mixed, bundle, cardinality, and native-ABox HT
  families.
- `CBCertificationSurface.lean` exposes the source-bound production closure,
  canonical model, and exact positive-or-countermodel taxonomy publication.
- `KMConcreteWorkerAdapters.lean` binds all accepted worker outputs to one
  common clause semantics and adds the EL and ALC reference executions.
  `KMConcreteAutomaticSupervisor.lean` binds the complete requested
  named-class signature and proves the execution plan sound, and complete
  wherever one of its routes covers the source. `KMSupervisorInstance.lean`
  instantiates it for every fail-closed executor and every router decision
  and proves `kmSupervisor_sound`, `kmSupervisor_complete_on_EL`,
  `kmSupervisor_complete_on_ALC` and `kmSupervisor_complete_on_EL_or_ALC`
  (`ELReferenceSaturation`, `ELCommonSourceRecognizer`,
  `ALCReferenceSaturation`, `ALCCommonSourceRecognizer`).

The public capstones contain no `sorryAx`; their reported dependencies are
limited to `propext`, `Classical.choice`, and `Quot.sound`. Run
`run-elc-certification-gate.sh`, `run-ht-certification-gate.sh`,
`run-cb-certification-gate.sh`, and `run-routing-certification-gate.sh` to audit
the four surfaces and their Rust-to-Lean fail-closed integration tests.

## What is proved (`sorry`-free)

### Soundness — `ContextCalculus/Basic.lean`
Mirrors the Rust datatypes (`Term`, `Pred`, `Lit`, `Clause`) and proves the
engine derives only entailed clauses:

- `resolution_sound` — one resolution step is model-preserving;
- `derivable_sound` — every derived clause is a logical consequence
  (Core / Hyper / Pred / Succ / Elim are resolution instances);
- `subsumption_sound` — deriving `→ B(x)` in the context of `A` gives `O ⊨ A ⊑ B`;
- `unsat_sound` — deriving the empty clause gives `O ⊨ A ⊑ ⊥`;
- `paramodulation_sound` — the `Eq` rule (rewriting under a derived equality, the
  `Factor`/number-restriction machinery) is sound under a congruence model.

Axiom audit: every theorem reduces to `[propext]` only.

Completeness is proved for the **two foundational directions** the calculus
combines — disjunction and existentials — by the two methods the thesis uses.

### Completeness, disjunction direction — `ContextCalculus/CompletenessProp.lean`
**Refutational completeness of propositional resolution** (the fragment on which
the earlier Horn-only reasoner was unsound):

- `completeness : Unsat S → Derivable S ⊥` — every unsatisfiable finite clause
  set is refuted by resolution.

Proof: induction on the number of atoms, Davis-Putnam conditioning
(`condTrue`/`condFalse`), lifting lemmas `lift_true`/`lift_false`, invariants
`condTrue_pos_no_p`/`condFalse_neg_no_p`.  `sorry`-free; axioms `[propext,
Classical.choice, Quot.sound]`.  On the function-free fragment the engine's
saturation *is* propositional resolution, so this is soundness + completeness of
the disjunctive core.

### Clause-level completeness, on the engine's own clauses — `ContextCalculus/CompletenessClause.lean`
`CompletenessProp` proves completeness over a *separate* set-based clause type;
this file transports it onto the engine's actual `Clause Lit` / `Derivable` (the
ones `Basic.lean` proves *sound*), via a clause map `toP` (lists→finsets) that
commutes with resolution (`toP_resolvent`) and a step-for-step lifting (`lift`):

- `completeness` — `Basic.Derivable` refutes any propositionally unsatisfiable
  finite clause set (derives the empty clause);
- `unsat_complete`, `subsumption_refut_complete` — the classification corollaries
  (`O ⊨ A ⊑ ⊥` / `O ⊨ A ⊑ B` ⇒ the engine derives `⊥`);
- `subsumption_refut_iff`, `entails_refut_iff` — the **decidability capstone**:
  pairing these with `Basic`'s soundness, `O ⊨ A ⊑ B` (and more generally `O ⊨ C`
  for any ground clause `C`) holds **iff** the engine refutes `O` + ¬`C`;
- `model_existence` — contrapositive: a clause set the engine cannot refute has a
  model.

`sorry`-free; axioms `[propext, Classical.choice, Quot.sound]`.  This is the
completeness counterpart of `Basic`'s soundness on the **ground/propositional**
layer (Core/Hyper/Pred/Elim).  The orthogonal term-generating `Succ` layer
(instantiating clauses at fresh successor terms `f(x)`) is the existential
direction below. The production CB surface fuses these layers through its
source-bound closure, finite ordering, and canonical-model certificates.

### Completeness, existential direction — `ContextCalculus/CompletenessEL.lean`
**First-order completeness of consequence-based reasoning for EL**, via a
canonical model with genuine existential witnesses (the ELK case the
Tena-Cucala calculus generalises, and the existential/Succ–Pred direction the
propositional theorem does not cover):

- closure `Sub`/`Edge` = the engine's Core/Hyper/Succ/Pred on Horn EL clauses;
- `canon_models : models (canon O) O` — the canonical interpretation (domain =
  concept names, existentials witnessed by `Edge`) models the ontology;
- `completeness : (O ⊨ a ⊑ C) → evalN (canon O) C a` — semantic entailment is
  derived by the closure;
- `sub_sound` — soundness of the closure (mutual recursor).

All of `CompletenessEL` is **fully constructive — no axioms at all**, `sorry`-free.
This is genuinely first-order (∃R.C, roles, role hierarchy, canonical model),
not propositional.

### Full pure ELC normal forms — `ContextCalculus/ELCompletion.lean`

The Rust ELC worker's pure route accepts this normal-form vocabulary: NF1–NF7,
explicit top and bottom, existential bottom propagation, role hierarchy,
reflexive roles, and role chains.

- `sub_sound` / `edge_sound` prove soundness of every completion rule;
- `canon_models` constructs the canonical model over contexts not labelled
  bottom and proves that it satisfies every normal form;
- `top_bottom_sound` / `top_bottom_complete` justify the ELC inconsistency
  readout;
- `subsumption_complete` proves named-concept completeness, with an
  unsatisfiable subject represented by its bottom label.

These results certify the mathematical closure relation. The executable V5
wire checker connects the optimized materialization, normalization and residual
certificate modes, finite symbol table, and ID-level output to this relation.

### ELC frontend normalization — `ContextCalculus/ELNormalization.lean`

`SourceAxiom` gives semantics to the EL axioms reconstructed from normalized
frontend Horn clauses. `normalizeDirect` covers top inclusion, unary and binary
conjunction, bottom, existential introduction and elimination, role inclusion,
role chains, and reflexivity. `normalizeDirect_sat_iff` proves each successful
translation preserves and reflects satisfaction, while `models_direct_iff`
lifts the result to complete directly normalized axiom lists. N-ary conjunction
expansion uses an extended concept signature whose fresh concepts denote exact
prefix intersections. `compileConjunction_sub_reflects` and
`compileConjunction_sub_preserves` prove subclass expansion in both directions;
the corresponding bottom theorems prove the same for disjointness chains.
Executable whole-list normalization, deterministic sorting, auxiliary-name
validation, and source identity are checked by the V5 certificate wire.

`ContextCalculus/ELRawNormalization.lean` models the recursive raw term and
equality-free atom envelope and supplies executable recognizers for direct ELC
clauses and paired existential-introduction clauses. The recognizers reject
split or collapsed variables, reversed role wiring, nested Skolem arguments,
and mismatched source/function pairs. `rawExistentialPair_sat_iff` proves the
paired raw clauses equisatisfiable with `A ⊑ ∃R.B` by extracting and extending
the Skolem function interpretation. The same module proves semantic
equivalence for every canonical direct raw family: subclass and bottom bodies,
existential elimination in both atom orders and its top-filler form, role
inclusion, reflexivity, and connected role chains in both orders. The remaining
`RawDirectEvidence` and `RawDirectCertificate` types make normalization
proof-producing: `certifyRawDirect` returns the source axiom together with the
exact canonical input equality and semantic witness, or fails closed. Whole-list
normalization is certified for direct forms by `RawDirectListEvidence.models_iff`
and executable `certifyRawDirectList`. For already paired existential entries,
`modelsRawExistentials_sat_iff` proves that globally unique Skolem IDs permit
one shared raw interpretation and preserve and reflect the complete source
existential list. `certifyRawELList` then produces indexed evidence for a mixed
list of direct clauses and frontend-adjacent existential pairs, rejects orphaned
halves and reused function IDs, and yields the whole-list equivalence theorem
`RawELListCertificate.models_iff`. Proving the adjacency invariant against the
Rust stream and the certificate-wire connection remain open. For conjunction
normalization, `certifyNaryConjunction` validates the exact NF2 prefix chain and
`NaryConjunctionCertificate.sat_iff` proves that the chain preserves and
reflects source models while fixing all source symbols. Whole-ontology
composition is carried by `SourceOntologyNormalEvidence.models_iff`, and
`RawToNormalCertificate.models_iff` connects an exact mixed raw stream to its
complete shared NF1–NF7 ontology. Wire version 5 carries that raw stream,
finite variable signature, Rust's symbol table, and exact conjunction-prefix
origins. `ELCompletionWire` checks the reconstructed normal ontology against
Rust's emitted ontology before accepting its completion certificate.

### Fail-closed portfolios and routing — `ContextCalculus/Certification.lean`

Workers have four explicit outcomes: publish, defer, error, and timeout. The
module proves that sequential fallback preserves soundness and completeness
when the selected portfolio is sound and covers the input. It proves the same
for races under explicit faithfulness and liveness obligations, then composes
the result through profile-based routing. Engine-specific and router-refinement
proofs must discharge those obligations; the generic theorems do not assume
that the Rust implementations already do so.

### Exact ELC state contract — `ContextCalculus/ELCompletionRefinement.lean`

This module isolates the representation-refinement target for
`elcomplete.rs`. `ClosedState` says that a materialized pair of subsumption and
edge relations contains Rust's initialization facts and is closed under every
pure ELC rule. `SoundState` says every stored fact has a derivation.

- `ClosedState.sub_complete` / `edge_complete` prove closure completeness;
- `sub_iff_of_exact` / `edge_iff_of_exact` prove extensional equality when the
  state is also sound;
- `entails_iff_materialized` proves the taxonomy readout exact;
- `unsat_iff_materialized` proves the inconsistency readout exact.

The executable proof must still show that Rust's recognizer and worklist
produce a state satisfying these two structures. The contract makes this a
finite list of implementation obligations rather than another semantic-model
proof.

### Executable ELC proof traces — `ContextCalculus/ELCompletionCertificate.lean`

This module defines a finite certificate step for every pure ELC inference and
an executable `checkTrace`. The checker validates source normal forms and
requires each premise to occur later in the reverse dependency trace.
`checkTrace_sound` proves every accepted fact derivable, while
`checkedTrace_soundState` turns acceptance into the `SoundState`
obligation used by the materialization theorem. `checkClosedTrace` exhaustively
checks the complementary `ClosedState` obligation over finite interned
signatures. `checkedTrace_exact` proves that passing both executable checks
yields exact taxonomy and inconsistency answers. `ELCompletionWire.lean`
discharges the finite Rust certificate wire obligation for normalized pure ELC.

### ELC wire checker — `ContextCalculus/ELCompletionWire.lean`

The versioned JSON decoder validates every numeric id against a finite `Fin n`
signature before constructing clauses or proof steps. Version 4 also validates
the exact raw ontology, variable IDs, and collision-free semantic origin table,
then invokes `certifyRawToNormal` and compares the resulting normal ontology
extensionally with Rust's emitted forms. The native
`elc-cert-check` executable checks the trace, closure, complete active Rust
context set, materialized Rust subsumption and edge stores, ID-level output,
finite symbol table, named output, and inconsistency flag.
It decodes residual source clauses, local variable/function origins, compiled
atoms, and canonical witness pins, then independently checks the exact formal
compilation relation. Pure and residual-certified production answers use the
same source-bound publication certificate.
`active_subsumption_exact` proves the active materialization semantically
exact. `public_subsumption_sound` and
`public_named_subsumption_sound` prove publication soundness; their
`complete_of_satisfiable` counterparts prove completeness for reportable
subsumptions of satisfiable subjects. `public_inconsistent_exact` proves the
published flag equivalent to semantic unsatisfiability. The Rust worker invokes
this executable when `KM_ELC_LEAN_CERT_CHECKER` is set.
`KM_ELC_LEAN_REQUIRED=1` makes the boundary mandatory and declines without
output if configuration, generation, serialization, process execution, or
verification fails. On acceptance it publishes the checked named relation
directly. The complete capstone is `ELCompletionPublication.lean`, and
`run-elc-certification-gate.sh` audits its axioms and the cross-language
fail-closed path.

### Hypertableau certificate checkers — `ContextCalculus/HypertableauWire.lean`

`HypertableauEqualityNormalization.lean` proves the preprocessing step used for
positive equality premises. A certificate supplies equality paths from every
variable to its selected representative and checks that every removed premise
collapses. `BodyEqualityNormalization.modelsClause_iff` proves per-clause model
equivalence, and `models_iff` lifts it to whole ontologies. The Rust producer now
performs this normalization before trigger indexing. The executable wire
checker validates the encoded source ontology and representative paths.

`HypertableauDirectProjectionWire.lean` checks the preceding direct
source-to-HT boundary. It resolves source concept, role, and variable names
against duplicate-free finite tables, independently decodes the target, and
accepts only exact whole-ontology equality. Build its native executable with
`LEAN_NUM_THREADS=2 lake build ht-projection-cert-check`. Checker-enabled Rust
requires this projection checker and publishes nothing when source evidence is
missing. `HypertableauSkolemProjection.lean` proves the exact common-body unary
Skolem role/filler pair equisatisfiable with the HT existential that replaces
it, in both directions. `mixedSkolemProjection_sat_iff` composes any finite
uniquely named pair list in one shared Skolem interpretation together with
untouched direct clauses. Rust now enforces the theorem's identical-body,
singleton-head, and `R(x, f(x))` / `C(f(x))` preconditions. Bottom-head erasure,
cardinality replacement, and nominal/ABox compilation still require additional
projection constructors.

`HypertableauMixedProjectionWire.lean` provides that constructor's checked
wire semantics. It independently resolves direct clauses and Skolem-pair names,
requires globally unique function keys, and accepts only when the projected and
actual target clause sets coincide. `ht-projection-cert-check` dispatches both
mixed and direct documents. Rust emits mixed evidence for the exact simple
one-role/one-filler constructor and requires this checker before certified HT
publication. More general filler-definer and domain-propagation shapes remain
fail-closed.

`HypertableauSkolemDefinerProjection.lean` proves the general finite-filler
case. It represents the generated filler concept as `none` in an
`Option Concept` signature, constructs it as the exact filler intersection,
and proves source-to-target soundness and target-to-source completeness while
preserving all original direct clauses.

`HypertableauSkolemBundleListProjection.lean` composes every such bundle in a
finite ontology. Each fresh definer has the structural name `Sum.inl i`, every
source concept has the disjoint name `Sum.inr c`, and all uniquely keyed
Skolem witnesses live in one shared function interpretation. The module proves
soundness, completeness, and whole-ontology equisatisfiability for the lifted
direct clauses, every generated existential, and every generated definer
implication simultaneously.

`HypertableauConceptRenaming.lean` proves the model transport from that
structural signature to arbitrary finite production concept identifiers.
`HypertableauBundleProjectionWire.lean` uses it in a native checker: source
concepts and generated definers must map injectively into the target symbol
table, all names and local variables are resolved independently, Skolem keys
must be unique, and the complete reconstructed and claimed target clause sets
must agree. Every accepted document has proved source/target
equisatisfiability. Rust emits this document for exact common-body
multi-filler bundles, and a production integration test invokes the native
checker on the complete target and a tampered omission. Role-domain extras
remain open and therefore continue to fail the exact target comparison.

`HypertableauDomainProjection.lean` proves the extra domain consequences that
Rust emits beside an existential are redundant. Two-variable role-inclusion
and domain clauses reconstruct their semantic relations, and
`add_domainConsequences_iff` proves every finite set of source-role or
super-role domain conclusions preserves the complete model set. Mixed-wire
reconstruction of the role closure and domain premises remains open.

`Hypertableau.lean` defines the guarded finite-branch semantics, sound
hyper-rule branching, exhaustive refutation trees, and canonical-model endpoint.
`HypertableauCertificate.lean` checks finite saturated SAT branches, while
`HypertableauRefutationCertificate.lean` checks every child of a finite UNSAT
refutation. `HypertableauWire.lean` bounds-checks versioned JSON and dispatches
only decoded evidence to those proved checkers. Build the native executable with
`LEAN_NUM_THREADS=2 lake build ht-cert-check`. The separate complete-taxonomy
decoder is built with
`LEAN_NUM_THREADS=2 lake build ht-taxonomy-cert-check`.

For the HT milestone gate, run `lean/run-ht-certification-gate.sh` from the
repository root. The gate builds the complete Lean development, requires the
actual checker executables, exercises all six direct/mixed/bundled source
taxonomy routes through Rust and Lean, and runs the publication and fail-closed
integration suite. Unlike the individual conditional Rust tests, the gate
fails when a checker executable is absent.
The SAT checker is exact for its endpoint contract:
`checkSat_eq_true_iff_valid` proves acceptance equivalent to guardedness, clash
freedom, witness completion, and saturation. For a blocked fold,
`FiniteFoldCertificate.check_complete_of` makes those same four properties the
complete concrete acceptance obligation.

`HypertableauEqualityCertificate.lean` and
`HypertableauEqualityWire.lean` add version-2 evidence with exact
finite equality closure. The checker validates every merge, representative,
and path to that representative without assuming distinct certificate nodes
denote distinct domain elements. `ht-cert-check` dispatches both versions; the
same version-2 decoder is available separately with
`LEAN_NUM_THREADS=2 lake build ht-eq-cert-check`. Version 2 accepts global SAT
evidence only after constructing a nonempty quotient model and checking every
guarded grounding modulo equality. It checks both polarities of individual
subsumption and concept-satisfiability queries against quotient models or
closed equality-aware refutations. Complete equality-aware taxonomy batch
evidence remains fail-closed.
`checkEqSat_eq_true_iff_valid` also proves the converse: equality-path-valid,
guarded, quotient-clash-free, witness-complete, saturated endpoints are always
accepted. Thus checker rejection corresponds to a concrete failed endpoint
obligation rather than an uncharacterized implementation gap.
The cardinality checker has the matching exactness result:
`checkEqSatWithCardinality_eq_true_iff` proves acceptance exactly when that
endpoint contract holds and the equality-quotient model satisfies every
minimum or maximum cardinality definition.
The equality-aware blocked-fold boundary exposes the same contracts through
`FiniteEqFoldCertificate.check_eq_true_iff_materialize_valid` and
`checkWithCardinality_eq_true_iff`. These theorems deliberately leave concrete
fold saturation preservation as an explicit obligation.
`FiniteEqFoldCertificate.check_of_base_valid_roleFree` discharges that
obligation completely for role-free clause bodies. Supporting lemmas show that
all folds preserve equality validation, quotient clash freedom, existing
witnesses, and base closed facts. Role-bearing bodies remain the precise
pairwise-blocking proof boundary.
`FiniteEqFoldCertificate.mem_foldedEdges_iff` gives exact provenance for copied
edges, and `closedRole_implication` uses it to preserve every base role
implication through the fold. This covers the sub-role/same-orientation bridge
part of the remaining role-bearing boundary.
Full pairwise signature equality now implies the explicit fold-label contract.
Using it, `closedForwardConcept_implication` and
`closedTargetConcept_implication` preserve the two normalized single-edge
concept propagation orientations across copied blocker edges.
Certified folds now materialize incoming and outgoing blocker edges. The
outgoing-only construction was incomplete for reversed role heads.
`closedInverseRole_implication` proves the corrected fold preserves
`R(x,y) → S(y,x)`, while the earlier propagation theorems now cover either
orientation of copied premise edge.
The `EqFoldTests.chainFold` counterexample proves that these conditions still do
not preserve a binary role chain: a valid base endpoint and two nodes with equal
full pairwise signatures can produce a new mixed chain grounding after the
fold. The ordinary finite checker correctly rejects that candidate. This rules
out completing the proof by claiming one-round finite fold saturation.

The production Rust worker obtains its global consistency verdict and evidence
from the total certification search, then publishes only after the native Lean
checker accepts that evidence. It does not use the optimized tableau as a
verdict oracle at this boundary. Its certified constructor uses direct full-label pairwise
blocking, including predecessor labels and bidirectional connecting-role sets,
and materializes those folds as ordinary candidate edges. It also emits
exhaustive global UNSAT refutations when finite search closes over concept,
role, existential, and equality facts. Certified full-pairwise mode lazily
enumerates every finite grounding and doubles the node frontier only when a
branch reaches it. Explicit diagnostic node limits remain fail-closed.
It can also emit individual subsumption and unsatisfiable-concept refutations,
plus finite countermodels for non-subsumption and concept satisfiability. The
checker verifies that each refutation starts from exactly the declared query
labels and that every countermodel contains its declared query labels.
`HypertableauTaxonomyCertificate.lean` proves exact taxonomy materialization
from a complete set of either-polarity decisions.
`HypertableauTaxonomyWire.lean` accepts exactly one concept decision per named
class and a square row-major decision matrix for all ordered pairs. The Rust
worker publishes the named taxonomy directly from this matrix only after both
the global and taxonomy native checkers accept.
`HypertableauMixedTaxonomyWire.lean` preserves that version-1 format and adds a
version-2 matrix in which each cell may independently contain the ordinary
finite evidence or equality-quotient evidence. Both variants refine to the
same semantic decision before total matrix coverage is proved, so an accepted
mixed matrix has the same exactness theorem as an equality-free matrix.
The refutation checker has an explicit fresh-witness rule: it verifies that the
target node occurs in no prior fact, binds that node to the semantic existential
witness, and then checks the recursively materialized edge and filler label.
The Lean checker treats all Rust choices as untrusted and accepts only an exact
finite model or a closed refutation tree. Lean also proves the finite signed-label
bound behind equality/subset blocking: every path longer than the number of
possible signed labels contains an earlier exact-label blocker, and transfer to
that blocker preserves all signed concept facts. The finite-fold checker then
validates role and witness obligations on the materialized graph. Finite
successor slots and the role-sensitive signature depth bound also construct a
finite type of blocked node addresses, supplying the finite-node premise for
the strict branch-progress theorem. Lean further proves that strictly increasing
child identifiers and refusing to expand an earlier-signature duplicate exclude
every overlong all-expanded path. Certified Rust mode 6 checks those concrete
predecessor and terminal expansion invariants before publishing SAT evidence.
For ALC(H), terminal labels equal the relevant expansion-time parent labels.
Iterative deepening removes the producer's historical assignment and implicit
node caps. Once a blocked node
universe is fixed, `HypertableauTermination.lean` proves that ordinary,
equality-aware, and cardinality-aware evidence search has only finitely many
strict branch updates and finitely many duplicate-free progress traces. The
Rust producer enforces that strict-progress premise at every recursive
certificate call. A well-founded exhaustive-search theorem now proves that a
finite strict-growth transition system closes its root or reaches an open leaf.
`HypertableauTerminal.lean` specializes this to HT: once concrete transitions
expose every obstruction and combine exhaustive closed children using
`Refutes`, the root is refuted or a reachable canonical branch models the exact
ontology. `HypertableauSearch.lean` gives the exact finite representation of
labels, edges, and obligations, proves both representation round trips, and
proves strict growth for each absent branchable head and fresh witness. Its
exhaustive step type has exactly one child per disjunct or one fresh-witness
child; refuting those children constructs the matching `Refutes` parent. The
finite completeness theorem is specialized directly to these guarded facts.
The active-node set is now defined exactly from labels, both edge
endpoints, and obligations. Freshness is equivalent to absence from that set,
and spare finite capacity yields a fresh target. A blocked address below the
signature depth can be extended by one successor slot; an unused exact
extension is fresh. `RootedAddressRefines` checks that an occupied canonical
extension already carries the exact role edge and filler label, and
`atWitnessAddresses_obligationAddressInvariant` turns that fact into the fresh
supply required by exhaustive search.
`HypertableauTerminal.lean` also proves that every branch exposes a
clash, an unwitnessed existential, an undischarged grounding, or an exact
canonical model. `HypertableauRoleBlocking.lean` proves the certified full
pairwise signature is finite and repeats on long paths, and the Rust certified
constructor uses the corresponding direct blocking mode. Every concept and
ordered subsumption cell in the complete taxonomy matrix now uses the same
total certification search from its exact root labels. Inverse roles, nominals,
and native ABoxes remain outside this certified HT fragment.

### Equality-aware HT refutations – `ContextCalculus/HypertableauEquality.lean`

`HypertableauEquality.lean` extends abstract branch states with an explicit node
equivalence relation. A realization must map equivalent nodes to one domain
element. Equality-head assertion takes the generated equivalence closure, and
`EqState.merge_realized` proves that every model satisfying the equality head
realizes the merged branch. The generalized branch theorem accepts concept,
role, existential, and equality heads without a semantic side condition.

`EqRefutes.sound` composes equality merges with fresh existential witnesses and
detects complementary labels modulo node equivalence. The finite equality
checker refines the implementation's merge forest using explicit
representatives and paths. Version-2 JSON and the Rust producer connect global
and individual-query SAT/UNSAT evidence to this checker. The bounded Rust
refutation search and its Lean contract distinguish checked closure, an open
branch, and an exhausted frontier. Saturated open leaves now retain their exact
active-node quotient and become conclusive only when the executable equality
model checker accepts them. Checked closure and checked quotient models cover
both terminal meanings.

`HypertableauEqualityBlocking.lean` defines the corresponding full pairwise
signature over equality-closed labels and role edges. It proves finite
signature repetition and the resulting injective-path depth bound. The checked
frontier wire connects this bound to total executable iterative deepening.

`HypertableauEqualityBlockingCertificate.lean` treats the concrete fold as
untrusted input, materializes blocker edges modulo the supplied checked
equality quotient, and proves that acceptance by the ordinary equality model
checker yields a model of the exact ontology. The Rust producer uses the same
closed pairwise signature and fail-closed materialization boundary.

`HypertableauEqualitySearch.lean` carries the same checked rooted-address
frontier used by equality-free search. Its doubling theorem proves that a
genuine node-budget frontier cannot recur forever. The Rust frontier producer
reconstructs and validates those exact addresses before deepening. A rejected
finite fold is a different outcome: Rust now deepens and retries, but no theorem
yet proves that such rejection eventually stops.

The distinct-cardinality search uses the same three-way boundary through
minimum expansion and maximum-merge branching. Its checked closure theorem
excludes models satisfying both the exact ontology and its decoded cardinality
definitions. `HypertableauCardinalityFrontierWire.lean` checks tagged rooted
addresses for ordinary witnesses and for each minimum-definition witness
index. `HypertableauCardinalitySearch.lean` proves that these checked frontiers
cannot persist through iterative doubling. Equality-quotient pairwise blocking
folds a saturated open branch into a finite candidate, and
`FiniteEqFoldCertificate.checkWithCardinality_models` proves that an accepted
candidate models both the exact ontology and all decoded cardinality
definitions. This is a sound acceptance boundary, not a completeness theorem:
inverse roles with counting lack the finite-model property, so a complete
certificate cannot require every satisfiable input to have an ordinary finite
quotient model. The remaining HT work must check a regular cyclic completion
graph and connect the Rust blocker and search to its infinite-unravelling
certificate.

`HypertableauUnravelling.lean` begins that construction with a typed path domain.
Each successor step records its finite target, role, and a natural-number witness
slot accepted by an explicit slot-admissibility relation.
`unravelling_obligation_witness` proves redirected completion obligations have
satisfying authorized path successors at strictly greater depth.
`unravelling_minimum_witnesses` proves `n` finite witness slots become an
injective family of `n` semantic successors even when slots reuse the same
finite graph node. `UnravellingDirectSuccessor.key_injective` proves all direct
semantic successors inject into their authorized `(target-node, slot)` keys,
which is the finite bound needed for the maximum-cardinality direction.
`unravelling_modelsCardinalityDef` proves these finite minimum/maximum
obligations imply satisfaction of one semantic cardinality definition, and
`unravelling_modelsCardinalityDefs` lifts the result to the complete decoded
side channel.

The same module now defines `UnravellingRole`, the inductive regular role
closure generated by direct path edges, subroles, inverse bridges, binary
chains/transitivity, and reflexivity. The corresponding constructor theorems
prove each normalized role rule in the regular interpretation.
`UnravellingRoleRules.SimpleExact` states the SROIQ simplicity boundary for one
number-restricted role. The per-definition and list-level transfer theorems
prove direct minimum cardinalities survive regular closure and direct maximum
cardinalities survive whenever their role is `SimpleExact`. Executable rule
decoding and simplicity validation remain.

`RegularHoldsAtom`, `RegularDischarges`, and `RegularSaturatedFor` state finite
completion obligations at assignments into the path domain while using the
full regular role closure. `regularUnravelling_regularHoldsAtom` proves these
syntactic facts semantically, including fresh authorized witnesses for
existential obligations. `regularUnravelling_models_of_saturated` is the model
capstone: a clash-free, witness-complete regular saturation of every guarded
ontology clause yields a genuine model. The remaining gap is executable: a
checked Rust completion graph must establish regular saturation, redirect
compatibility, decoded role rules, simple-role exactness, authorized slots, and
the equality/nominal-root conditions.

The same module gives the role partition an executable target through
`NormalizedRoleClause`. Its four constructors translate exactly to subrole,
inverse-role, binary-chain/transitivity, and reflexive HT clauses. Authorized
role clauses and lists are modeled directly by the regular role relation.
`regularUnravelling_models_partition` therefore asks the checker for regular
path saturation only on the residual guarded clauses, not on role hierarchy or
chain clauses that already hold by construction.

`EndpointRole` projects every regular path-role edge to the finite completion
graph while retaining redirect, subrole, inverse, chain, and reflexive closure.
Endpoint truth and discharge then replace assignments over infinite paths with
assignments over finite nodes. Residual role and equality heads are rejected;
concept and existential heads lift back to each original path.
`regularUnravelling_models_partition_of_cover` accepts a certificate-supplied
finite role-edge cover that contains every projected edge and checks all
residual bodies against that cover. The cover may contain extra edges: this is
sound and fail-closed because it only creates additional discharge obligations.
This theorem is now the semantic target for the executable regular-certificate
wire.

`HypertableauRegularCertificate.lean` implements that finite trust boundary.
`FiniteRegularCertificate` stores untrusted finite graph facts, redirect and
role-cover tuples, decoded role rules, normalized role clauses, and residual
clauses. Its Boolean checker explicitly enumerates all finite nodes and variable
assignments. `coverClosedB_sound` proves accepted cover tuples contain every
direct, subrole, inverse, chain/transitive, and reflexive endpoint edge.
`check_models` proves acceptance yields an infinite regular model of the exact
decoded ontology. The checker contains no classical `decide` shortcut; native
tests exercise both acceptance and fail-closed rejection. Cardinality slots,
equality/nominal roots, JSON decoding, and the Rust producer remain separate
work.

`HypertableauRegularWire.lean` supplies the bounded JSON decoder for this
certificate. It checks every natural-number node, concept, role, and variable
ID before constructing a `Fin`; requires a positive node count; and requires
the redirect vector to contain exactly one in-range target per node. Wire forms
cover all current regular graph facts, role rules, normalized role clauses, and
residual clauses. `DecodedRegularCertificate.check_models` carries successful
decode and Boolean acceptance through to the exact model theorem. Cardinality
slots, equality/nominal roots, and the Rust producer remain pending.

`HTRegularCertCheck.lean` exposes this decoder and checker as the native
`ht-regular-cert-check` executable. It distinguishes malformed input, rejected
semantic evidence, and file errors by exit status. Checked-in positive and
malformed-redirect documents exercise the command-line boundary.

`HypertableauRegularCardinalityCertificate.lean` extends the regular model with
explicit authorized witness slots and complete minimum/maximum definitions.
`SyntacticallySimple` excludes every role-closure constructor that could add an
edge for a number-restricted role, and
`simpleExact_of_syntacticallySimple` proves all such semantic edges remain
direct. The finite certificate's Boolean simplicity test is proved sound.
`FiniteRegularCardinalityCertificate.models` combines authorized minimum
witnesses, finite maximum-key bounds, and simple-role exactness to produce one
interpretation modeling both the exact ontology and all cardinality
definitions. The minimum/maximum validity conditions still need their explicit
Boolean checker and bounded wire representation.

The same module now implements the explicit Boolean cardinality checker.
Minimum definitions enumerate node witnesses and require their exact indexed
slots. Maximum definitions enumerate every `bound + 1` selection from the
finite slot list and reject any authorized selection with distinct
`(target,slot)` keys. The soundness proof maps a hypothetical semantic key
family back to slot-list indices and contradicts that exhaustive check.
`check_models` is the executable capstone for the ontology plus cardinality
semantics. Only the bounded cardinality wire remains at this layer.

`HypertableauRegularCardinalityWire.lean` adds that bounded wrapper. It decodes
authorized source/role/target/slot tuples against the base graph bounds and
reuses the checked cardinality-definition decoder. Successful decode plus
Boolean acceptance flows through
`DecodedRegularCardinalityCertificate.check_models`, yielding one regular
interpretation for the exact ontology and all cardinality definitions. The
remaining regular HT semantic extensions are equality and nominal roots.
`HTRegularCardinalityCertCheck.lean` exposes the combined wire as
`ht-regular-cardinality-cert-check` with the same fail-closed behavior.

The Rust HT certificate producer now constructs the base regular wire for
blocked equality-free branches. It recognizes the four exact normalized role
clause shapes, rejects non-liftable residual heads, records blocker redirects,
supplies finite witnesses for blocked obligations, and computes the least
finite closure under subrole, inverse, chain, and reflexive rules. Cross-language
tests pass the emitted cyclic model and a combined four-rule role cover through
`ht-regular-cert-check`.

Rejected regular candidates are part of the certified producer control
structure rather than an unmodelled retry. Rust enumerates the Cartesian
product of blocker choices and rejects only the complete simultaneous
assignment checked on that attempt. A constituent `(blocked, blocker)` pair
remains available in other assignments. Lean proves that constructor-guarded
fresh-assignment learning cannot continue forever. The production interface
also requires each rejected assignment to be a member of the Cartesian product
generated from that attempt's current source-major blocker options; it cannot
invent an unrelated fresh assignment. Lean implements the same first-fresh
selection used by Rust and proves that selection reports `none` exactly when
every generated assignment has been rejected. The production capstones now
take ordinary executable functions for option reconstruction, candidate
checking, and the post-exhaustion continuation; callers no longer supply a
dependent producer as an assumption. Lean constructs one settled checked
inner outcome for every outer forbidden-pair state. Exact assignment
exhaustion may rerun saturation only when the continuation exhibits at least
one newly forbidden pair; finite strict growth proves that these reruns also
terminate. For the final fold-free retry, Lean now constructs the conclusive
regular-SAT round outcome directly from the blocked runtime terminal and the
serializer's role-cover invariants. Fold-table totality forces every source to
be unblocked, so ordinary runtime witnesses make the regular checker accept;
this endpoint is proved rather than assumed. Lean composes
the settled two-level outcomes with address frontier doubling and source-model
equivalence. The same executable-assignment and expansion capstone covers
regular, equality, cardinality, native-ABox, and combined
native-ABox-cardinality global and taxonomy routes.

Rust implements the outer constructor through one shared
`learn_exhausted_fold_options` transition used by all ten global and taxonomy
loops. It checks that every listed source has a blocker and that inserting the
exposed pair set strictly enlarges the global forbidden set. Tests cover normal
growth, repeated-product rejection, and an empty blocker family.

`HypertableauRegularRouteProduction.lean` now reconstructs the equality-free
open leaf's exact blocker table in Lean. Its sources are precisely nodes with
an unwitnessed obligation; each option is a non-forbidden ancestor with the
same full pairwise blocking signature. A concrete blocked runtime terminal
therefore derives fold-table totality and option non-emptiness and constructs
the executable Cartesian runtime without caller-supplied blocker assertions.
The exhaustion continuation is proof-indexed: it receives a proof that every
generated complete assignment was rejected, so concrete routes no longer need
to assign semantics to an unverified exhaustion state. For the final fold-free
candidate, generated endpoint cover plus raw role closure and identity redirect
prove every cover edge is raw. The regular checker therefore accepts arbitrary
guarded residual bodies, without the former single-direct-role-body restriction.
An optional checked-candidate adapter now makes acceptance definitionally
conclusive, and a filtered-option theorem derives the fresh outer pair required
for expansion from a nonempty source-major blocker table.

The same module constructs a canonical finite certificate by enumerating the
exact labels, edges, and obligations of a decidable finite state. Lean proves
that decoding this certificate recovers the original state. Consequently, a
concrete blocked terminal with no production unwitnessed source yields an
accepted finite SAT certificate directly; this endpoint no longer relies on a
separate serializer-completeness premise.

The module also constructs the full two-level equality-free learning runtime
from the concrete terminal at every outer forbidden-pair set. Production fold
membership proves each option was not previously forbidden, so nonempty exact
assignment exhaustion has a fresh expansion. The constructed outer runtime can
expand only by the exact union of its current blocker options; a checked fold
candidate can only finish, and an empty source table returns the supplied
fold-free result.

`HypertableauRuntimeSearch.lean` now proves finite exhaustive correspondence
for `runtimeNextBlockedFacts`, recomputing the blocker from every recursive
state. `HypertableauRegularRouteProduction.lean` instantiates this theorem with
the exact production blocker. A fixed-budget root is therefore refuted or
descends to a blocked terminal/frontier. The refined leaf theorem attaches the
accepted finite certificate to a fold-free terminal and sends only a terminal
with a nonempty blocked-source table to blocker-assignment learning.

The production route also defines `FiniteProductionBlockingTable`, the checked
target for the Rust blocked-leaf control metadata. It carries the exact finite
state, predecessor map, forbidden pairs, and emitted blocker options. The
explicit finite implementation is proved equal to the mathematical blocking
signature and option reconstruction. The native
`ht-production-blocking-check` requires every predecessor to be strictly
earlier, rebuilds bounded ancestor chains, and compares the complete emitted
option table with Lean's reconstruction. Rust retains `witness_parent`, the
outer forbidden-pair set, and `fold_options` in equality-free blocked leaves;
the regular decision route cannot learn an exhausted option union until this
checker accepts. Wire version 2 also carries every rejected Cartesian fold
assignment. Acceptance proves all options nonempty, complete assignment
exhaustion, exact option and expansion-pair equality, and expansion control for
each blocked source.

`HypertableauEqualityProductionBlockingWire.lean` provides the corresponding
production boundary for equality-aware and cardinality-aware search. It checks
the equality closure and predecessor forest, computes quotient-closed local
concept, obligation, edge, and role-signature data, and reconstructs the exact
blocker table. Equality mode selects the unwitnessed sources; cardinality mode
considers every blockable source and retains exactly the nonempty option rows.
The checker also requires every Cartesian assignment to occur in the rejected
set. Its capstone derives `SourceExpansionControlled` for every emitted option.
For every nonempty accepted table it also derives a blocker pair outside the
prior forbidden set, so unioning the exact emitted pair set is a strict outer
learning step.
Wire version 2 additionally serializes exact cardinality definitions and
markers and asks Lean to replay the finite candidate checker for every
purported rejection. Native-ABox routes carry the complete ABox, root map, and
apart relation in the same blocker document. Their replay checks the ontology
quotient, cardinalities when active, ABox seeds, explicit distinctness,
singleton proxies, and negative role assertions on the same materialized fold.
Acceptance proves that an accepted native candidate constructs one joint model;
outer learning no longer trusts Rust's native rejection label.
The native `ht-equality-production-blocking-check` guards equality,
cardinality, native-ABox, and taxonomy learning transitions in Rust.

The corresponding Lean runtime derives each option list from a finite total
fold relation, proving nonemptiness rather than accepting it from the producer.
Candidate acceptance is restricted to conclusive checked outcomes. Expansion
is restricted to the exact pair union of the exhausted option list, closing
the possibility that a producer could justify progress with unrelated pairs.

`HypertableauProductionGlobalPublication.lean` and
`HypertableauProductionTaxonomyPublication.lean` close the current semantic
publication endpoints. The global Boolean is true exactly for source
satisfiability and false exactly for its negation. Every named concept and
every ordered named-concept pair in each two-level taxonomy route similarly
has an exact Boolean, so negative cells require proved countermodels and cannot
be inferred from missing positive output.

`HypertableauRegularDecisionWire.lean` supplies a checked sum envelope at the
exact normalized-ontology layer. Its decoder accepts only a regular SAT
certificate or a finite document whose evidence constructor is global UNSAT.
The executable checker validates the selected branch, and `check_sound` proves
either a nonempty regular model or absence of every nonempty model. The native
`ht-regular-decision-cert-check` accepts checked-in SAT and UNSAT documents.
Rust emits both envelope branches from one exhaustive decision search, and
cross-language tests pass each through Lean.
`HypertableauNormalizedWire.lean` transports the regular branch through the
checked source-normalization semantics, and
`HypertableauRegularDecisionTotal.lean` composes that transport with the source
decision capstone. The regular source-publication bridge is therefore already
part of the checked route.

### ELC residual canonical-model contract — `ContextCalculus/ELResidualCertificate.lean`

This module proves the semantic principle used by plain `CertMode::Check`.
Adding arbitrary residual axioms preserves soundness of the ELC closure. If the
ELC canonical model satisfies those residual axioms, the same closure is also
complete for taxonomy and exact for inconsistency. The executable corollaries
compose this result with `ClosedState` and `SoundState`.

The canonical domain is restricted to live members of an explicit,
signature-closed concept set. This matches Rust's `concept_names` enumeration
and excludes role-only interned IDs. The module also defines Rust's compiled
concept/role/equality atom language with pinned witness variables and proves an
independent finite Boolean checker equivalent to its clause semantics. The
remaining boundary is proving Rust's source residual compiler and optimized
join checker refine this finite contract. Model-repair mode requires a separate
model-transformation certificate.

### Completeness, disjunction × existential interaction — `ContextCalculus/CompletenessContext.lean`
The propositional and EL files settle the two directions *separately*.  Their
**interaction** — disjunction *and* existentials at once — is the genuinely open
case, because a disjunctive ontology has no least model (the EL construction
breaks) while the propositional theorem has no witnesses.  This file closes it
for ALC by the construction the context calculus actually computes: a **finite
filtration / good-type model** over a saturated context structure.

- a *context* is a `type` (a finite set of concept names — a propositional model
  of the GCIs); disjunction lives here, a type having chosen its disjuncts;
- an *edge* is a `compat`ible pair of types (∀-consequences forward, `∃r.d⊑c`
  back) — the Succ/Pred coherence;
- a type is **`Good`** when it lies in a self-realising set (every existential it
  forces has a witnessing edge inside the set); the good types are exactly the
  contexts surviving saturation, and type-elimination *is* the saturation.

Theorems (`sorry`-free; axioms `[propext, Classical.choice, Quot.sound]`):

- `canon_models : models (canon O) O` — the canonical interpretation (domain =
  good types, existentials witnessed by genuine good-type edges) is a first-order
  model of the ontology;
- `sat_iff_good` — a concept is satisfiable over **all** interpretations iff it
  lies in some good type.  The `→` direction is the *filtration*: any model,
  however large or infinite, collapses to the finite self-realising good-type
  set.  So the construction is sound **and refutation-complete**;
- `subsumption_complete` — `O ⊨ A ⊑ B` iff every good type with `A` has `B`;
- `unsat_iff_no_good` — `O ⊨ A ⊑ ⊥` iff no good type contains `A` (precisely what
  saturation reports when it eliminates every context whose core contains `A`).

`CBALCEncoding.lean` connects this complete ALC semantics to the actual
nested-term clause language used by CB certificates. Existential-right clauses
receive source-indexed unary Skolem functions. `models_restrict` and
`models_extend` prove both model directions, `entailsSub_iff_ctx` proves that
the encoding preserves and reflects atomic subsumption, and
`entailsSub_iff_good` connects it directly to good-type elimination. A failed
encoded subsumption has a canonical countermodel over the finite domain of good
types. This closes the ALC source-encoding theorem; it does not by itself prove
that the Rust context saturation computes that fixpoint.

`CBEqEncoding.lean` extends the same exact bridge to the normalized equational
language from `CompletenessEq`: role inclusions, inverse roles, functionality,
nominals, and arbitrary qualified at-most restrictions. It proves model
restriction and Skolem extension for every constructor, then derives exact
atomic-subsumption and nonempty-domain satisfiability equivalence. The at-most
encoding checks all `n + 1` qualified successors and exposes every pairwise
equality alternative. The production context-state refinement is not included
in this theorem.

`CBRoleChainEncoding.lean` composes arbitrary finite property chains with the
equational source language. `valid_encodeChain_iff` identifies each generated
nested-term clause with its full path semantics, while the combined model
restriction and extension theorems preserve exact subsumption and
nonempty-domain satisfiability. `satChain_transitiveChain_iff` proves that the
special chain `R ∘ R ⊑ R` is precisely transitivity. This closes the normalized
source-to-term semantic layer; production context saturation and publication
remain to be refined to it.

This is strictly more than the two earlier files (it handles disjunction *and*
existential witnesses together) and more engine-faithful than the prior moose
ALC proof, which uses *infinite* Lindenbaum/Zorn maximal types rather than the
finite good-type structure the reasoner actually computes.

### The merging features — `ContextCalculus/CompletenessEq.lean`
The filtration above is the ALC slice; it breaks once the language can force two
successors to be the **same** element (`≤1 R`, `{o}`, inverse roles), because the
model becomes a **quotient** of the Herbrand universe by an equality relation,
not a set of independent types.  This file builds that equality-quotient Herbrand
model — the construction the context calculus computes after grounding a
saturated, terminated (blocked) context structure to ground clauses over the
atoms `C(x)`, `R(x,y)`, `x≈y`:

      π ⊨ G  (a propositional model of the grounding; exists iff G is clash-free)
        ⟶  the quotient  T / ≈π  with  x ≈π y := π(x≈y),
            the congruence the equality axioms in G force π to respect.

Merging *is* the quotient; functional roles are a binary equality clause `π`
satisfies; nominals are `C(x)→x≈o`; inverses are role-atom clauses.  Theorems
(`sorry`-free; axioms `[propext, Classical.choice, Quot.sound]`):

- `congruenceModel_models` — the quotient of any `π ⊨ G` is a genuine first-order
  model of the ontology, **including functional roles (`≤1 R`), nominals, inverse
  roles**, and role hierarchy, on top of the disjunctive ALC core;
- `respectsEq_of_grounds` — the congruence is **derived** from the equality
  axioms in `G`, never assumed;
- `congruenceModel_models` also covers **general qualified number restrictions
  `≤n R.C`** (`OClause.atMost`): the quotient satisfies `≤n` because the `Factor`
  distinctness clauses, instantiated over every `(n+1)`-tuple, force a pigeonhole
  collapse of any `n+1` successors into `≤n` merge-classes;
- `ground` / `grounds_ground` — a **concrete grounder**: over a finite vocabulary
  and Herbrand universe it emits the equality axioms and every ontology instance,
  and `grounds_ground` proves the emitted set satisfies `Grounds`.  So `Grounds`
  is *realised by a verified function*, not an assumed interface;
- `herbrand_complete` / `herbrand_complete_ground` — if the (concrete) grounding
  is **clash-free** (propositional resolution does not derive `⊥`) then `O` has a
  model.  Model existence is supplied by `PropRes.completeness` (clash-free ⟹
  satisfiable); there is **no assumed Herbrand lemma and no assumed grounding**.
  Contrapositively, an unsatisfiable ontology is refuted.

`herbrand_complete_ground` is the capstone: over a finite vocabulary/universe,
clash-freedom of the concrete grounding yields a first-order model covering
disjunction, existentials, universals, role hierarchy, inverse roles, nominals,
and qualified number restrictions `≤n R.C` — the full NExpTime feature set, as a
single quotient construction.

### Blocking termination — `ContextCalculus/Termination.lean`
Discharges the `Fintype` (finite Herbrand universe) premise of `CompletenessEq`.
The engine attaches a **core** (a `Finset CN`) to each context; blocking refuses
to expand a context whose core already appeared on the branch, so every branch is
a list of *distinct* cores.  Since cores live in the finite `Finset CN`:

- `branch_depth_bound` / `context_branch_bound` — every branch has length
  `≤ Fintype.card (Finset CN) = 2^|CN|`;
- `no_infinite_branch` — there is no infinite branch (it would inject `ℕ` into the
  finite core type);
- `reachable_finite` — the set of all branches is finite, and `blockedUniverse`
  is a `Fintype` — exactly what `CompletenessEq.herbrand_complete_ground` needs.

This is the König argument behind blocking (finite branching + finite depth ⟹
finite completion ⟹ saturation halts).

### Optimized saturation ≡ ground resolution — `ContextCalculus/Equivalence.lean`
The engine saturates a context structure, not a flat clause set.  We model its
output faithfully as a `Saturation S N`: the finite set `N` it produces is a
superset of `S`, **resolution-closed**, and **sound** (every produced clause is
resolution-derivable from `S` — every context rule is a resolution/paramodulation
step, the content of `Basic.lean`).  Then (`sorry`-free):

- `derivable_bot_iff_unsat` — ground resolution decides satisfiability:
  `Derivable S ⊥ ↔ Unsat S`;
- `saturation_refutes_iff_derivable` — `⊥ ∈ N ↔ Derivable S ⊥`: the saturation
  refutes exactly when ground resolution does;
- `saturation_refutes_iff_unsat` — and exactly when `S` is unsatisfiable;
- `engine_agrees_ground` — on the concrete grounding: the engine's saturation
  refutes iff ground resolution does, and non-refutation yields a genuine model
  (the congruence quotient), so a non-refutation is justified, not a missed proof.

The full resolution closure is finite (ground atoms are finite) and is what the
engine's **complete (trivial-strategy)** configuration computes, so the model is
non-vacuous and faithful.

### Generated CB validation — `Checker.lean`, `CheckerFO.lean`, `CheckerTerm.lean` + `Validation/`
These files provide a legacy per-example validation path. The mandatory
production CB publication boundary is the source-bound checker exported by
`CBCertificationSurface.lean`:

- `Checker.lean` (propositional) — `checkCert_sound`, `certifies_subsumption`,
  `certifies_unsat`: a resolution certificate over the genuine premises certifies
  the verdict (`O ⊨ A ⊑ B`, `O ⊨ A ⊑ ⊥`), reusing `resolution_sound`;
- `CheckerFO.lean` (first-order, one-level successors) — adds sound **universal
  instantiation** (`inst_valid`) and **paramodulation into a literal**
  (`paraResolvent_sound`), encoding a successor as a one-level term `fₖ(x)`;
- `CheckerTerm.lean` (first-order over a **term algebra**) — generalises
  `CheckerFO` by replacing the integer term code with a genuine term algebra
  `FTerm` (`var i` / `app f t`), so **nested** successors `f(g(x))` are
  first-class.  It reuses the *generic* resolution core of `Basic.lean`
  (`resolvent`, `resolution_sound`) at `Atom := FLit`, and adds, all over the
  term algebra: substitution soundness `inst_valid` (now **unconditional** — no
  `clFree` restriction, since substitution into a term algebra always commutes
  with evaluation), subterm paramodulation `paraResolvent_sound` /
  `evalL_rwL` / `evalT_rwT`, and the checker `certifies_subsumptionT` /
  `certifies_unsatT`.  This is what closes the transitive-role / successor-chain
  verdicts that needed a successor *of* a successor.

`validation/run.sh` runs the real engine, has `certgen_term.py` independently
re-derive every reported verdict from the genuine premises with a layered search
(engine output is *never* an axiom): (a) propositional resolution; (b) unit-driven
Horn forward chaining over the term algebra; and (c) a **complete disjunctive
saturation** — ground resolution over matching-driven instance generation
(positive hyperresolution), which carries residual disjunctions, so it handles
disjunctive case-splitting *and* nested successors **together** (not just Horn).
It emits the `Validation` library where each verdict is a theorem proved
`by decide` — kernel-checked, `#print axioms` = `[propext, Quot.sound]` only.
A green `lake build Validation` certifies the generated example verdicts:
disjunctive subsumption, disjointness `⊥`, a hierarchy, `∃R`/value restriction,
a number-restriction clash, **paramodulation into a literal**, **disjunction over
a successor** (`disjsucc`: `A ⊑ ∃R.(B⊔C), ∃R.B ⊑ D, ∃R.C ⊑ D ⊢ A ⊑ D`, which only
the complete engine derives), **nested-successor subsumptions**
(`trans_test.ofn`'s `A ⊑ D`, built through `f(g(x))`), and — through the real
**`.ofn` front-end** (`py/frontend.py`, reusing moose's `normalise`) — all **21**
subsumptions of `kinship.ofn` (incl. the nominal `Queen ≡ {Elizabeth}`, and the
`…⊑Narcissist`/`Grandparent⊑…` chains), matching the HermiT oracle exactly
(45 verdicts total).

## Certification boundary

Substantial mathematical components are mechanized: the Herbrand construction (soundness
`congruenceModel_models`, completeness `herbrand_complete_ground`), blocking
termination (`reachable_finite`), the saturation/ground-resolution agreement
(`saturation_refutes_iff_unsat`), and a verified checker for supplied
derivations (`checkCert_sound`). The numbered discussion below describes the
legacy per-example validation route. Production publication instead requires
the source-bound CB checker and exact taxonomy capstone.

1. **Checker coverage.**  The per-run validation certifies verdicts by resolution
   (Core / Hyper / Pred / Elim), **Succ** (existentials / value restrictions),
   **number restrictions** (`Eq` / `Factor`), **paramodulation into a literal**
   (superposition), **nominals** (ABox-grounded), and — via `CheckerTerm`'s term
   algebra — **nested successor terms** `f(g(x))` (transitive-role and
   successor-chain subsumptions: `trans_test.ofn`'s `A ⊑ D`, the
   `kinship.ofn` `…⊑Narcissist`/`Grandparent⊑…` chains), and **disjunction over a
   successor** (`disjsucc`).  The `.ofn → clauses` front-end *runs*
   (`py/frontend.py`, reusing moose's `normalise`).  The certified verdict set
   equals the HermiT oracle's on every benchmark (e.g. `kinship` 21/21).  The
   re-derivation is **not Horn-limited**: its third layer is a complete
   disjunctive saturation (positive hyperresolution over the term algebra) that
   carries residual disjunctions, certifying verdicts needing disjunctive
   case-splitting and nested successors at once.  That layer is *bounded* (a
   clause cap), so on an ontology with very many excluded-middle definitions it
   may give up rather than exhaust memory — the classical remedy is the ordered /
   pay-as-you-go strategy (item 2), which we do not re-mechanize; the Horn
   fast-path keeps the common case efficient.
2. **The saturation-strategy completeness — now machine-checked (`sorry`-free).**
   The engine classifies by consequence-based *type-elimination*: seed the
   consistent candidate contexts and repeatedly discard any context whose
   existential demands are no longer realised by a surviving context, to a
   fixpoint.  `ContextCalculus/CompletenessStrategy.lean` (now imported by the
   root module, so it is part of the default `sorry`-free build) proves the
   whole chain unconditionally:
   - `good_iff` — the fixpoint equation an elimination round checks (a type is
     good iff consistent and every existential it forces has a *good* witness);
   - `goodFS_selfReal` + `selfReal_subset_goodFS` — the good types are the
     **greatest** self-realising set (the gfp of the elimination operator `step`);
   - `exists_fixed` + `saturate_fixed` — iterating `step` from the candidates
     **converges** to a fixpoint in ≤ `|candidates|` rounds (a strictly
     shrinking finite chain);
   - `mem_saturate_iff_good` — that computed fixpoint *is* the set of good types;
   - `saturate_decides` — hence the strategy's materialised set decides `A ⊑ B`
     (composing the above with `subsumption_complete`).

   `engine_decides` generalises this to an arbitrary materialised candidate set
   `U` (iterating `step` from any `U` with `goodFS O ⊆ U ⊆ cand O` converges to the
   good types and decides `A ⊑ B`).  **`engine_complete` discharges the `coverage`
   hypothesis outright**: the engine's pre-elimination candidate space, *at the
   type level*, is all of `cand O` (its disjunctive context clauses represent the
   whole consistent-type space — a few contexts standing in for it — which
   elimination trims to `goodFS`), and `goodFS O ⊆ cand O` is `goodFS_subset_cand`.
   So type-level completeness carries **no residual hypothesis** (`engine_complete`
   is in fact defeq to `saturate_decides`).  `coverage_of_seeds` records the
   reason coverage is free: a good type is consistent, and the engine seeds a root
   for every named concept.

   For this legacy type-elimination presentation, the representation refinement
   is separate: the engine manipulates
   disjunctive context *clauses*, not enumerated types, and that its clause
   saturation computes the same `goodFS` is the disjunctive-saturation
   completeness. Production does not publish through this legacy theorem. It
   uses the mandatory source-bound chronological derivation, complete rule
   closure, canonical-model, and exact positive-or-countermodel publication
   checked by `CBCertificationSurface.lean`.

For context on the state of the art: the prior Lean attempt under
`moose/proofs/lean-sroiq-sdd/` proves **ALC** completeness via *infinite*
Lindenbaum types (`ALC.satC_complete`, sorry-free), but its unconditional
context-calculus statement (`TenaCucalaCompleteness`) is *proved false as stated*
(`not_TenaCucalaCompleteness`), and its context-completeness theorems **assume**
the Herbrand construction as a hypothesis (`CompositeRefutationLemma`,
`herb_models_O`) rather than building it.  The files here *build* the
construction with no assumed Herbrand lemma and no assumed grounding: the finite
filtration for disjunctive ALC (`CompletenessContext`) and the full
equality-quotient Herbrand model — disjunction, existentials, inverses, nominals,
`≤n R.C` — for the merging features (`CompletenessEq`).

## Build

```sh
lake exe cache get      # fetch prebuilt mathlib oleans
lake build
```
