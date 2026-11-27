# Three-release completion audit

Current checkpoint: Lean source `fd676bb5` integrates URI character lengths,
decoded binary octet lengths, all current role-normalization obstruction proofs,
and the earlier nominal fact propagation. The full Lean build passes 12,826
jobs, and the aggregate audit checks 73,361 project declarations with only the
three standard axioms. All 509 integrated native controls pass: 309 Lean
query/rule/search/publication controls, 80 datatype controls and 120 Rust
classification/incremental/output controls. The Rust source is `ddc1bad1`,
including the whole-call deadline repair. Exact source, executable hashes and
results are retained in `results/goal-audit/value-length-full-integration/`.

A subsequent proof-root build at `de9e30c4` passes 9,045 jobs and audits all
73,707 project declarations with the same three permitted axioms. It registers
original-source fresh-individual top extraction, Boolean finite-pattern cells
and data-assertion/compound-subclass query reductions. This root-only checkpoint
is retained in `results/goal-audit/pattern-query-root/`; it does not rebuild
native executables or replace the full release gates.

All five gates passed on the older frozen `e5fa5ba1` baseline: 681 successful
Rust test executions, two ignored executions, 2,820 distinct printed axiom
audits and 69,432 declarations in the whole-project audit. The verified receipt
is `results/goal-audit/full-gates-e5fa5ba1/`. These passes do not certify the
later changes or complete either outstanding release.

Strict classification and retained source-session publication check complete
answers against the original input. Direct unsupervised workers and unfinished
extended APIs now refuse strict-mode publication. A public six-family typed
query boundary checks both Boolean polarities, and Java checks its supported
Boolean queries against the committed original source without lenient flags.
Java now checks every top-equivalence bit and restores named-class hierarchy
answers. Other collections remain guarded; the Java serializer/signature and
hierarchy extraction remain explicit trusted boundaries, not proved Java
refinement. The adapter cancellation leak exposed by top probing is repaired.
Safe refusal fixes are not completion of the original full-output certification
goal. The shared checker deadline now covers inherited pipes and startup retries.
Both strict flags also refuse unsupervised JSONL/model output boundaries;
finite-cover incremental and Java modes refuse until independently supported.

Scope decision (Robert, 2026-11-27): role admission is restricted to the
SROIQ regularity condition of HKS 2006, and the target is a complete,
always-terminating decision procedure. `HKS-ROLE-COMPLETENESS.md` records the
proved result: every SROIQ-regular hierarchy passes the strong compiler. On
that domain, the general nominal procedure decides OWL 2 consistency. The
remaining release obligations are also listed there. Undecidability alone does not rule out
refutational completeness; an always-terminating guarantee was stronger than
the user's original unqualified word “completeness.”

`CFG-SOURCE-NORMALIZATION.md` records a universal Lean theorem connecting every
finite grammar-pair encoding to the actual source normalizer's current regularity
check and original OWL semantics. Consistency is exactly grammar-language
disjointness for every fixed datatype map. Together with the external classical
undecidability theorem, this rules out a computable always-terminating complete
consistency decision procedure on that boundary. Six actual textual encodings
also pass the Rust conformance frontend. The universal textual parser/Rust
refinement and internal formalization of undecidability are not claimed.

Audit date: 2026-11-27. Source baseline: published `v1.7.0`, commit
`b576a3a8bebe5413dd202f4e6e9d99a9d6e6c769`, inspected in
`goal/lean-completeness`. The subsequent additions have successful targeted
Lean builds and native integration tests, recorded in
`results/goal-audit/2026-11-27/milestone-validation.json`,
`results/goal-audit/2026-11-27/rule-type-validation.json`, and
`results/goal-audit/finite-model-certificates/validation.json`. The ranked role
construction has a separate source-preservation receipt in
`results/goal-audit/role-ranked-totality/`. These are not a full release
certification result.

The original goal remains three deliveries: benchmark and improve incremental
reasoning, finish Lean certification, and prove and certify completeness in
Lean. Existing fragment completeness and accepted-certificate soundness are
valuable evidence but do not establish completeness for the whole advertised
OWL 2 DL/SROIQ(D) surface.

| Requirement | Evidence | Status | Next work |
|---|---|---|---|
| Incremental release | v1.5.2 audited timings | Delivered | Preserve evidence |
| Publication certification | Strict classification and retained source sessions | Partial | Integrated gates; other result families |
| OWL semantic connection | Proved fragment translators | Partial | Audit whole input surface |
| General nominal completeness | Proof and integrated ordinary/Self search | Proved boundary | Wider source admission |
| Regular role completeness | HKS-regular hierarchies proved inside strong compiler; total decision theorem | Proved for HKS scope | Production admission; OWL-syntax statement |
| Full datatype completeness | String and URI/binary lengths verified; finite DFA counts | Incomplete | Other facets and pattern integration |
| Rule query rows and types | Transport; native regression tests | Verified milestone | Cover remaining rule surfaces |
| Finite object-model decisions | Reference and checked publication | Verified milestone | Complete wider source scope |
| Final releases | Earlier tags exist | Unproven for full goal | Exact-source release gates |

## Incremental milestone: verified existing delivery

[The reproducible audit](../results/goal-audit/incremental-v152/README.md) verifies
the v1.5.2 tag, tag-bound manifest, published evidence hashes, and equality of
the measured implementation and release source trees. Its script recomputes the
five-pair timing medians. For each of CLI and OWLAPI, all 632 completed update
cells out of 640 scheduled cells beat candidate fresh classification; all 79
completed sessions out of 80 scheduled sessions beat candidate fresh sessions.
One ontology times out in all arms. The 7,110 available answer comparisons record
no differences, which is an observation and not a general correctness theorem.
The release contains actual implementation improvements. No additional
performance change is needed to establish this milestone.

## 1. Certification must cover publication, including failed checks

The actual production behavior does not establish per-answer certification:

- `engine/src/lean_checkers.rs:924`, `start_classify`, returns `None` when
  `KM_LEAN_CHECKERS` is unset. `Run.finish` at line 986 rejects recorded
  `rejected` events but returns success when evidence is `cannot_check` or no
  acceptance is recorded. The module documents this behavior at lines 17–23.
- `engine/src/orchestrate/frontend_check.rs:54`, `enabled`, is opt-in;
  `gate` at line 82 accepts `Declined` outcomes and rejects only disagreement.
- `lean/ContextCalculus/KMSupervisorInstance.lean`, `kmSupervisor_sound`, is a
  theorem about the defined `ConcreteSupervisor` and its typed
  `KMRequestedExecution`, not an executable refinement theorem for every Rust
  publication path. Its unconditional coverage theorems concern recognized EL
  and ALC common-source fragments through reference fallback.

Required evidence: enumerate all final publications (native classification,
incremental reuse, Java-facing results, consistency and query rows), bind them
to the exact original input and requested result. Discharge this by proving
the executable refinement or by enforcing accepted certificates on the
certified release surface; the user did not require a particular mechanism
or a change to the default mode. For the latter approach, add
negative integration tests for missing checkers, timeout, unsupported input,
missing certificates, and wrong input/row bindings. Do not label optional
diagnostics as universal certification. Optional checking alone is not a
defect if an independent executable refinement proves the same guarantee.
This audit does not change release policy or silently suppress currently
supported answers.

## 2. General normalized nominal completeness is now proved

`SRIQN/ModelGuidedReindex.general_nominal_complete` now proves that every
nominal model has an actual finite-core realisation on `Fin k`, bounded
solely by the ontology and finite vocabulary. It uses no C2a, finite-domain,
fuel, successful-run or supplied-certificate premise. The model-guided
forest proves termination through strictly increasing finite progress;
certificate extraction preserves neighbour multiplicity and uncounted core
entries. Together with the existing forest soundness,
`consistentN_iff_bounded_realisation` gives completeness at the normalized
`IsALCHOIQ` boundary. See `MODEL-GUIDED-FOREST-PROOF.md`.

`GeneralProcedure` now proves exact executable search and certificate
completeness for every normalized `IsALCHOIQ` ontology. Its runtime streams
core sizes and assignments and compares against the proved geometric bound
without constructing that enormous number. Eight compiled checks passed,
including actual acceptance of a formally proved infinite-only ontology.
The existing C2a procedure retains its smaller bound.

`GeneralDataParts`, `SROIQGeneralReference`, and `GeneralNominalRows` lift the
result to original OWL consistency and six typed query families, retaining
the explicit role and datatype guards. The separate Self transport now uses
`ModelGuidedLoopFree`, `SelfLoopFree`, and `GeneralLoopFreeProcedure`: selected
role diagonals must be absent on every finite core element, including promoted
anonymous roots. This discharges the semantic gap left by the old C2a loop
lemma. Six compiled controls pass, including rejection of a looped hint when
that diagonal is forbidden. The two admission suites contain 34 checks.

The complete root plus loop-free native executable build passed 9,910 build
jobs. These targeted results do not replace all five release gates on the
new source. Optional native source dispatch is being integrated separately;
the default production route is unchanged. See
`GENERAL-NOMINAL-PROCEDURE-PROOF.md`, `GENERAL-NOMINAL-OWL-REFERENCE.md`, and
`GENERAL-NOMINAL-SELF-REFERENCE.md`.

## 3. Role automata need total construction, not a larger fixed budget

`SROIQ/RegularCheck.lean:313`, `regularB_iff`, proves the regularity check exact.
`SROIQ/Automaton.lean`, `acc_iff_gen`, connects the machine language to role
derivations. These pieces already exist.

However, `SROIQ/AutomatonFin.lean:185`, `reachL`, uses `reachIt O 4096 64`.
The positive result `run_mem` at line 219 requires a supplied set of states
passing `closedB`. `OWLFrontend/SROIQDC2aReference.lean:36`, `condB`, demands
that closure for the relevant universal restrictions. `SROIQ/ChainEnc.lean:449`,
`encChain_correct`, assumes `CondC`; its backward model theorem does too.

Required work: resolve the admitted role scope before choosing the complete
construction. A new checked counterexample proves that the current regularity
predicate admits a nonregular word language; a universal exact finite-word
automaton theorem for this predicate is therefore false. This does not prove
reasoning undecidability. The comparison with the printed W3C restrictions and
the stronger ordering in HKS 2006 is recorded in
`REGULAR-LANGUAGE-OBSTRUCTION.md`. Current bounded exploration can decline and
does not prove totality over arbitrary admitted role hierarchies.

The continuation has now proved a stronger obstruction in
`SROIQ/AutomatonClosureObstacle.lean`: one hierarchy accepted by `regularB`
has no finite closed raw-stack state list. Therefore an unbounded breadth-first
search of the same stack representation cannot discharge the obligation.
`ROLE-AUTOMATON-TOTALITY.md` records the checked example, the distinction from
the language semantics, and a proposed separate construction for rankable
transition systems. Neither increasing the fuel nor silently narrowing
`Regular` completes the original scope.

## 4. Datatype scope is explicit; free finite cells are already solved

Read the definitions rather than older module headers:

- `OWL/Datatypes/Cells.lean`, `supportedKind`, now supports all existing base
  kinds, including `normalizedString`, `token`, `Name`, `NCName`, and
  `NMTOKEN`. Their seven exact string cells and cardinalities are proved;
  all 15 paired native controls pass. See `REFINED-STRING-COMPLETENESS.md`.
- `OWL/Datatypes/Oracle.lean:164`, `drSupported`, allows restrictions on
  numeric, floating-point, and date/time kinds, plus length/minLength/maxLength
  on the seven supported string profiles, URI character strings and decoded
  binary octets. Pattern and other unsupported facets remain outside this
  supported predicate.
  Date/time bounds are already supported despite the older header text.
- `OWLFrontend/SRIQDComplete.lean:120`,
  `owlSHIQDReference_isSome_iff`, has `SHIQDChecks` as a condition.
  `OWLFrontend/SROIQDC2aReference.lean:108`, `sroiqOK`, likewise explicitly
  requires every datatype atom to satisfy `drSupported`.

Required work: extend the cell partition, exact value membership/cardinality
semantics, lexical/facet handling, and translation proofs for the remaining
advertised datatype forms, then remove only those support guards discharged
by the new proofs. Keep standard simple-role and source-validity requirements.

Do not redo the free-datatype/finite-cell work: although
`OWL/Datatypes/OracleObstacle.lean:48`, `no_oracle_free_literal`, disproves a
single global oracle, current routes split the theory into parts.
`SRIQN/DataParts.lean:419`, `consistentPartsN_iff`, proves this construction;
`OWLFrontend/SROIQDC2aReference.lean:121`, `sroiqParts`, uses it, and
`sroiqParts_iff` connects it to the OWL datatype map.

## 5. Frontend and query transport need a whole-surface audit

The current code has genuine OWL-level semantics and translations; it is not
limited to a normalized-clause soundness claim. Examples include
`OWLFrontend/Reference.lean:124`, `owlReference_sound`, and
`OWLFrontend/SROIQDC2aReference.lean:168`, `owlSROIQDC2aConsistent_sound`.
The executable `lean/KMOWLReferenceCheck.lean` parses OFN through
`OWL/Parse.lean:1222`, `parse`, before choosing its procedures. The library
theorems concern the resulting typed ontology. No general theorem relating all
Rust frontend transformations or all external syntax/import handling to that
typed ontology was established by this audit.

Required evidence: a constructor-by-constructor admission/translation matrix
for the actual production input surface; source binding across prefixes,
imports, normalization, declarations, annotations, unsupported constructs,
keys, rules, and datatype definitions; and transport from each checked result
to the exact published query. Rejecting an unsupported constructor is honest
but does not complete the original full-scope goal.

`OWLFrontend/RuleGround.lean:1875`, `consistentAtR_rulesOnto`, supplies rule
translation semantics. `OWLFrontend/HintRows.lean:411`, `hintRefuteMR_sound`,
handles a checked refutation row with keys/rules. The new
`OWLFrontend/RuleHintRows.lean` now transports all nine ordinary hint-row forms
through the original rule/key source and includes the OWL built-in class
corollaries. Its eight theorem audits and 17 valid native query cases pass,
including tests of false claims, forged models, unsupported data keys,
requested-row file binding, and mixed batches. The admitted grounding grammar
and producer completeness remain separate obligations.

`OWL/DomainEquiv.lean` and `OWLFrontend/FiniteCoverCompleteness.lean` also now
prove full OWL interpretation transport and the finite object-domain
reduction for nominal covers, with no unique-name assumption. The Rust
partition enumeration, SAT encoding, solver and publication refinement are
still required to certify the executable finite-cover route. Neither this
milestone nor the ordinary rule-query extension closes the full matrix.

## Release acceptance still required

Keep the three deliverables distinct. The earlier release tags establish that
software was published; they do not prove the remaining full-scope obligations.
Before the certification and completeness releases, run every applicable
production gate on the exact intended source, inspect the actual theorem
axiom dependencies and reject `sorryAx`, and test the executable/source/result
bindings plus the refusal paths. Record the new complete-domain theorem and
all remaining hypotheses explicitly. Build logs and clean axiom lists without
that scope check are insufficient.

## 7. Further checked milestones in this continuation

The finite-cover producer now emits actual production SAT assignments, and
`km-owl-finite-model-check` checks them against the original parsed source.
Exact class and axiom evaluation, cardinality counting, model acceptance, and
negative inclusion/type witnesses are proved. A separate theorem connects
nominal covers to bounded Boolean models. The native interoperability suite
passes 72 production/check/rejection checks, including 14 accepted SAT models;
13 existing finite-cover tests and 9 prefix-canonicalization tests also pass.
The integration review found and fixed source-prefix and builtin-looking-IRI
binding errors before this milestone was committed.

`RuleQueryTransport` extends the prior rule-row work to type decisions over
supported rules and object keys. Source rule grounding precedes query-name
addition, and class/individual interpretations are preserved by model
extension. Seven native type verdicts and the 17 prior hint-row cases pass.
Larger unhinted C2a searches remain resource-limited; these tests do not show
practical total search over arbitrary rule inputs.

The new ranked role construction provides a finite closed listing from checked
transition ranks, and its chain-encoding theorem uses a shared model proof.
All 14 legacy encoding definitions and 22 legacy theorem statements remain
unchanged. This supplies a proved total construction on the explicit ranked
domain. Automatic rank synthesis is now proved exact for that same domain:
it succeeds iff a valid rank assignment exists, without supplied annotations.
Runtime adoption, nominal transport and arbitrary admitted-role coverage
remain open; see `ROLE-RANK-SYNTHESIS.md`.

These milestones do not finish the two requested Lean releases. Full admitted-role reasoning, remaining datatype semantics, and executable
publication bindings still require work; general normalized nominal
completeness and its guarded OWL/Self transport are now proved. The five
full release gates are tracked separately from the targeted checks reported
here.

## 8. Complete finite-cover reference and remaining general obligations

`FiniteModelVocabulary`, `FiniteModelEnumeration`, and `FiniteCoverDecision`
now prove and implement a complete object-only nominal-cover reference
decision procedure. It enumerates every interpretation on domain sizes from
one through the explicit cover length. The vocabulary includes source and
query-only symbols, anonymous individuals, and repeated names without a
unique-name assumption. Empty covers are handled explicitly. Consistency and
entailment of every supported object axiom are exact; the search has no
arbitrary fuel. Unsupported inputs are declined before enumeration.

The native reference passes 77 checks (59 decisions and 18 refusals/errors),
and 61 interpreted probes cover the supported constructor families. The
general query interface retains its exact query document with a proof that
it parses to the axiom being decided. The evidence is retained in
`results/goal-audit/finite-cover-reference/`. These results concern the parsed
direct-semantics ontology; they do not establish OWL 2 DL global syntactic
conformance, Rust SAT refinement, or unrestricted SROIQ completeness.

`SRIQN/CountedNeighbours` also proves that the counted neighbours of any
model element form a finite set bounded by the sum of the active upper-number
restrictions. The theorem requires neither C2a nor a finite model domain.
This was the first fanout bound; the subsequent full general nominal
model-to-certificate construction is now proved as described in section 2.

## 9. Strict finite-cover publication and general promotion bounds

The opt-in `KM_FINITE_COVER_CHECK=1` mode now checks an entire production
classification against its original plain OFN snapshot before publishing.
The independent Lean checker validates the complete class signature,
consistency, every class satisfiability bit, and both present and absent
inclusion pairs. Missing or failed checkers, source conversion, unsupported
inputs and additional result families refuse publication without fallback.
All 78 new integration checks and 72 prior model-export checks pass. Tests
found and fixed two post-check name substitutions; checked names now survive
the inconsistent-output and full-IRI rendering paths unchanged. See
`FINITE-COVER-PUBLICATION.md` and
`results/goal-audit/finite-cover-publication/`.

This closes production publication binding for the accepted finite-cover
classification fragment. It does not change the default diagnostic checker
policy or prove every other production route certified. The source parser
and native compiler remain trusted.

The general nominal proof now derives a promotion-depth invariant from
blocking and inherited parent returns, and hence a total core bound for the
modeled introduction operations. It assumes neither C2a nor a finite model
domain. The subsequent model-guided proof discharges reachable quiescence and
certificate extraction through strict finite progress, as described in
section 2; bounded fanout alone would not establish them. See `GENERAL-NOMINAL-PROMOTION-PROOF.md` and
`results/goal-audit/nominal-promotion/`.

The broader axiom audit checks all 67,950 declarations owned by the loaded
project modules at commit `4b8fc17c`, including private declarations, and
finds only the three permitted foundational axioms. The retained report is
`results/goal-audit/project-axioms/`. Later source changes need a fresh audit;
this count does not cover them or replace the production gates.

## 10. Completed historical release gates

All five gates passed for engine/Lean source commit `eaa414b0`: 680 successful
test executions, zero failed, and two ignored executions. The retained logs
also contain 2,649 distinct printed permitted-axiom reports. Initial failures
were missing dependency-cache hash metadata; the affected gates passed after
metadata repair with no source change. Evidence and an archived-source
validator are in `results/goal-audit/full-gates-eaa414b0/`.

A later whole-project audit at `3e111b6e` checks all 68,517 loaded project
declarations, including private ones, and finds only the three permitted
foundational axioms. Neither receipt covers later source changes. The newest
executable general nominal/Self additions still need the complete release
gates; no new release publication follows from the earlier receipts.

## 11. General classification publication and integrated candidate

The new `KM_CLASSIFICATION_CHECK=1` mode checks ordinary classification
candidates against an immutable copy of the original Functional Syntax input.
The producer receives a separate copy with expanded entity IRIs. Acceptance
requires the complete source class signature, exact consistency and class
satisfiability, and every present or absent nonreflexive named inclusion.
The checked rows supply the final output names; no later source reread or
IRI expansion can substitute different names. Missing or failed checkers,
timeouts, approximate candidates and unsupported result families publish
nothing. This is an optional checked classification mode. Its later retained-source
integration checks complete answers before full/delta/cache publication; every
extended query family is not thereby certified.

The initial general checker passed 40 native controls, its production
integration passed 31 checks, and all 78 existing finite-cover controls
passed after sharing the checker protocol. The Rust source is committed
at `71e1d7c3`. The independent native proof receipt binds baseline `e5fa5ba1`
plus its two source modules; it does not claim validation of later changes.
See `results/goal-audit/general-publication/`.

String `length`, `minLength`, and `maxLength` facets now have exact cell,
cardinality, evaluation and oracle proofs at `effb1866`. A syntax-derived
largest bound determines exact-length cells and one infinite tail per lexical
profile. This has no arbitrary cap, but the cell count grows linearly in
that bound. The integrated build passes. Native tests expose a runtime regression: 26 of
28 string-length cases pass, while two small satisfiable cases time out after
30 seconds; the existing refined-string suite also times out on its newly
admitted maximum-length case. Generated code repeats previous counting layers
instead of sharing them. An array-layer implementation with an equivalence
proof is under development; these failures are not semantic decisions. Other unsupported facets, including the arbitrary pattern
interpretation parameter, remain explicit work.

The integrated build combines these changes with ranked nominal/data/Self
role transport. Its fallback preserves the ordinary and Self answers and adds
automatically ranked roles without the old finite exploration cutoff. Direct
controls include a 65-step chain that both old routes decline. The ranked
domain still excludes some accepted role hierarchies; it does not resolve the
nonregular-language obstruction or establish unrestricted completeness.

All five gates subsequently passed on frozen source `e5fa5ba1`. The
newer datatype, ranked-dispatch and general-publication integration requires
its own exact-source gates before a release claim.

The integrated candidate also passes 38 general reference checks, 40 native
classification publication checks, 31 production publication checks, and 78
finite-cover preservation checks. Its whole-project axiom audit is running;
the datatype timeouts still prevent an all-passing validation receipt.

## 12. Runtime integration and retained publication

The array-backed counter repair is proved equivalent and integrated. All 28
string-length controls and all 15 refined-string controls now pass; former
30-second consistency timeouts finish in 1.20 and 1.12 seconds. The full root and
native build passes 12,685 build jobs. The separate legacy classification probe still
exceeds 30 seconds in that snapshot. A further proved table-sharing wrapper
reduces the exact probe to 0.17 seconds in isolated compiled tests; production
imports are prepared and require the next complete build.

The newly integrated rule-source proofs compile, but native validation exposes
memory failures: rule queries pass 6 of 14 cases and rule publication 35 of 37 cases under a 3 GiB
address limit. These are resource failures, not semantic answers. Diagnostics
locate eager enumeration of all types and all alive records; exact pruned/lazy
replacements are under construction. The full earlier snapshot, including all
failures, is retained in `results/goal-audit/array-runtime-integration/`.

Engine version `2eea8915` checks every complete current source-session result against the
original request bytes before full results, deltas and cached reads. Canonical
producer names retain exact original-source checking. Failed final checks clear
saved answers and the delta base. All 22 incremental publication, 31 ordinary and
60 route/output controls pass, with normal-mode reuse preserved. This optional
mode adds independent checking cost; it is not a Rust refinement proof or a new
incremental benchmark. See `results/goal-audit/incremental-publication/`.

The automatic strongly regular role compiler, exact single-query and ordered
batch-query publication proofs are additional frozen modules. They still need
full integration and native checks. Broader role, datatype and output coverage,
all exact-final-source release gates and two completed releases remain open.
