# Three-release completion audit

Audit date: 2026-11-27. Source baseline: published `v1.7.0`, commit
`b576a3a8bebe5413dd202f4e6e9d99a9d6e6c769`, inspected in
`goal/lean-completeness`. The subsequent additions have a successful targeted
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
| Publication certification | Strict finite-cover mode | Partial | Cover other publications |
| OWL semantic connection | Proved fragment translators | Partial | Audit whole input surface |
| Full nominal completeness | General normalized proof | Partial | Search, OWL and Self transport |
| Regular role completeness | Total ranked construction; nonregular counterexample | Partial | Resolve admitted role scope |
| Full datatype completeness | Supported-range predicate | Incomplete | Extend cell semantics |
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

The existing fast procedure and source routes below remain unchanged while
the general executable search and source transport are connected:

`lean/ContextCalculus/SRIQN/NormalForm.lean:204`, `IsC2a`, excludes an existential
or at-least clause on an anonymous subject when its role is below the inverse
of an at-most role. `SRIQN/C2a.lean:492`, `c2a_complete`, requires that predicate.
`SRIQN/Procedure.lean:628`, `consistentN_iff`, also requires `IsC2a`.

The OWL theorem `OWLFrontend/SROIQDC2aReference.lean:191`,
`owlSROIQDC2aConsistent_isSome_iff`, states publication exactly when
`isSROIQDKB` and `SROIQDC2aChecks` hold. It does not remove the checks.
The query-row completeness theorems, e.g. `owlSROIQDSubRow_complete` at line
444, require the checks again on the ontology augmented for that query.

Required work: connect the general finite-core bound to executable search,
then lift it to OWL consistency and all query reductions. The existing Self
encoding has a separate C2a-dependent nominal-loop premise; a general solver
does not remove that premise. The full role and datatype conditions also
remain. Simply deleting every C2a guard is not justified.

`OWLFrontend/HintRoute.lean:426`, `owlHintConsistent_sound`, certifies accepted
models without C2a. Its header explicitly makes no completeness claim. Better
Rust hints improve coverage but do not discharge existence or total search.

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
  numeric, floating-point, and date/time kinds. String length/pattern and other
  nonnumeric/nonfloat/nontime facets remain outside this supported predicate.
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

These milestones do not finish the two requested Lean releases. General
nominal completeness, full admitted-role reasoning, remaining datatype
semantics, and executable publication bindings still require work. The five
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
This bounds the number of immediate nominal-introduction promotions, not
their recursive depth. A full general nominal model-to-certificate
construction remains necessary.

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
domain. The actual forest's reachable quiescent state and extraction remain
separate obligations; bounded fanout or a finite state space alone does not
prove them. See `GENERAL-NOMINAL-PROMOTION-PROOF.md` and
`results/goal-audit/nominal-promotion/`.

The broader axiom audit checks all 67,950 declarations owned by the loaded
project modules at commit `4b8fc17c`, including private declarations, and
finds only the three permitted foundational axioms. The retained report is
`results/goal-audit/project-axioms/`. Later source changes need a fresh audit;
this count does not cover them or replace the production gates.
