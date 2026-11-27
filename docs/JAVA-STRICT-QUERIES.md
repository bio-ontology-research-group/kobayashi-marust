# Java original-source checking: bounded integration surface

With `KM_CLASSIFICATION_CHECK=1`, Java classification now sends the exact serialized committed ontology revision to the native source-bound classification path. Supported Boolean entailment requests then pass the typed original-source checker before Java returns either `true` or `false`. This is a partial Java certification surface; named class hierarchies are covered by checked top bits, while other OWLReasoner collections remain unfinished.

## Original revision and ordinary classification

`Classifier.Session` captures the policy at construction. Strict session commands use non-lenient input and strict datatype handling, including initialization, replacements and full-answer fallback. Compatibility `Classifier.classify` and ordinary one-shot classification use the same settings. Inherited lenient/free-datatype environment settings are removed from these child processes. Mode-off invocations retain the preceding compatibility flags.

`KMReasoner` disables forest ABox rollup and rule pregrounding for its strict classification source. It records the exact successful `RetainedFunctionalSyntax.Prepared.source` bytes when the native transaction commits. Pending buffered changes do not change those bytes; a refused native replacement retains the previous source and answer. The snapshot is the original serialized, resolved OWLAPI imports closure, not an assertion of byte identity with an ontology file originally loaded by the application.

The native classified signature checks consistency, named-class satisfiability and all ordinary named-class inclusion bits. Java therefore continues to offer `isConsistent`, named-class `isSatisfiable`, `getBottomClassNode` and `getUnsatisfiableClasses` from this checked result. Named classes outside the signature remain unconstrained classes, subject to the existing consistent-ontology precondition. Anonymous class satisfiability refuses in strict mode.

## Final Boolean entailment boundary

The supported `isEntailed` query shapes match the existing typed checker:

* `SubClassOf` with two ordinary named classes, excluding actual `owl:Thing`, `owl:Nothing` and compound operands.
* `ClassAssertion`, including compound expressions and actual class builtins, subject to native source/query admission.
* `SameIndividual` and `DifferentIndividuals` with exactly two individuals in the OWLAPI axiom.
* Positive and negative object-property assertion.

Every request is rendered as a complete one-axiom Functional Syntax document using full IRIs. Annotations on the queried axiom are removed, as they do not change entailment. Literal builtin-looking IRIs remain distinct from builtin constructors. The checker is still responsible for supported object-property and expression restrictions; an advertised axiom family does not promise acceptance of every member.

Strict entailment has a separate path before all asserted-axiom, taxonomy, realization and reduction-cache shortcuts. A private consistency reduction proposes the answer. Only that private child process clears the strict classification flag; its result cannot leave `Classifier.checkedReduction` until `CheckedQuery.verify` accepts the exact original source, exact query and Boolean. Query-induced changes to rule grounding are not trusted: a wrong candidate causes refusal, not an unchecked result. This design can refuse a valid query if candidate production cannot supply an acceptable answer; it is not a completeness claim.

The native response must contain exactly the five expected fields, bind both input strings exactly, and affirm the exact requested Boolean. A malformed response, refusal, crash or timeout throws. A false answer is never inferred from checker failure. The set-of-axioms overload validates every shape before checking its conjunction, so an early false answer cannot conceal an unsupported request. An empty set retains the ordinary empty-conjunction semantics.

The final checker participates in the reasoner's native-process cancellation hook. Its process and children are stopped on cancellation, and a stopped task cannot return a Boolean even if the child had produced an acceptance. Both the private candidate producer and final checker terminate and reap their child before releasing the cancellation handle, including a throwing start callback or direct Java-thread interruption. Interrupted waits restore the thread interruption status so the reasoner treats the event as cancellation and permits retry. The helper accepts finite positive fractional seconds; `km.query.timeout.seconds` overrides `KM_QUERY_CHECK_BUDGET_S`. Zero, negative, NaN and infinite budgets are rejected before starting a child.

## Checked named class hierarchies

The native classified signature excludes actual builtin classes. The [fresh-individual proof](FRESH-INDIVIDUAL-TOP.md) supplies the missing exact original-model boundary: `ClassAssertion(C, fresh)` is entailed exactly when `Thing` is included in `C`. This includes DL-safe source rules with their original named domain. Both Boolean directions are proved, and the complete top-bit theorem uses the classified source class signature.

Before committing a consistent Java revision, a private `--top` producer proposes top classes on the unchanged original source. Java then checks an assertion for **every ordinary source class**, including each absent candidate. The probe is fresh for the flattened imports signature and absent from the exact source bytes; no probe declaration or query axiom is added to the source. Only accepted true bits merge their classes with `owl:Thing`. The old syntactic top reconstruction runs only when strict mode is off. Literal builtin-looking IRIs remain ordinary classes.

Any refused top bit aborts the Java revision and closes the advanced native session. The prior hierarchy and serialized snapshot remain available for the prior buffered revision. Every successful strict revision rebuilds the hierarchy, even when the ordinary named rows stay unchanged. The check participates in cancellation, and a stopped check cannot commit the hierarchy. Inconsistent sources need no top completion: consistency is returned, while hierarchy APIs raise the usual inconsistent-ontology exception.

Strict mode now supports `getTopClassNode`, named `getEquivalentClasses`, `getSuperClasses` and `getSubClasses`, including direct results and actual builtin classes. The top-check universe is `Prepared.classes`, supplied by the OWLAPI retained serializer. Its correspondence to the source AST class signature is a trusted Java serializer/signature boundary: the native response does not expose an independently compared full class-name list, and Lean does not refine that Java computation. The existing Java equivalence-group and direct-edge algorithms consume the checked named matrix and checked top bits under that boundary. Those Java algorithms are integration-tested, not separately kernel-verified. Class-hierarchy precomputation is advertised; other inference families remain refused. Anonymous class hierarchy requests remain refused before fallback reductions.

## Explicitly unfinished surfaces

`KM_FINITE_COVER_CHECK=1` is explicitly unsupported by Java, including when both checking flags are set. Reasoner factories, direct classifier/session entry points and explanation construction refuse before native work or cached/asserted-answer shortcuts. This guard is a limitation, not finite-cover API certification. The standalone `CheckedQuery` primitive still checks exact source/query/answer triples and does not publish a finite-cover classification.

Strict mode also refuses individual type/instance/same/different collections, object/data property hierarchies and values, domain/range/disjointness collections, explanation generation and inference precomputation other than class hierarchy. The explanation generator's own construction is guarded, including direct factory use. The public `Classifier` extended row families refuse rather than exposing a private candidate. Metadata reports only class hierarchy as precomputable. Mode-off behavior retains these APIs.

These guards protect unfinished APIs; they do not satisfy the original full certification/completeness objective. Complete collection answers still need checked absent bits and their full requested universes. Private candidate failures may also prevent a supported query from being answered; successful certification does not imply practical decision completeness.

## Validation scope

The new adversarial adapter tests verify both answer polarities across all six families, asserted-query checking, refusal and forged-acceptance rejection, original ABox/rule preservation, buffered revisions, failed replacement and recovery, explicit unsupported surfaces, and interruption/timeout during the final checker. Scripted responses in those tests are protocol controls, not semantic proofs.

The separate native suite exercises the real Rust classifier and real Lean-backed typed checker with class inclusion, buffered changes, assertions with compound and builtin classes, same/different individuals, positive/negative roles, and full-IRI builtin lookalikes. The existing primitive checker controls are rerun alongside it. Mode-off renderer, lenient input and hierarchy regression suites are recorded separately, including any unresolved failures.

The first Boolean-only checkpoint used `javac --release 11` with cached jars and a separate data2 output directory. The hierarchy checkpoint adds Maven verification on both supported profiles; its exact status is retained in the separate receipt. Neither checkpoint replaces the final exact-source production gates. Native test children use one CPU and a 3 GiB address-space limit.

The original Boolean-only frozen results were 11 strict boundary/helper tests, six native test groups covering 32 query controls, and 48 mode-off regression tests. Two mode-off controls initially failed before exercising code because their expected relative `target` fixture directory was absent outside Maven; both passed when rerun in the prepared test directory. Their initial failure log is retained. Main sources also compile against both cached OWLAPI 4/Protégé 5 and OWLAPI 5/Protégé 6 profiles; runtime checks used the former.

The [receipt and verifier](../results/goal-audit/java-strict-queries/README.md) bind source files, logs, cached Java dependencies and binary evidence. The final native rerun used private copies of all three native binaries, with matching hashes captured before and after the run.

The hierarchy follow-up adds native controls for top equivalence, direct/transitive edges, bottom and equivalent nodes, imported axioms, buffered addition/removal, and a rule-only class with an empty named domain. Adversarial controls exercise unchanged named rows with changed top bits, refused replacement recovery, and interruption during top preflight. Native suites require `-Dkm.checked.query.native=true`; protocol boundary tests require `-Dkm.strict.boundary=true`, each with `KM_CLASSIFICATION_CHECK=1`. Ordinary Maven discovery skips these opt-in suites without changing the global binary property. See [the hierarchy receipt](../results/goal-audit/java-strict-hierarchy/README.md) for the final source, binary and test binding.

The final hierarchy checkpoint runs targeted Maven `verify` on both Protégé profiles: 26 strict tests plus three finite-cover-only and three both-flags refusal tests per profile, including package checks. The unfiltered mode-off run is a separate incomplete/failing check; its [exact rule/property refusal](../results/goal-audit/java-mode-off-refusal/README.md) also reproduces on a preexisting optimized baseline. No broader Maven or release-gate success is inferred from the targeted suites.
