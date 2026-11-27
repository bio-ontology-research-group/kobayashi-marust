# Java original-source checking: bounded integration surface

With `KM_CLASSIFICATION_CHECK=1`, Java classification now sends the exact serialized committed ontology revision to the native source-bound classification path. Supported Boolean entailment requests then pass the typed original-source checker before Java returns either `true` or `false`. This is a partial Java certification surface; full OWLReasoner hierarchy and collection support remains unfinished.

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

The final checker participates in the reasoner's native-process cancellation hook. Its process and children are stopped on cancellation, and a stopped task cannot return a Boolean even if the child had produced an acceptance. The helper accepts finite positive fractional seconds; `km.query.timeout.seconds` overrides `KM_QUERY_CHECK_BUDGET_S`. Zero, negative, NaN and infinite budgets are rejected before starting a child.

## Explicitly unfinished surfaces

The current native class classification omits builtin classes from its checked signature. Java formerly reconstructed classes equivalent to `owl:Thing` using syntactic deductions and an auxiliary top-class probe. Those steps do not yet have a source-level Lean extraction theorem. Strict mode skips that reconstruction and refuses `getTopClassNode`, equivalent/super/subclass collections, including direct hierarchy queries. It does not silently publish a hierarchy with top equivalences missing.

Strict mode also refuses individual type/instance/same/different collections, object/data property hierarchies and values, domain/range/disjointness collections, explanation generation and inference precomputation. The explanation generator's own construction is guarded, including direct factory use. The public `Classifier` extended row families refuse rather than exposing a private candidate. Metadata reports no precomputable inference families in this narrow surface. Mode-off behavior retains these APIs.

These guards protect unfinished APIs; they do not satisfy the original full certification/completeness objective. In particular, supporting class hierarchy again needs a proved original-model link for top-equivalence extraction, while complete collection answers need checked absent bits and their full requested universes.

## Validation scope

The new adversarial adapter tests verify both answer polarities across all six families, asserted-query checking, refusal and forged-acceptance rejection, original ABox/rule preservation, buffered revisions, failed replacement and recovery, explicit unsupported surfaces, and interruption/timeout during the final checker. Scripted responses in those tests are protocol controls, not semantic proofs.

The separate native suite exercises the real Rust classifier and real Lean-backed typed checker with class inclusion, buffered changes, assertions with compound and builtin classes, same/different individuals, positive/negative roles, and full-IRI builtin lookalikes. The existing primitive checker controls are rerun alongside it. Mode-off renderer, lenient input and hierarchy regression suites are recorded separately, including any unresolved failures.

Builds use `javac --release 11` with cached jars and a separate data2 output directory. This is not a Maven release build or a substitute for the final exact-source production gates. Native test children use one CPU and a 3 GiB address-space limit.

The frozen results are 11 strict boundary/helper tests, six native test groups covering 32 query controls, and 48 mode-off regression tests. Two mode-off controls initially failed before exercising code because their expected relative `target` fixture directory was absent outside Maven; both passed when rerun in the prepared test directory. Their initial failure log is retained. Main sources also compile against both cached OWLAPI 4/Protégé 5 and OWLAPI 5/Protégé 6 profiles; runtime checks used the former.

The [receipt and verifier](../results/goal-audit/java-strict-queries/README.md) bind source files, logs, cached Java dependencies and binary evidence. The final native rerun used private copies of all three native binaries, with matching hashes captured before and after the run.
