# Strict publication boundaries and remaining work

This audit concerns `KM_CLASSIFICATION_CHECK=1`, independently of the larger
logical completeness objective. A successful class classification is checked
against the original plain Functional Syntax source. A refusal is not a proof
that the input has no answer, and this mode does not certify every KM API.

## Native classification and raw workers

The outer classification captures the original source before producer rewrites,
and checks the complete class signature, consistency, satisfiability and every
present and absent inclusion before returning. Retained source sessions check
full, delta and cached publications; a failed check invalidates their answer.
Direct normalized engine, EL and tableau workers cannot retain that source
binding. They refuse the strict mode, including the standalone shims. Only the
private configuration of an outer source-checking classification lifts that
refusal for internal candidate workers. It survives route refreshes and thread
clones and cannot be enabled through an environment token. The public raw
worker runner does not remove the strict flag.

The CLI currently refuses realization, object/data property hierarchies, top
classes, values, different-individual rows and model export under this mode.
The public Rust `realize`, `realize::classify_extended` and `explain` APIs also
refuse either strict classification mode before reading input or producing a
candidate. These APIs still need result-specific final contracts before they can
be enabled. Checking a classification of an extended ontology or each explanation
subset does not by itself prove the final query extraction or explanation
minimality. Mode-off behavior remains available and is not advertised as covered
by these strict original-source checks.

## Java / OWLAPI findings (not fixed by worker refusal)

`Classifier.Session`, its one-shot fallback and compatibility classification
currently pass `--lenient --unknown-datatypes=free`. The original-source strict
checker refuses lenient input. This is a safe failure, not a working certified
Java path. Removing these flags alone does not fix the semantic boundary:

* `KMReasoner` can substitute `ForestABoxRollup.rolledSource` or pregrounded rule
  source for the serialized original revision before launching KM.
* `activeRollup.buildRealization(committedRows)` reconstructs answers in Java.
* `extendedRun` selects reduced TBox/raw query sources and adds query axioms.
* `isEntailed` has early asserted-axiom returns, held-taxonomy lookups, compound
  axiom decompositions and reduction results. Several bypass a final checker.
* Types, instances, same/different individuals and property values may return
  cached or locally rebuilt rows. Caches must bind the committed source revision
  and exact request, including false answers and complete requested universes.

The smallest safe Java integration needs an original serialized source per
committed revision, final typed Boolean checks for supported requests, explicit
refusal for other semantic families, and verification after transformations or
fallbacks. Merely disabling rollup leaves the other query reductions unchecked.
No Java source was changed by this audit.

## Existing typed checker and exact publication mapping

The standalone single-query and batch checkers bind exact original source
bytes, exact query-document bytes, requested order and each Boolean answer.
They support ordinary named-class inclusion, arbitrary class assertion, pair
identity, pair difference, positive object property assertion and negative
object property assertion. They retain the original DL-safe named domain:
query names are introduced only after source-rule grounding. Builtin and compound
subclass operands have narrower admission than class assertions.

The Rust mappings are: classification inclusions to `SubClassOf`; realization
`[individual,class]` to `ClassAssertion`; `same` pairs to `SameIndividual`;
`different` pairs to `DifferentIndividuals`; object values `[role,subject,object]`
to `ObjectPropertyAssertion`. There is no current negative-object-value row
family; it needs an explicit Boolean request endpoint. Arbitrary class assertion
also needs such an endpoint rather than named-only realization rows.

A batch checks an explicit requested list, not the completeness of an implicit
row universe. Full-row publication therefore must enumerate every source class
and individual pair (and role triple), checking absent bits as well as present
bits. Direct types additionally need minimality/equivalence-class extraction;
property hierarchies, data values and explanations need other contracts. The
existing classified signature checker remains the stronger appropriate boundary
for whole class taxonomies. All query checks must use full typed IRIs without
reinterpreting a literal IRI such as `<owl:Nothing>` as the builtin constructor.

## Release obligations

Wire a final original-source boundary to every advertised semantic publication
family, or explicitly refuse that family in the certified surface. Retain exact
source and binary evidence, run the complete required release gates and axiom
audit on the final tag, and state the parser/native compiler/datatype-map trust
boundary. This boundary work does not establish full logical completeness for
all currently accepted OWL patterns or remove the separate role-language issue.
