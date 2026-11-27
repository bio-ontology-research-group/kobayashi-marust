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

## Java / OWLAPI integration and remaining boundary

The original audit found lenient source flags, rollup and pregrounded-source
substitution, asserted-axiom shortcuts, and locally reconstructed collections
that bypassed a final original-source check. Those findings motivated the
subsequent Java integration; they are not a description of the current strict
path.

The strict path now retains the original serialized source for each committed
revision and checks supported Boolean queries against that source. It checks
all named-class top bits, including false bits, before committing a hierarchy;
failed preflight closes the advanced native session and retains the previously
committed source and hierarchy. Candidate-process interruption and callback
failure terminate and reap the owned process. Both finite-cover-only and
combined classification flags are refused before unsupported Java shortcuts.

The checked named class matrix and top bits support named class hierarchy
requests. Positive/negative data assertions and arbitrary subclass expressions
use proved class-assertion reductions; their native response binds the canonical
query, with a semantic theorem connecting it to the original axiom. The Java
serializer, class-signature enumeration and direct/equivalent hierarchy
extraction remain trusted code, not a Lean executable-refinement theorem.
Anonymous hierarchies, other semantic collections and explanations still refuse
strict mode. Supported candidate production can also decline; refusal supplies
no Boolean answer.

Both supported Maven profiles pass the targeted hierarchy, Boolean-query and
process-ownership checks. The unfiltered Java suite still has an independently
reproduced property-query admission failure, so these receipts are not a full
suite pass. Exact committed sources and observations are retained in
[the hierarchy receipt](../results/goal-audit/java-strict-hierarchy/README.md) and
[the Boolean reduction receipt](../results/goal-audit/java-query-reductions/README.md).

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
