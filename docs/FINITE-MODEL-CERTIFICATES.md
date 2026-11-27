# Finite object-model certificates

The finite-model checker evaluates a supplied interpretation against the original
parsed OWL ontology. An accepted model proves consistency; an accepted
`nonsub` or `nontype` witness proves that the corresponding inclusion or class
assertion is not entailed. The search that produced the model is untrusted.

This certificate path does not certify an UNSAT result, a positive entailment,
or a complete classification. The finite-cover SAT route still needs further
proofs or certificates for those conclusions.

## Executable interface

The producer and checker use the same optional query:

```sh
km finite-cover-model source.ofn > model.json
km-owl-finite-model-check source.ofn model.json

km finite-cover-model source.ofn nonsub 'http://example/A' 'http://example/B' > model.json
km-owl-finite-model-check source.ofn model.json nonsub 'http://example/A' 'http://example/B'

km finite-cover-model source.ofn nontype 'http://example/C' 'http://example/a' > model.json
km-owl-finite-model-check source.ofn model.json nontype 'http://example/C' 'http://example/a'
```

The JSON format is `km-finite-model-v1`:

```json
{
  "format": "km-finite-model-v1",
  "domain_size": 2,
  "classes": [{"iri": "http://example/A", "elements": [0]}],
  "roles": [{"iri": "http://example/r", "edges": [[0, 1]]}],
  "individuals": [
    {"iri": "http://example/a", "element": 0},
    {"iri": "http://example/b", "element": 1}
  ]
}
```

Indices refer to domain objects. Different individual names may denote the
same object; cardinalities count objects, not names. Missing class and role
entries mean false. A missing individual denotes object 0. These defaults are
part of the supplied interpretation, and every source axiom is still checked.
An omitted entry is accepted only if the resulting interpretation satisfies
the source and any requested witness.

The wire reader requires a nonempty domain, validates every index and edge,
and rejects repeated class, role or individual tables. Its current resource
limit is 64 domain objects; the Rust finite-cover producer uses at most four.
The underlying Lean theorems apply to any finite domain size. The producer
can decline, exhaust its resource budget, or fail to find a model; none of
those outcomes is a certificate of inconsistency.

CLI class names are full IRIs, optionally enclosed in angle brackets.
`owl:Thing`, `owl:Nothing`, and their full standard IRIs receive their OWL
meanings in queries, rather than being treated as ordinary class names.
Explicit full IRIs `<owl:Thing>` and `<owl:Nothing>` remain ordinary class
names: their IRI strings are not in the standard OWL namespace.

## Supported source semantics

The evaluator supports all object-only constructs accepted by the Rust
finite-cover route:

- named classes, top, bottom, intersection, union and complement;
- existential and universal restrictions, nominals, has-value and Self;
- qualified minimum, maximum and exact cardinalities;
- ordinary, inverse, top and bottom object properties;
- class inclusion, equivalence, disjointness, disjoint union, domain and range;
- arbitrary finite role chains, equivalence, inverse, transitivity, symmetry,
  asymmetry, reflexivity, irreflexivity, functionality, inverse functionality
  and disjoint properties;
- positive and negative object assertions, class assertions, same and
  different individuals, and declarations.

Pairwise axioms retain their list positions. Repeating an individual in
`DifferentIndividuals`, for example, is not silently deduplicated. The Lean
checker also handles top/bottom object properties and anonymous individuals
when parsed into the supported syntax, although the Rust producer may decline
those inputs; the current JSON reader assigns anonymous individuals to object 0.

Data restrictions, data-property semantic axioms, datatype definitions, keys
and rules are not checked by this path. Unsupported semantic constructs cause
rejection rather than being skipped. Declarations remain accepted because
they impose no semantic constraint.

## Lean guarantees

`ContextCalculus/OWLFrontend/FiniteInterpretation.lean` defines Boolean class
and role tables over `Fin n` and an individual-to-object map. Its
`evalClass_exact` theorem proves class evaluation exact, including the
finite-domain counting implementation for cardinalities.

`ContextCalculus/OWLFrontend/FiniteModelCheck.lean` proves:

- `evalAxiom_exact`: every supported axiom evaluates to true exactly when it
  holds in the interpretation;
- `checkModel_exact`: acceptance is equivalent to all axioms being supported
  and the interpretation being a model of the entire source;
- `checkNonSub_sound`: acceptance supplies a model and an object in the
  first query class but outside the second;
- `checkNonType_sound`: acceptance supplies a model in which the specified
  individual is outside the query class.

The model and witness theorems hold at **any fixed datatype map** `DM`.
Their interpretations have empty data-property extensions, and no accepted
semantic axiom constrains data. This is not a claim that arbitrary OWL
datatype reasoning is reduced to a finite data domain.

`ContextCalculus/OWLFrontend/FiniteModelCompleteness.lean` connects the checker
to the nominal-cover model reduction. Every finite semantic object model has
equivalent Boolean tables; for a supported ontology containing
`Thing ⊑ OneOf(cover)`, consistency is equivalent to an accepted Boolean
interpretation with `0 < n ≤ cover.length`. A negative named-class inclusion
likewise has such a bounded accepted witness. These theorems range over all
Boolean interpretations; they do not yet prove that a particular table
enumerator or the Rust solver finds one.

## Trust boundary and remaining work

The semantic theorems start with the parsed `OWL.Ontology` syntax. The native
checker independently parses the original source using the Lean parser; it
does not reuse the Rust clausification, asserted solver verdict, or temporary
probe axioms. The correspondence between source bytes and the W3C syntax,
including prefix expansion and parser acceptance, remains an executable
parsing boundary rather than a kernel theorem about arbitrary input text.
The JSON reader supplies the checked interpretation; the Lean evaluator
checks its semantic content against every parsed source axiom.

Remaining obligations for complete finite-cover classification include
certifying finite table/partition enumeration or refutation certificates,
connecting any SAT encoding to source semantics, and certifying positive
answers and their publication. No claim of full SROIQ decision completeness
follows from these model certificates.
