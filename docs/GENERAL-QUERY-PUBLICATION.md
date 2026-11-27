# Exact original-source typed query publication

The independent checker accepts a claimed Boolean only after binding it to the complete original source document and complete query document, parsing both, and recomputing the admitted typed query decision. It covers plain OWL sources and admitted DL-safe rule/object-key sources. It does not alter the production reasoner or its classification publication protocol.

## Invocation and protocol

```text
km-owl-general-query-publication SOURCE.ofn QUERY.ofn CANDIDATE.json
```

The candidate is a flat JSON object with exactly four fields:

```json
{"format":"km-typed-query-answer-v1","source":"Ontology()","query":"Ontology(ClassAssertion(owl:Thing <urn:a>))","answer":true}
```

`source` and `query` contain the complete respective input texts, not file paths or normalized labels. Each input file must be valid UTF-8. The checker compares the decoded candidate strings with the file texts exactly, including whitespace; no hash injectivity assumption is needed. Duplicate keys, including equivalent escaped spellings, unknown keys, missing keys and wrong field types are refused. JSON string escapes may differ while denoting the same bound string.

Acceptance emits one JSON object with format `owl-typed-query-publication-v1`, `accepted:true`, the exact bound `source` and `query` strings, and the checked Boolean `answer`. Exit status is zero. A wrong binding or Boolean exits 1; usage/read/UTF-8 failures exit 2; parsing, malformed candidate and unsupported source/query admission exit 3. Every failure emits diagnostics only to stderr, with no published answer on stdout. A supervisor must also refuse killed, timed-out or otherwise incomplete checker executions.

## Query and source scope

The query parser must yield exactly one represented axiom in one of six families: subclass inclusion between ordinary named classes, class assertion, equality of two individuals, inequality of two individuals, object property assertion, or negative object property assertion. Class assertions may use admitted compound expressions. Inverse properties and typed anonymous individuals retain their AST meaning. Built-in and compound operands of subclass queries currently decline, because the existing general subclass API takes ordinary named class IRIs. A literal bracketed `<owl:Nothing>` remains an ordinary IRI; the built-in `owl:Nothing` is never coerced into an unconstrained named class.

Sources use the original `parseR` result. Reserved query-role declarations are added before rule grounding to avoid collision with generated rule roles; query individuals are not added to the original DL-safe named domain. The proved transport retains equality, object-key and rule meaning on that original domain. Data keys remain unsupported. Existing rule syntax/grounding limits and ordinary/ranked role, datatype and simple-role admission remain explicit conditions. Failed admission is not a false answer.

## Theorems

`GeneralQueryPublication.checkPublication_parsed_sound` establishes that acceptance implies exact source/query bindings, successful parsing of the original source and query, a singleton parsed query axiom, and equivalence of the claimed Boolean with entailment of that axiom in the original source semantics. In particular, an accepted false claim proves non-entailment, not just absence of a derivation.

`checkPublication_complete` establishes acceptance for a correctly bound claim whose parsed source/query pass the actual executable admission guard and whose Boolean has that semantic meaning. It assumes neither an arbitrary solver contract nor a search bound. The proof reuses `GeneralRules.typedQuery_result_iff` and its proved source transports. Semantics are parameterized by the existing `owl2MapP` datatype map, pattern relation and built-in interpretation conditions.

The native entry point's `publish` requires the successful checker equation. `publish_sound` exposes the source/query/Boolean semantic contract. All eight printed capstones in the proof and entry-point modules use only Lean's standard axioms.

## Limits and verification

The Lean theorem begins at the actual parser functions and their returned ASTs; it does not prove the parser implements every detail of the external OWL specification. Kernel checking, native code generation/runtime, strict file decoding, JSON I/O and the process supervisor remain trust boundaries. This is not a proof of unrestricted OWL admission or of the Rust saturation engine's transitions.

The companion tests in `lean/testdata/general-query-publication` include 33 interpreted controls and 59 bounded native controls. Native execution is a separate validation step and must use a binary built from these source files. Source changes and current native results are recorded separately in the work evidence; no prior binary result certifies a later build.
