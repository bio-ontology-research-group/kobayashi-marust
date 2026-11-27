# Checking an explicit Boolean query candidate

`km check-query SOURCE.ofn QUERY.ofn --answer true|false` checks a supplied answer
against the original source and one explicit query. It prints an answer only
when the independent Lean checker accepts that exact source, query and Boolean.
It does not compute a replacement answer when the supplied candidate is wrong.

Both files are complete UTF-8 OWL Functional Syntax documents. The query document
contains one supported logical axiom (with its own prefix declarations). The
command reads each file once and passes those exact bytes to the checker; it
performs no source conversion, prefix rewriting, query-name insertion or rule
grounding. Unresolved imports are refused. The Rust API is:

```rust
orchestrate::query_check::verify(source: &str, query: &str, answer: bool)
    -> Result<CheckedQuery, OrchestrateError>
```

The `CheckedQuery` fields are private; accessors expose the checked source, query
and answer. Serializing it produces this exact success schema:

```json
{"format":"owl-typed-query-publication-v1","accepted":true,"source":"exact source document","query":"exact query document","answer":false}
```

The endpoint always checks, including when `KM_CLASSIFICATION_CHECK` is absent
or zero. Set `KM_QUERY_CHECKER` to select `km-owl-general-query-publication`, or
place that binary in `KM_LEAN_CHECKERS`. `KM_QUERY_CHECK_BUDGET_S` is the wall
budget (default 300 seconds). A wrong answer, unsupported query/source, missing
checker or malformed response produces no stdout answer. Timeout exits 124;
semantic refusal exits 3; usage/read failures exit 2. The caller must treat every
nonzero exit as no certified result, never as `false`. There is no unchecked
fallback.

## Six supported families

The checker reuses the proved original-source query reduction and admitted
ordinary, nominal, Self and ranked-role routes. It supports:

* `SubClassOf(A B)` for the currently admitted ordinary named operands;
* `ClassAssertion(C a)`, including admitted compound class expressions;
* pair `SameIndividual(a b)` and `DifferentIndividuals(a b)`;
* `ObjectPropertyAssertion(r a b)` and `NegativeObjectPropertyAssertion(r a b)`.

Not all arbitrary OWL queries are admitted. In particular, the current named
subclass route declines builtin or compound operands, and data-key reasoning
remains unsupported. A declined source/query is not a negative entailment.
Typed anonymous individuals remain distinct from named IRIs with similar text.
Literal `<owl:Nothing>` remains an ordinary IRI, distinct from the builtin
`owl:Nothing`. Source rules are grounded over their original named domain before
fresh query individuals are introduced.

## Producer and Java integration

A producer can compute a candidate however it chooses, then call the API with
the original committed source revision and original query. Java must use the
original serialized revision, not a rolled-up TBox, pregrounded source or query
extension. It must require success and exact response bindings before returning
any Boolean, including cached answers or local shortcuts.

This endpoint certifies explicit requested Booleans. It does not certify a
complete implicit universe of realization/property rows, direct-type
minimality, explanations, data values, or model exports. Existing strict
classification refusals for those families remain in force. The native Lean
compiler/runtime, parser-to-syntax boundary, datatype-map interpretation and
configured checker executable remain part of the trust boundary; this change
is not a claim of full OWL completeness.
