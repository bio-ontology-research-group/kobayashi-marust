# Proved extraction of top-class bits from fresh-individual queries

The new proof establishes the missing original-source link for Java's strict top-class reconstruction. Asking whether a class holds of a fresh, unconstrained named individual is equivalent to asking whether every domain element belongs to that class. The result includes OWL keys and DL-safe rules, and covers accepted `true` and `false` answers. These new modules do not themselves change Java or native publication behavior.

## Exact statement

For every datatype map `DM`, every interpretation `bi` of rule builtins, original ontology-with-rules `R`, class expression `CE` and named individual IRI `a`, the assumptions are:

```lean
a ∉ R.named
a ∉ CE.namedIndividuals
```

Under these assumptions, `FreshIndividualTop.entails_type_iff_top` proves:

```lean
EntailsAtR DM bi R (.classAssertion CE (.named a)) ↔
  EntailsAtR DM bi R (.subClassOf .thing CE)
```

This quantifies over arbitrary nonempty object domains and all original models, without a finite-model or solver-admission assumption. For ordinary named classes, including literal builtin-looking IRIs, expression freshness is automatic. Actual builtin class constructors are handled by the general expression theorem. An additional theorem identifies `Thing ⊑ CE` with `EquivalentClasses(Thing CE)`.

The named-domain condition includes declarations, ABox names, names in nominals, rule constants and names nested inside rule class expressions. Changing the denotation of `a` leaves all these other denotations fixed, even when named individuals share their interpretation. No unique-name assumption is used. Anonymous individuals remain unchanged, including an anonymous identifier with the same string spelling as `a`.

## Why keys and rules keep their meaning

[OWL/FreshIndividual.lean](../lean/ContextCalculus/OWL/FreshIndividual.lean) proves denotation reassignment preserves the extensions of all class expressions that do not mention `a`, and satisfaction of every OWL axiom without that occurrence. The proof includes cardinality restrictions, data restrictions, nominals, positive/negative assertions and keys. The `IsNamed` predicate is unchanged because `a` is absent from the original named domain.

The same module proves preservation of every rule atom and DL-safe rule, with the same individual-variable assignments, data-variable assignments, datatype map and builtin interpretation. Explicit coverage lemmas link axiom, rule and atom occurrences to `R.named`. The final `modelR_reassign` equivalence covers the full original source. The proof changes only the interpretation of the unused name; it adds no source declaration or axiom.

The forward direction of the top theorem reassigns the fresh name to any chosen domain element, applies the assumed type entailment in that still-valid original model, and transfers the class extension back. The reverse direction instantiates the universal inclusion at the individual's denotation.

## Connection to actual checked answers

[OWLFrontend/FreshIndividualTop.lean](../lean/ContextCalculus/OWLFrontend/FreshIndividualTop.lean) composes the semantic equivalence with the existing typed-query solver and exact-text publication checker:

* `typedQuery_top_sound` and `typedQuery_top_false_iff` transport both Boolean polarities. A refusal is not a false answer.
* `complete_top_bits` requires checks for every class in the exact source signature, including false bits and rule-only class names.
* `checked_classification_top_bits` obtains that signature from an actually accepted whole-classification candidate.
* `checked_top_claim` binds the original source text, query text, their actual parsed source/type request and the claimed Boolean to the top inclusion. Freshness refers to those parsed meanings.

The native query machinery grounds rules on the original source before adding the query individual. This ordering is essential: declaring the probe in the source first can enlarge the DL-safe variable domain and change the result.

## Focused kernel controls

[FreshIndividualTopTests.lean](../lean/ContextCalculus/OWLFrontend/FreshIndividualTopTests.lean) proves four concrete facts: dropping source freshness is invalid in general; dropping expression freshness is invalid in general; a rule over an empty named domain does not force the top class; and introducing the probe declaration before reading that rule can force its class assertion. Eight evaluated guards check the named-domain/signature calculations, nested rule constants, nominal keys and named-versus-anonymous identifiers.

All three modules compile privately with 17 printed capstone axiom audits using only the standard three permitted axioms. The semantic reassignment and equivalence proofs need only `propext` and `Quot.sound`; solver/publication composition inherits `Classical.choice`. The [receipt](../results/goal-audit/fresh-individual-top/receipt.json) binds the three new sources and logs, compiled outputs, and imported project sources to the previously built `fd676bb5` dependency snapshot. These direct compiles are not a new whole-project or release-gate run.

## Remaining Java work

Restoring Java hierarchy publication requires checking every source class's top bit against the exact original committed source using a source-fresh probe, applying top unions only after all checks pass, and never falling back to syntactic guesses after a checker refusal. A top-check failure must not publish a partially reconstructed hierarchy. Complete and direct hierarchy extraction, buffered updates, cached revisions and cancellation then need focused native regression controls. Other individual/property collections, explanations and full release certification remain separate obligations.
