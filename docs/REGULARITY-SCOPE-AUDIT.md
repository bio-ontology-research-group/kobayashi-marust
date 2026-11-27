# Role regularity: the current compiler does not cover the printed OWL 2 boundary

The automatic compiler and the printed OWL 2 property-hierarchy restriction are
incomparable. A hierarchy satisfying that restriction can have a regular word
language and still fail the compiler. Conversely, the compiler accepts a
semantically safe alias-normalized hierarchy whose original syntax fails the
printed restriction. Neither behavior justifies a claim of full OWL 2 DL
completeness. The earlier six-role nonregular-language obstruction remains a
separate, stronger obstacle to an automaton compiler for the entire printed
boundary.

## Primary-source comparison

The normative [OWL 2 Structural Specification, second edition, §11.2](https://www.w3.org/TR/owl2-syntax/#The_Restrictions_on_the_Axiom_Closure)
constrains chains of length at least two using a strict order, compatibility with
inverses, and exclusion of reverse unary hierarchy paths. It does not require
unary hierarchy edges to belong to that strict order. Recursive alternatives
compare role expressions for literal equality. [§11.1](https://www.w3.org/TR/owl2-syntax/#Property_Hierarchy_and_Simple_Object_Property_Expressions)
defines the unary hierarchy separately. On ordinary named/inverse roles, these
are the conditions implemented by `RegOrder` and `regularB`; this correspondence
is a source review, not a formalization of every OWL 2 conformance requirement.

In [Horrocks, Kutz and Sattler, *The Even More Irresistible SROIQ*, KR 2006,
Definition 2, PDF page 2](https://www.cs.ox.ac.uk/people/ian.horrocks/Publications/download/2006/HoKS06a.pdf),
the order restrictions apply to all role inclusions, including unary ones,
subject to the stated recursive/transitive/symmetry alternatives. PDF page 3
explicitly observes the resulting absence of unary equivalence cycles and, in
footnote 2, allows their elimination by replacing equivalent roles with a chosen
representative. Proposition 10, PDF page 5, uses this stronger hierarchy
condition for the finite-automaton argument. This paper establishes SROIQ, not a
full concrete-datatype decision theorem for SROIQ(D).

The [W3C errata page](https://www.w3.org/2001/sw/wiki/OWL_Errata), checked again for
this audit, does not list a correction closing this gap. It directs readers to
mailing-list reports; this audit does not claim an exhaustive search of those
archives or infer an authoritative erratum from the mathematical discrepancy.

## A permitted hierarchy with a regular language that the compiler misses

Take six distinct ordinary properties and the following inclusions:

```text
P ⊑ A
Q ⊑ B
B C ⊑ P
A D ⊑ Q
```

An explicit witness for the printed order consists of `B < P`, `C < P`,
`A < Q`, `D < Q`, and the four corresponding pairs with the left role inverted.
There are no outgoing strict edges from P or Q, so the relation is irreflexive
and transitive. The only nonidentity unary paths are P to A, Q to B, and their
inverses; none reverses one of those strict pairs. The two chains satisfy the
all-children-strict alternative. With six object-property declarations and no
other axioms, there are no datatype, simple-role-use, or anonymous-individual
conditions to violate. Thus this is an omitted legal example under the printed
restriction, not just a grammar that happens to have a finite recognizer.

`StrongRanking` requires the non-equivalent unary edges to be strict as well.
Its requirements therefore force

```text
P < A < Q < B < P.
```

Role-equivalence normalization cannot remove this cycle: none of the six
positive roles is unary-equivalent to another. The executable compiler rejects
it, and no `StrongRanking` witness exists.

Unlike the earlier balanced-word example, this example has a regular A-language:

```text
(A | P | (B | Q) C) (D C)*
```

The new proof supplies an exact four-state DFA. From the start state, A/P goes
to the accepting state and B/Q goes to a state expecting C. C then reaches the
accepting state; D from the accepting state returns to the state expecting C.
Every other transition, including inverse letters, goes to a rejecting sink.

The proof is exact for all words, not a sample or a regular superset. One direction
uses a finite relational model checked against all source clauses plus the
proved orientation invariant. The other uses a semantic invariant of every DFA
state: a live state represents a word already generated for A or B. The finite
relation table is kernel checked; its off-line construction is not trusted.

## A safe semantic extension that is not literal OWL 2 conformance

Now take two distinct roles:

```text
r ⊑ s
s ⊑ r
r r ⊑ s
```

The printed recursive alternatives do not apply because r and s are distinct
expressions. The all-children-strict alternative forces `r < s`, forbidden by
`s →* r`. The original syntax therefore fails the printed condition. Replacing
both equivalent roles by one representative makes the last inclusion ordinary
transitivity, which the new compiler admits. Exact normalization/language/model
transport proves this extension sound; it does not make the original syntax
conformant. This is the same distinction relevant to the recently added
recursive-alias OWL test source.

Accordingly, “overpermissive” must always name its comparison boundary:

* The existing `Regular` predicate is overpermissive for the hypotheses of the
  original SROIQ finite-automaton construction. Its acceptance of the six-role
  nonregular example is **not an identified implementation omission relative to
  the printed W3C bullets**. That discrepancy is already documented in
  [the obstruction report](REGULAR-LANGUAGE-OBSTRUCTION.md).
* The new alias-normalized compiler deliberately extends the printed syntax
  boundary on examples such as the second example. It remains sound for their
  original direct semantics. Advertising that admission guard as a complete
  literal OWL 2 DL conformance test would be a conformance bug.
* Rejecting the first example in this optional procedure is a documented coverage
  limitation. Silently presenting the smaller admitted domain as the entire
  requested language would be a completeness-reporting error.

## Checked source and precise theorem scope

[StrongRoleScope.lean](../lean/ContextCalculus/SROIQ/StrongRoleScope.lean) adds no
runtime or existing-source edits. Its checked endpoints are:

* `printed_order_witness`, `printed_order_exists`, `compiler_declines`, and
  `no_strong_ranking` for the first
  hierarchy;
* `automaton_exact`, `language_regular`, `regular_language_omitted`, with the
  exact four-state recognizer for its A-language;
* `alias_printed_order_declines`, `alias_compiler_accepts`, and
  `alias_languages_regular` for the second hierarchy;
* `boundaries_incomparable`, combining both checked admission differences.

The checked `Regular` predicate covers the ordinary-role fragment used here.
The claim that the displayed role-only OWL ontologies meet all other printed
conditions is the explicit source review above. No theorem equating arbitrary
OWL syntax to the complete normative specification is claimed. No theorem of
undecidability follows merely from the earlier nonregular language.

The successful direct compiler log and hashes are recorded in
`.work/strong-role-scope-state.json`; only `propext`, `Classical.choice`, and
`Quot.sound` occur in the audited endpoints. Parent integration and the complete
release gates remain separate.

## Consequences for completing the original goal

There is no equivalence theorem from the entire printed OWL order condition to
`StrongRanking`: the first example formally refutes it. Nor can an exact finite
DFA compiler cover every printed-W3C/current-`Regular` hierarchy: the existing
six-role nonregular-language theorem refutes that stronger proposal.

A useful next constructive extension is a compiler for one-sided linear recursive
components after combining unary hierarchy and chain dependencies. The first
example has such a component; the recognizer above is an actual proof of the
missing case. A reusable construction would allow already compiled lower-role
languages on the nonrecursive side and then prove exact substitution/closure and
reuse the existing finite-automaton model transports. It would expand coverage,
not settle the entire printed boundary.

For the original 2006 SROIQ hierarchy condition, a separate formalization and
finite-order-to-ranking proof after justified alias/symmetry normalization is
still needed before claiming complete coverage of that named condition. That
would settle a different, stronger syntax boundary; it would not retroactively
prove full printed OWL 2 DL or all of SROIQ(D). Datatypes and the other source
admission conditions remain independent obligations.

The implementation should retain the existing explicit boundary while this
language-scope discrepancy is reviewed. Changing the requested target to the
stronger original SROIQ condition, or claiming broader printed-OWL completeness,
requires an explicit project decision; this audit makes neither change.
