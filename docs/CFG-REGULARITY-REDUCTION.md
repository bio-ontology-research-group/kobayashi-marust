# Context-free grammars in the current regularity predicate

The current normalized predicate `SROIQ.Proc.Regular` admits an effective encoding
of arbitrary finite context-free grammars. The new, unimported `SROIQ/CFG*.lean`
modules prove that consistency of the resulting ontology is equivalent to
**disjointness of two independently supplied grammar languages**. This is a
stronger obstruction than the earlier nonregular-language example.

Combining this checked reduction with the classical undecidability of CFG
intersection emptiness rules out a terminating, computable, sound and complete
consistency procedure for **all finite normalized ontologies satisfying this
particular `Regular` predicate**. The classical undecidability theorem is an
external mathematical dependency, not a theorem formalized in this repository.
A Boolean-valued function without a computability requirement is not ruled out.

This does **not** refute standard SROIQ decidability, and it does **not** show that
any currently published CLI answer is unsound. The actual publication routes
also require a finite automaton construction or other stronger admission checks.
No production runtime, root import, build target, gate, or publication policy was
changed for this investigation.

## Primary sources and the scope distinction

The printed OWL 2 Structural Specification §11.1 defines the ordinary property
hierarchy using simple inclusions, equivalences, inverses and symmetry. Section
11.2 applies its chain-order alternatives to chains with at least two operands,
and separately forbids reverse ordinary-hierarchy paths for strict-order pairs.
These are the conditions implemented by `Proc.RegOrder`; the new proof constructs
an actual witness for that definition. [W3C Structural Specification,
§§11.1–11.2](https://www.w3.org/TR/owl2-syntax/#The_Restrictions_on_the_Axiom_Closure).

The original SROIQ regularity condition requires every role inclusion to respect
one common order, including ordinary non-equivalent unary inclusions. Definition
2 and the discussion of cyclic inclusions differ from the literal separation
above. Its decidability theorem cannot be applied merely because the current
`regularB` check succeeds. [Horrocks, Kutz and Sattler, *The Even More Irresistible
SROIQ*, Definition 2 and footnote 2](https://www.cs.ox.ac.uk/people/ian.horrocks/Publications/download/2006/HoKS06a.pdf).

The external computability premise is the undecidability of disjointness of two
context-free languages over a finite alphabet. Hesselink gives a direct reduction
from the modified Post correspondence problem to that problem. The finite rule
lists and finite terminal/nonterminal indices used here are effective grammar
descriptions of precisely that ordinary form. [Hesselink, *Post's Correspondence
Problem and the Undecidability of Context-Free Intersection*, 2015,
§4](https://wimhesselink.nl/pub/whh513.pdf).

The published second-edition errata page has no listed correction of this role
order condition. That page explicitly refers readers to the mailing-list archive
for unprocessed reports; this investigation has **not** exhausted that archive
or established the absence of a later interpretation or correction.
[W3C OWL errata](https://www.w3.org/2001/sw/wiki/OWL_Errata).

The mathematical implication therefore concerns the exact checked repository
predicate and the literal condition described above. Calling the language
“full standard SROIQ(D)” would conceal the relevant mismatch. Whether to repair
the accepted-input specification or retain an explicitly larger, undecidable
language is a separate scope decision; this slice makes neither change.

## Effective encoding

Let the terminal alphabet be `Fin t` and the nonterminals `Fin k`. For every
nonterminal `A` introduce two colors of low and high roles, `L(A,c)` and `H(A,c)`.
Add terminal roles, a fresh padding role `E`, and a seed role. Their injective,
computable indices use exactly `t + 2 + 4*k` role names.

For every color add `H(A,c) ⊑ L(A,c)`, and make `E` reflexive. A grammar production
`A → s₁ ... sₙ` becomes, for each color,

```
encode(s₁,c) ... encode(sₙ,c) E ⊑ H(A,c)
encode(terminal a,c) = terminal(a)
encode(nonterminal B,c) = L(B,!c)
```

Reflexive padding is essential. Unit productions become chains of length two,
and epsilon productions become the ordinary inclusion `E ⊑ H(A,c)`. No Chomsky
normal form conversion, epsilon removal, recursion bound or ambiguity assumption
is needed.

The strict order places each terminal and `E` below every high role, and each
low role of the opposite color below the high role. It also includes the required
inverse-left pairs. There are no strict outgoing edges from high roles, so the
order is irreflexive and transitive. The ordinary hierarchy from `H(A,c)` reaches
only itself and `L(A,c)`; neither can violate the reverse-path requirement.
`CFGRoleOrder.high_successors` and `shaped_order` prove this, and
`CFGRoleEncoding.roleOntology_regular` concludes actual `regularB = true`.

## Original grammar languages, not an abstract certificate assumption

`CFGRelationalSemantics` uses Mathlib's `ContextFreeGrammar.Produces`, `Derives`
and `language`. It proves relational soundness of contextual rewrites and their
unrestricted reflexive-transitive closure. A grammar with list rules is converted
to Mathlib's finite-set representation without changing membership.

In an arbitrary encoded ontology model, interpret nonterminal `A` as the
intersection of **both** low-color relations. The opposite-color body is then
available for either head color. Reflexivity supplies the padding edge; the
production and high-to-low inclusion complete the proof of each grammar rule.

For the converse, use the whole word domain `List (Fin t)`. A terminal appends
one letter; `E` is identity; either colored copy of a nonterminal appends any word
generated from that nonterminal. `word_model` and `wordInterp_models` prove all
productions. This domain can be infinite. No finite-model property is asserted.

`CFGGrammarPair` combines two independent grammar descriptions by disjoint
numeric nonterminal renaming. Both original start languages are proved equal to
the corresponding languages of the combined grammar. Thus the result does not
silently assume the two supplied languages originally share one grammar.

## Exact consistency equivalence

The ontology adds four concepts: an everywhere-true concept, a root concept, and
two disjoint target concepts. Every element has a successor for each terminal
role. A seed existential forces a root. All successors of that root under the
first start role belong to the first target concept; those under the second
start role belong to the second target concept.

A common generated word yields one shared terminal path from the same root.
Grammar soundness puts its endpoint in both target concepts, contradicting their
disjointness. Conversely, if the languages are disjoint, the word model assigns
**only the empty word** to the root concept and assigns each start language to its
target concept. Making every word a root would be incorrect because unrelated
suffixes could create additional clashes.

The capstone `CFGGrammarPair.pair_consistency_iff` therefore states:

```
Satisfiable (reduction of grammar₁ and grammar₂)
  ↔ ∀ w, ¬(w ∈ grammar₁.language ∧ w ∈ grammar₂.language)
```

It quantifies over ordinary nonempty object domains. There are no finite-domain,
finite-derivation, bounded-search, nominal-cover, supplied-automaton or C2a
premises. Neither number restrictions nor datatype constructs are used.

## Source OWL and production boundary

`CFGOWLSource` maps the exact normalized clauses to original OWL axiom syntax.
It uses computable injective `urn:cfg:` class/property names; treats an empty role
chain as reflexivity; and uses `owl:Thing`/`owl:Nothing` for empty Boolean
operands. `CFGSourceAdmission.declaredOntology` also supplies explicit class and
object-property declarations.

`Source.pair_declared_source_iff` proves the same equivalence using `OWL.Model`
for **every fixed datatype map**, rather than choosing a favorable map. Source
interpretations and normalized interpretations are related in both directions
on the same object domain. The new source document passes the existing
`Ontology.isSROIQDKB` syntax-fragment predicate by theorem.

This direct semantic bridge is independent of the implementation's existing
source normalizer. Four evaluated controls additionally run that actual
normalizer on the declared overlap, disjoint, epsilon/unit and nonlinear recursive
grammar examples and check its actual `regularB`. A universal theorem that this
specific normalizer preserves regularity on **every** generated grammar document
has not been proved here. Nor has a universal parser/serializer round-trip theorem
been added. Neither gap affects the normalized impossibility result or the
exact original-source semantic reduction; both limit claims specifically about
the current production input-processing path.

`Source.disjointViaSource` is an executable composition with a supplied source
solver. Its correctness theorem carries an explicit correctness premise for that
solver. It does not infer nonexistence of arbitrary functions of type
`Ontology → Bool`: noncomputable classical selectors can have that type. A fully
internal undecidability theorem would also formalize a machine model, effective
encodings and the classical CFG-intersection undecidability result.

## Validation and integration status

All nine new modules are unimported by the frozen production root. They are
validated by direct Lean compilation with printed axiom audits; the detailed
receipt binds source hashes, compiler outputs and logs. Kernel controls establish
a contradictory overlap example, a satisfiable disjoint example, and an epsilon
word derived through two unit productions. Evaluated controls check current
regularity, source-fragment admission, fresh names, parsing and the existing
normalizer on the representative examples. They perform no exhaustive ontology
model search.

A fresh integrated Lake build and whole-project gate run are separate parent
integration work. This investigation neither replaces their evidence nor claims
a completed production release.
