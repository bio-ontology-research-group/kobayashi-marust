# The OWL 2 role-order condition is weaker than SROIQ regularity

The W3C text of the OWL 2 DL restriction on the property hierarchy
([Structural Specification, §11.2](https://www.w3.org/TR/owl2-syntax/#The_Restrictions_on_the_Axiom_Closure))
admits role hierarchies that the original SROIQ condition
([Horrocks, Kutz and Sattler, KR 2006, Definition 2](https://www.cs.ox.ac.uk/people/ian.horrocks/Publications/download/2006/HoKS06a.pdf))
rejects. Taken literally, it admits ontologies whose consistency is undecidable.
KM 1.8.0 proves completeness for the SROIQ condition only.

## The difference

Both conditions ask for a strict order `<` on object property expressions.

* **SROIQ (HKS 2006):** every role inclusion `w ⊑ R`, including a one-role
  inclusion `S ⊑ R`, must respect `<`. A one-role inclusion needs `S < R`
  or `S` equivalent to `R`.
* **OWL 2 text:** the order constraints apply only to chains with at least two
  properties. One-role inclusions only enter through the condition "if
  `OPE1 < OPE2` then `OPE2 →* OPE1` does not hold". That condition forbids an
  inclusion path that goes against a single order pair. It does not forbid a
  cycle that alternates between order pairs and inclusions.

Example (`docs/owl2-role-order-gap/gap.ofn`):

```text
P ⊑ A      Q ⊑ B      C ∘ B ∘ C ⊑ P      A ∘ D ⊑ Q
```

The order `B, C < P` and `A, D < Q` satisfies every bullet of the W3C text,
since `P` reaches only `A` and `Q` reaches only `B` through inclusions. In
SROIQ, `P ⊑ A` and `Q ⊑ B` force `P < A` and `Q < B`. Together these give the
cycle `B < P < A < Q < B`. The property `A` then contains exactly the words
`Cⁱ A (D C)ʲ` with `i = j`, a non-regular set.

## What is proved in Lean

All of these use only `propext`, `Classical.choice` and `Quot.sound`.

| Claim | Lean theorem |
|---|---|
| KM's `Regular` predicate is the W3C §11.2 text, clause for clause | `SROIQ.Proc.RegOrder`, decided by `regularB_iff` |
| The example satisfies the W3C condition | `SROIQ.RegularLanguageObstacle.regular` |
| The example has a non-regular role language | `RegularLanguageObstacle` (balanced-slice theorems) |
| Every pair of context-free grammars encodes as an OWL source ontology that passes the W3C condition, and its consistency is exactly disjointness of the two languages | `SROIQ.CFG.consistency_iff_disjoint`, `reduction_regular`, `CFG.Normalizer.grammar_pair_source_boundary` |
| The example is not SROIQ-regular | `SROIQ.HKSRegularity.nonregular_not_hks` |
| Every SROIQ-regular hierarchy is compiled to exact finite automata | `HKSRegularity.admittedB_of_hks`, `compiled_exact_of_hks` |

Disjointness of two context-free languages is undecidable (for example,
[Hesselink 2015, §4](https://wimhesselink.nl/pub/whh513.pdf)). So no
always-terminating procedure decides consistency correctly for every ontology
that meets the literal W3C text. That last step uses the classical result; it
is not formalized in Lean. Details: `CFG-REGULARITY-REDUCTION.md` and
`CFG-SOURCE-NORMALIZATION.md`.

## What tools do

OWL API 5.5.1 and HermiT 1.4.5.519 already use the stricter reading. Both reject
the example (`docs/owl2-role-order-gap/Gap.java`, output in `tools-output.txt`):

```text
OWL API OWL2DLProfile in profile: false
  Use of property in chain causes cycle: <http://ex.org/gap#B> ...
HermiT: java.lang.IllegalArgumentException: The given property hierarchy is not regular.
```

KM 1.7.0 follows the literal text. It accepts the example and reports it
consistent, which is correct for this input.

## Is this known?

We found no published statement of this gap. The W3C OWL errata page lists no
correction to §11.2. We have not searched the OWL working-group mailing-list
archive, so an earlier report may exist. Since the main tools already apply the
SROIQ reading, the gap is most likely an oversight in the wording of the
specification, not a design choice.
