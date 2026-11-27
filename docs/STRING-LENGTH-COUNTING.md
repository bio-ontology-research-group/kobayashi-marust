# Exact finite-length string counting: foundations and remaining connection

`StringRefinementLength.lean` proves a weighted counting algorithm and exact
finite-length reference cells over the full Unicode scalar alphabet. It also
proves literal-point subtraction and reduces each of the seven string profiles
to the difference of two nested datatype counts. It does not yet enable any
length facet in the production oracle.

## Checked results

All theorem names below have namespace
`ContextCalculus.OWL.Datatypes.StringRefinement.Length`.

`weightedDP_concrete` proves that an array-backed dynamic program computes the
exact number of accepted words of length `n`. The input is a finite concrete
alphabet, a classifier into finitely many character classes, a deterministic
transition function on `Fin m`, and a Boolean acceptance function. The weight of
each class is derived as the cardinality of its concrete alphabet fiber. Empty
classes have weight zero. No supplied reachability, closure, class-inhabitation,
or counting premise is used.

The theorem's transition semantics is exactly
`step state (classify character)`. To use this theorem for a datatype, the
transition system still needs a proof that its acceptance equals that datatype's
existing lexical predicate. The theorem alone does not establish that connection.

`unicodeEquiv` uses the Lean core bijection between `Fin Char.numCodePoints`
and `Char`. There are 1,112,064 scalar values: all Unicode code points except the
surrogate interval. No ASCII restriction or sample alphabet is assumed.
`encodeWord_injective` and `encodeWord_surjective_length` connect Unicode words
bijectively to strings of exactly the stated character length.

`fixedCell_remove_encard` proves the exact cardinality of the actual set

```
{ s | s.length = n ∧ xmlString s ∧ accept (signature s.toList) ∧ s ∉ points }
```

as the cardinality of a finite reference set. `fixedCell_remove_card` subtracts
only distinct points that satisfy the length and membership conditions. Duplicate
literal spellings must not be counted twice, and literals in other cells must
not be subtracted. This theorem takes already interpreted string values; applying
it to production literal values also requires extracting untagged string values
from the existing literal-point list.

`cumulative_kind` connects the six nontrivial cumulative levels to the actual
membership bits. `fixedCell_layer_card` proves:

```
card(exact profile k at length n)
  = card(cumulative level k at length n)
    - card(cumulative level k + 1 at length n)
```

Level zero contains all XML-valid strings of that length. Level seven is empty,
proved by `cumulative_seven`. Consequently the six lexical counters can be
developed independently; a product of all six lexical state machines is not
required.

The small kernel tests check unequal character-class multiplicities (two and
four concrete letters), exact accepted-word counts at lengths two and three,
non-ASCII characters, a supplementary-plane character, and the surrogate gap.
No full Unicode alphabet or string enumeration was evaluated by those tests.
The printed axiom audits contain only `propext`, `Classical.choice`, and
`Quot.sound`.

## Practical costs and next obligations

The reference `fixedCell` enumerates `1,112,064 ^ n` words. It exists to state and
prove the exact specification; it is not suitable for production evaluation and
was not executed. For example, even length two entails over one trillion words.

After weights are available, `weightedDP` uses `n × m × number_of_classes`
transitions, with arbitrary-precision integer arithmetic. Each preceding layer is
stored in an array and accessed by state index. The current generic `weight`
definition computes each fiber independently, so obtaining all weights by direct
evaluation costs one alphabet scan per class. A one-pass histogram or proved
interval formulas are required before using large Unicode classifiers routinely.

The concrete continuation is:

1. Prove finite Unicode character-class counts against `isXMLChar`, normalized
   character membership, `isNameStartX`, `isNameCharX`, and colon exclusion.
   The string and normalizedString counts are alphabet powers. NMTOKEN is empty
   at length zero and otherwise a name-character power; Name and NCName use a
   starting-character count times a remaining-character power.
2. Define and prove a four-state token scanner: empty, last character not a
   space, last character a space, and invalid. Normalization and the ban on
   leading, trailing, or doubled spaces must match `isTokenX` exactly.
3. Define and prove a language-tag scanner with first-group and later-group
   lengths from zero through eight, plus an invalid state. Its character classes
   are ASCII letters, digits, hyphen, and other Unicode characters. This uses
   at most 19 states and must match the existing `splitOn` definition, including
   nonempty components and the eight-character bounds.
4. Apply the proved cumulative subtraction, then subtract interpreted literal
   points. Extend fixed-length counts to length intervals and unbounded tails.
   Prove exact emptiness/finite/infinite behavior for every resulting interval;
   do not assume every profile has a witness at every length.
5. Integrate length, minLength, and maxLength restrictions into the production
   cell partition and reprove its existing capstones and native controls.

`xsd:pattern` is outside this construction. The current datatype map takes an
arbitrary proposition-valued `pat`; no computable regular-expression matcher is
silently substituted for it.

Evidence: `results/goal-audit/string-length-foundation/`.
