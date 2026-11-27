# Boolean finite-pattern value cells

This foundation counts Boolean pattern-membership cells of untagged XML strings, with length facets and finite interpreted-value exclusions. It does not enable a new production datatype or assign an implementation to the arbitrary `pat` argument in the datatype map. The five modules are registered in the proof root and axiom gate; production datatype admission is unchanged.

`CellCompiler.parsedSize sources bounds points` is executable. Each source has a positive or negative membership bit. The existing finite-fragment parser must accept every source, including negative requirements. The outer `none` means parser refusal; `some none` means an infinite cell; `some (some n)` is its exact finite cardinality, including zero.

The capstone `CellCompiler.parsedSize_correct` proves that, after successful parsing, the answer counts exactly the values `Val.str s none` satisfying all of:

* `xmlString s = true`;
* membership in each compiled finite-pattern language agrees with its requested bit;
* every `length`, `minLength`, or `maxLength` condition holds;
* no supplied interpreted literal point equals that value.

No oracle assumption about an arbitrary predicate appears in this statement. `parseRequirements_supported` derives the compiler's character-class precondition from successful parsing. Finite-pattern matching here is the existing `stringLanguage` semantics, not a newly claimed equivalence with the full XSD pattern facet.

## Construction and exactness

`FiniteDFABoolean` combines finite numeric automata with any Boolean operation, proves product evaluation and complement evaluation, and supplies a saturating length monitor. Its exact weighted counter materializes transition and acceptance tables before counting. The finite/infinite decision is the existing proved productive-cycle criterion, implemented by a finite window of word-length counts.

`FiniteDFAStringValues` transports word cardinality through the Unicode/string bijection and then through the injective untagged-string value constructor. It uses the existing `stringPoints` interpretation and deduplication. Two equal untagged string values remove one point; a tagged string or URI with identical spelling removes none.

`FinitePatternCells` connects an individual pattern machine to the existing finite-pattern semantics and intersects complements with the XML character domain. A complement never admits a NUL merely because the positive pattern rejects it.

`FinitePatternMembershipCells` builds all required pattern machines over one shared character partition containing every mentioned literal plus CR/LF. The previously proved full-Unicode fiber weights apply once to this common alphabet. Weights of independently classified characters are never multiplied. Product states combine tests on the same word, so overlapping patterns are counted exactly.

The length boundary is the maximum numeral in the supplied facets, with zero for no facets. States record exact lengths through that boundary and one saturated tail. `saturated_lengths` proves that saturation preserves every supplied comparison; this is a syntax-derived finite construction, not a fixed search cap.

## Runtime and scope

If `S` is the product state count and `C` the number of character classes, transition construction uses `S*C` entries. The exact finite/infinite count examines lengths below `2*S`; dynamic counting takes roughly `S²*C` arithmetic operations, with arbitrary-precision integer costs in addition. State products can grow exponentially in the number of patterns, and the length monitor grows linearly in the largest explicit bound. This foundation has no claim of practical performance on large products or enormous numerals.

The parser still covers finite alternatives of fixed-width literal, dot, and supported escaped characters. Grouping, repetition, general character classes, Unicode categories, and the full XSD regex interpretation remain outstanding. Shared character refinement and scanners for the other six untagged string kinds, tagged strings, nonstring pattern rules, Boolean datatype-cell integration, and a proof tying the production pattern parameter to the parser/compiler are also outstanding. Neither `Cells` nor `Oracle` admission changes; root and gate registration only make the proofs mandatory checks.

The companion receipt records the private compiler checks, axiom audits and bounded native controls. No native binary is committed.
