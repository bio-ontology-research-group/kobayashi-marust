# Supported XSD pattern reading and existing-cell refinement

This slice connects source pattern strings to the datatype map and the actual
existing string-cell partition. It proves an executable exact cardinality for
these refined cells, with source admission checked. It does not enable production
pattern facets, modify the existing arbitrary-`pat` oracle interfaces, or claim
full XSD regular-expression support.

## Independent source grammar

`FinitePatternReading` defines `SourceReading.Atom`, `BranchSyntax` and
`PatternSyntax` independently of the executable parser. Atom productions cover
ordinary XML characters, dot and the enumerated single-character escapes.
Branches concatenate atoms; patterns alternate branches, including empty ones.
`parseBranches_iff` proves parser success exactly equivalent to that grammar,
and `Matches_of_parse` proves its denotation equal to the compiled expression's
denotation. `admitted_iff` binds the executable source check to grammar membership.

The encoded fragment follows XSD 1.1 Part 2 productions 64–65 (alternation and
concatenation), 72–74 (atoms and ordinary characters) and 84 (single-character
escapes), plus dot. Matching consumes the whole string; caret and dollar are
ordinary characters. Dot excludes CR and LF; escaped n/r/t produce LF/CR/tab.
The specification defines pattern validity by membership in the denoted language.
Sources: [regex grammar and meaning](https://www.w3.org/TR/xmlschema11-2/#regexs),
[pattern validation](https://www.w3.org/TR/xmlschema11-2/#rf-pattern).

The formal specification here is a transcription of this supported fragment,
not a formalization of every XSD regex production. The character universe is the
repository's existing XML character predicate. Grouping, quantifiers, bracket
classes, ranges/subtraction, Unicode categories/blocks and multi-character escapes
remain refused. Unknown escapes, dangling backslashes and invalid XML source
characters are also refused. Negative requirements undergo the same admission
check as positive ones.

## Exact specialization, without changing arbitrary-pattern interfaces

`Matches source value` is defined by grammar derivations and their denotation;
it does not invoke the parser. The new total reading is:

```
reading fallback source value :=
  if admitted source then Matches source value else fallback source value

datatypeMap fallback := owl2MapP (reading fallback)
```

The fallback is an arbitrary proposition-valued relation. No computability or
correctness premise is imposed on it. Unsupported syntax keeps that relation's
meaning; it is not silently assigned false. The executable adapter refuses any
row containing unsupported syntax, regardless of polarity, so its results are
independent of the fallback. `reading_of_parse` and `reading_unsupported` prove
both branches exactly.

`FinitePatternFacetAdapter.parseRequirements_meaning` relates every signed source
requirement to its compiled membership condition. `map_pattern_of_parse` binds
that condition to the actual `datatypeMap.facet`, including the datatype IRI and
the interpreted facet literal. `rejected_requirement` proves a single unsupported
source forces refusal of the whole row.

The existing `owl2MapP pat`, `owlTheory pat`, `owlCheck` and
`oracleSpec_owl pat` are unchanged. The new map is an explicitly named
specialization, not a stronger theorem about arbitrary `pat`. A future theorem
for a full XSD reading must establish its agreement with this supported grammar;
its unsupported-source part can then be supplied as the fallback. No new axiom
is introduced to assume such agreement or computability.

## Refinement of actual production cells

`FinitePatternCellRefinement.fiber` is the actual preimage of an existing
`cellOf as`, intersected with a vector of source-pattern truth bits. The existing
base atoms and old cell ABI do not change. `fiber_cover` and `fiber_disjoint`
prove that these truth vectors cover each old fiber without overlap. These facts
are semantic and apply even to other old cell kinds; executable sizes in this
slice cover only `Cell.strR`.

`strRSize` takes the existing base atoms, indexed source strings, truth bits,
string profile, and existing length-cell index. It first rejects indices outside
`lengthCells as`, then invokes the source-bound pattern/profile counter using
`otherPts as`. Exact-length cells become an equality constraint; the old tail
becomes a minimum length at `lengthLimit as`. The counter removes distinct
interpreted literal values, not spellings. Tagged strings and URI values cannot
remove untagged string values.

`strRSize_result` has no supplied language oracle or hypothetical cardinality:
**every returned answer** implies all sources were admitted and equals the exact
cardinality of the actual refined `cellOf` fiber. This holds for every fallback.
Outer `none` means refusal; `some none` means an infinite cell; `some (some k)`
means exactly k values. `strRSize_rejected` explicitly covers unsupported positive
and negative sources. `facet_on_fiber` proves the actual map facet is constant
with the recorded truth bit on each refined cell.

## Validation and cost

All 15 printed capstones compile with only the standard Lean axioms. Kernel
controls cover the complete admitted escape list, empty branches, whole-string
matching, ordinary caret/dollar, dot's CR/LF behavior, Unicode, unsupported
positive/negative sources and invalid cell indices. The isolated native suite
passes 24 controls against the actual old cell structures in 21.56 seconds at
about 66.5 MiB RSS, under a 3 GiB address limit and 45-second timeout. Its negative
pattern with an unbounded language tail takes 18.15 seconds; the generic product
DFA remains expensive for such rows. This slice does not claim production-scale
performance across many pattern truth vectors.

## Remaining production obligations

The full oracle still needs an executable finite enumeration of refined cells,
exact cardinalities for every newly admitted value domain, an evaluator constant
on those cells, and a new `OracleSpec` for this explicit reading. The source
normalizer and all publication paths must use that same specialization with
mandatory guards and native regression coverage. Point cells and unchanged
nonstring cells must be preserved; tagged/plain-literal and URI pattern domains
cannot be accepted solely on the untagged-string proof above.

This slice is deliberately new, unimported leaf modules pending parent review:
`FinitePatternReading`, `FinitePatternFacetAdapter`, `FinitePatternCellRefinement`,
and `FinitePatternReadingTests`. Full grammar support and the standard-wide
semantic-map boundary remain open. No production admission claim follows from
these adapter/cardinality theorems alone.
