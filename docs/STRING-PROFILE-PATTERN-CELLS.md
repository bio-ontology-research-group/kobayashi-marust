# Shared Unicode alphabet for string-profile pattern cells

This proof slice connects the finite pattern compiler to the **existing seven
untagged string profiles**, rather than introducing a separate string universe.
The executable cardinality counts actual interpreted values after literal-point
removal. It does not enable pattern facets in the production datatype oracle.

## What is proved

All APIs below are in
`ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition`.

* `classify_correct` factors the existing XML, normalization, Name, NameStart,
  ASCII letter/digit, space, hyphen and colon predicates through ten disjoint
  classes. `weights_correct` proves the actual Unicode fiber sizes. These cover
  all 1,112,064 Unicode scalars, including the 31 excluded by the current XML
  predicate; there is no ASCII-only replacement or Unicode enumeration.
* `letterWeights_correct` splits out each finitely mentioned pattern character
  and subtracts its actual class membership once. `patternLetter_correct` proves
  that projecting this alphabet to the previous pattern alphabet preserves every
  character, including CR/LF and marked invalid XML characters.
* `cumulativeMachine_kindSem` and `xmlMachine_kindSem` connect the scanners to the
  existing `kindSem` for string, normalizedString, token, NMTOKEN, Name, NCName,
  and language. `profileMachine_correct` recognizes each existing disjoint
  profile by subtracting the next cumulative kind. Token and language reuse the
  existing proved scanners; the name family uses a proved head/tail scanner.
* `compileProfile_correct` intersects a profile with every positive or negative
  finite-pattern requirement and all length, minLength and maxLength constraints.
  Negation is restricted to the selected XML string profile, not arbitrary values.
* `profileSize_correct` proves exact set cardinality for untagged `.str` values
  after removing interpreted points. Duplicate points remove one value; tagged
  strings, URIs and points outside the selected cell remove none. `none` means
  infinite cardinality, not unsupported syntax.
* `profileSize_fixed` proves the preservation bridge: no patterns plus exact
  length gives **exactly the existing production `fixedSize`**, for all seven
  profiles, every length and every point list.
* `parsedProfileSize_correct` binds successful parsing to that cardinality.
  Its outer `none` is refusal; `some none` is a proved infinite cell.

The ten weights, in classifier order, are:

| Class | Scalars |
| --- | ---: |
| Invalid XML | 31 |
| CR, LF, tab | 3 |
| Space | 1 |
| Normalized non-name character, excluding space | 140,396 |
| Other non-start name character | 116 |
| ASCII digit | 10 |
| Hyphen | 1 |
| Colon | 1 |
| ASCII letter | 52 |
| Other name-start character | 971,453 |

These are counts for the repository's existing Unicode predicates. No claim is
made here about a new Unicode version or a changed datatype value map.

## Cost and validation boundary

A profile uses two adjacent scanners, with at most 57 product states before
patterns and length constraints. The shared alphabet has ten residual classes
plus one class per distinct marked character. Pattern automata and the saturated
length machine multiply the state count. Exact cardinality uses the existing
finite-DFA weighted count window. When a positive finite pattern or a length/maxLength
constraint supplies an upper bound, `finiteBound_correct` and
`boundedValueSize_eq` justify counting only through that bound. This shortcut is
proved equal to the full DFA answer for finite and excluded-value cases; a
missing bound keeps the full procedure. Large combinations can still be expensive.
There is no arbitrary cutoff in the semantics or returned cardinality.

The new source modules are `StringCharacterPartition`, `StringPatternPartition`,
`StringKindAutomata`, `FiniteDFABoundedValues`, `FinitePatternLengthBound`,
`StringProfilePatternCells`, and `StringProfilePatternTests`. They are new leaves; existing Cells, CellsEval,
Oracle and admission routes are unchanged. Reproducible proof/native evidence is
in `results/goal-audit/string-profile-pattern-cells`. The initial full-state-bound
implementation completed 11 controls and timed out after 45 seconds at the next
intersection. The corrected implementation passed all 24 controls in 4.90 seconds
at about 65 MiB RSS, under the same 3 GiB memory and 45-second time limits. The
failed observation is retained separately; it is not counted as a passing test.

## Required semantic bridge before production admission

The current `Map.facetSem` takes an arbitrary proposition-valued `pat regex s`.
No computable parser can be proved equivalent to every such parameter. The
existing oracle's pattern refusals make its old parameter-uniform theorem valid;
this slice does not change that fact.

The required next semantic work is to define a specification relation
`XSDMatches regex s` independently of the partial executable parser, then prove
that every successfully parsed supported expression denotes exactly this
relation. In particular the proof must handle literal and escaped characters,
empty branches, alternation, dot's CR/LF exclusions, XML character validity and
whole-string matching. The XSD specification defines pattern validity using
membership in the expression's denoted language and specifies implicit matching
at both ends. This is not a substring search. Sources:
[pattern validation](https://www.w3.org/TR/xmlschema11-2/#rf-pattern) and
[regular-expression semantics](https://www.w3.org/TR/xmlschema11-2/#regexs).

After that bridge, specialize the map to this specific relation and prove that
its facet membership is constant on each compiled cell, with a disjoint,
covering partition and exact cardinality. The source normalizer, literal map and
supported-facet checker must bind to the same relation and report refusal for
syntax outside the proved parser. An assumption that a caller's arbitrary
`pat` is computable, or defining unsupported syntax to mean false, would not
close this obligation.

Grouping, repetition, full character classes/ranges/subtraction, Unicode
categories/blocks and remaining standard escapes are still outside the current
parser. Tagged string and other pattern-applicable value domains, full XSD
syntax, production oracle integration and mandatory native release coverage
remain outstanding. This is a reusable counting/partition proof, not a claim of
completed datatype or OWL completeness.
