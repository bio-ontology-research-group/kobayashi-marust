# Exact executable Unicode pattern cardinality

The finite pattern parser now has a computable cardinality implementation, with
kernel-checked equality to the earlier reference result. It counts actual strings,
not syntactic branches or paths, and subtracts a finite list of excluded values
only once per distinct accepted string. This is a foundation for production pattern
facets; it does not yet enable pattern facets in the datatype oracle.

## Admission and semantic boundary

The public `XSDPattern.parseSizeWithout source excluded` returns an outer `none`
exactly when the existing finite-fragment parser refuses the source. A successful
parse returns `some (some n)`, where `n` is the exact cardinality. The inner option
is retained for compatibility with the general finite-automaton API, whose `none`
means an infinite language. Every language admitted by this parser is finite.

Accepted syntax is literal characters, dot, concatenation, alternatives (including
empty alternatives), and the previously documented XSD single-character escapes.
Caret and dollar are literals. Dot excludes carriage return and line feed, but
includes tab. Supplementary Unicode scalars are included. Grouping, repetition,
character-class syntax, ranges, categories and block escapes remain unsupported.
There is no arbitrary `Prop` predicate passed to an executable decision procedure.

The semantic target remains the [XSD 1.1 regular-expression language](https://www.w3.org/TR/xmlschema11-2/#regexs)
and [pattern facet](https://www.w3.org/TR/xmlschema11-2/#rf-pattern), using the
repository's XML-character predicate. This finite implementation is not a claim of
complete XSD pattern support. See `FINITE-PATTERN-FOUNDATION.md` for parser scope.

## Character classes and reachable states

`PatternCharacterPartition` partitions all Unicode scalars into singleton classes
for mentioned characters plus CR/LF, the remaining XML characters, and the
remaining invalid XML characters. The classification function assigns every scalar
exactly one class; the point/other/invalid fiber lemmas establish disjointness and
coverage. `weights_correct` proves the exact class weights from the existing
Unicode interval counts: 1,112,033 XML characters and 31 other scalars, with marked
points subtracted from the appropriate class. No Unicode enumeration is executed.
`CharClass.bucketTest_correct` connects this partition to each supported atom.

`DescendingDFA.Machine` lists reachable layers through a syntax-derived rank.
`step_mem` proves closure, including the final sink layer; `accepts_correct`
connects numeric states to the original machine. There is no fixed exploration
budget. `FinitePatternWeighted.unicode_accepts` then connects the weighted finite
alphabet machine to the actual string language.

## Executable sharing and exact result

`FiniteTransitionTable.lookup_tabulate` proves that materializing all transitions
preserves each lookup; `accept_tabulate` does the same for accepting states.
`WeightedCountWindow` computes the length-count window in one pass, sharing each
preceding array. `countWindow_correct` and `weightedSizeWithoutWindow_eq` prove
exact equality to the original weighted cardinality procedure, including infinite
languages and finite exclusions.

`sizeWithout_correct` identifies the result with the cardinality of accepted strings
minus excluded values; `sizeWithout_eq_reference` identifies it with the earlier
reference implementation. `FinitePatternCountAPI.parse_supported` automatically
establishes the counter's supported-atom condition for every successful parse.
`parseSizeWithout_correct` and `parseSizeWithout_finite` are the public capstones.

The numeric state list, transition table, accepting array, and count window are
materialized outside lookup closures. Generated C and bounded native controls are
preserved in `results/goal-audit/weighted-pattern-cardinality`. The 15 native
controls passed in 0.261 seconds under a 3 GiB address-space limit; the
64-character Greek literal improved from 16.635 seconds to 0.189 seconds.

## Remaining work and cost

Reachable residual sets may still grow exponentially with alternatives, and the
current representation uses linear searches for state encoding and class lookup.
The exact finite-automaton cardinality test examines lengths below twice the state
count; this bound is proved, not a configurable cutoff. Large exact cardinalities
use arbitrary-precision natural numbers. The native controls establish observed
behavior for their inputs, not a worst-case performance guarantee.

Next obligations are a compositional automaton construction for grouping and
repetition, full XSD character-class and escape semantics with computable weights,
Boolean combinations with existing datatype/length cells, and production oracle
integration with exact excluded interpreted-value subtraction. The current parser
and cardinality modules do not discharge those obligations.
