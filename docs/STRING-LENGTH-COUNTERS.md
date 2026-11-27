# Exact Unicode string-length counters

The eight new string-counting modules connect the previously proved weighted
counting algorithm to the actual datatype lexical predicates. They give exact
finite counts for all seven refined string profiles, subtract distinct interpreted
literal points, and prove that every profile remains infinite above every finite
length bound after finite point removal. These foundations do not yet enable
length facets in the production oracle.

All names below are in `ContextCalculus.OWL.Datatypes.StringRefinement.Length`.
The root import `StringLengthCounterTests` imports the complete new chain.

## Exact connection and scope

`Token.xml_token_correct` proves that the four-state scanner accepts precisely
XML-valid strings satisfying the existing `isTokenX`. `Language.language_correct`
connects the nineteen-state scanner to the existing `Parse.isLanguageTag`, including
the first alphabetic component, subsequent alphanumeric components, hyphens,
nonempty components, and the eight-character component bound.

`UnicodeCounts` proves class sizes by disjoint ordinal intervals across all
1,112,064 Unicode scalar values. It does not enumerate a sample alphabet or
replace XML character predicates with ASCII predicates. The proved counts are:

| Character class | Number of scalars | Use |
| --- | ---: | --- |
| XML-valid | 1,112,033 | string |
| XML-valid normalized | 1,112,030 | normalizedString |
| XML-valid normalized nonspace | 1,112,029 | token |
| XML name start | 971,506 | Name first character |
| XML name character | 971,633 | Name/NMTOKEN continuation |
| XML name start without colon | 971,505 | NCName first character |
| XML name character without colon | 971,632 | NCName continuation |

`token_weights` and `language_weights` prove the concrete scanner weights equal
the actual Unicode classifier fiber cardinalities. `tokenCount_correct` and
`languageCount_correct` then identify the executable dynamic programs with the
exact string-set cardinalities. `StringSimpleLengthCounters` supplies the five
power/product formulas for the other nested lexical sets.

`cumulativeCount_correct` connects all eight cumulative boundaries, including
the universal XML string boundary and the empty upper boundary. Subtraction of
successive boundaries gives `profileCount_correct` for each of the seven exact
membership profiles. Empty strings and empty finite cells are handled explicitly;
there is no assumption that a profile contains a string at every length.

`fixed_encard` counts actual `Val` values of one profile at one length after
removing the interpreted literal-point list. Only distinct matching untagged
string values are subtracted. `tail_encard` proves infinitude above any natural
length bound after removing any finite set of values, using existing explicit
injective witnesses shifted beyond that bound. Neither theorem assumes a
supplied cardinality, witness, closure, or nonemptiness condition.

The kernel tests exercise lengths zero through three, the length-two partition
sum, duplicate literal points, points in other cells, the empty string, colon,
and a non-ASCII literal. The finite-point-removal tail test uses bound 100.
The printed audits use only `propext`, `Classical.choice`, and `Quot.sound`.

## Production continuation and costs

The next production partition will enumerate exact lengths below one plus the
largest facet bound and retain one infinite tail per profile. The bound comes
from input syntax, with no arbitrary cutoff. When no length facets occur, no
finite-length subdivision is needed. The number of cells grows linearly with
the largest bound, whose decimal spelling can be much shorter than its value.

One token count uses four states and three character classes; one language count
uses nineteen states and four classes. Counting at length `n` uses a linear
number of dynamic-program layers and arbitrary-precision integers. Computing
every length independently can require quadratically many layers across the
whole prefix; a future shared table can remove that repetition. The reference
enumeration of `1,112,064 ^ n` words is only a specification and is never executed
by these counters or tests.

Remaining integration obligations are the cell partition, constant atom
evaluation, frontend facet compilation, production cardinality capstones, and
paired native regression tests. The planned slice is length, minLength, and
maxLength for untagged string datatypes. This does not establish support for
pattern, language-range, tagged literals, URI or binary length facets, nor full
datatype completeness.

Evidence and source binding: `results/goal-audit/string-length-counters/`.
