# Exact string length facets in the datatype oracle

The production datatype oracle now has a partition for `length`, `minLength`,
and `maxLength` on `xsd:string`, `xsd:normalizedString`, `xsd:token`,
`xsd:NMTOKEN`, `xsd:Name`, `xsd:NCName`, and `xsd:language`. The source extension
has passed proof and native regression validation, including all 28 string-length
controls. The later URI/binary extension preserves these controls.

The first native candidate passed 26 of 28 cases. The language interval and
minimum-only tail cases timed out after 30 seconds. Generated C exposed repeated
rebuilding of the function-valued weighted counter's preceding arrays; a separate
array-valued runtime replacement was subsequently proved and validated. The failed outputs are retained
and no semantic result is inferred from either timeout. The successful integrated
results are retained in `results/goal-audit/nominal-fact-full-integration` and
`results/goal-audit/value-length-integration`.

## Meaning and partition

Lengths count Unicode characters using the existing `String.length` semantics,
not UTF-8 bytes. The character predicates and seven datatype membership profiles
are unchanged. The finite counts cover all Unicode scalar values and preserve
the existing XML character restrictions.

For each exact membership profile, the partition has one cell per length below
one plus the largest facet bound, followed by an infinite tail. With no length
bounds it retains one infinite cell per profile. Every bound comes from the input;
there is no fixed cutoff. `length_bound_lt` proves that every participating bound
lies below the tail, and `lengthCellEval_correct` proves that evaluation is
constant there: minimum-length constraints hold, while equality and maximum-length
constraints fail. Exact-length cells evaluate the ordinary length comparison.

`cellSpec` uses the concrete Unicode counters and literal-point subtraction for
finite cells, and the explicit infinite-tail theorem for unbounded cells. Points
are interpreted values: duplicate spellings of the same value remove one point,
and values in another profile or at another length remove none. Numeric,
floating-point, time, tagged-string, URI, binary and other non-string cells retain
their previous partition and cardinality formulas.

`evalCell_correct` connects the new atom to those cells. `facet_string_length`
connects the frontend compiler to the existing datatype map, and the original
`ext_iff_drEval` and `oracleSpec_owl` statements retain their meaning for the
expanded supported language. Unknown or mixed unsupported string facets remain
declined. A malformed nonnegative-integral bound is empty under the internal
datatype-map semantics; the OFN parser rejects negative or fractional length
bounds before that internal oracle is called.

## Validation and limits

`OracleStringLengthTests` imports the prior oracle regressions and checks all
seven kinds at length one, empty-string behavior, length intervals, inconsistent
bounds, infinite minimum-only tails, duplicate literals, and Greek and
supplementary-plane characters. It also checks that pattern, mixed pattern/length,
URI length, and binary length restrictions remain outside the supported slice.

The paired native harness is `lean/testdata/string-lengths/check.py`. Its 28
fixtures comprise 19 newly supported length cases, four unchanged positive
controls, two unchanged parser rejections, and three unchanged unsupported cases.
Run the prior binary with `--before`; run the rebuilt candidate without it.
The harness uses one CPU, a 6 GiB address-space limit, and a 30-second timeout per
fixture. Failures to start are separate from consistency or parser outcomes.

The cell count grows linearly with the largest bound, whose decimal spelling may
be much shorter than its value. Computing each length independently currently
repeats dynamic-program layers and can require quadratically many layers across
the prefix. Arbitrary-precision counts also grow with the bound. These costs are
explicit and no resource limit is interpreted as a semantic answer.

Pattern and language-range facets, lengths on tagged literals, URI and binary
values, and full datatype completeness remain separate obligations. This slice
does not establish completeness of the whole reasoner.

Evidence: `results/goal-audit/string-length-integration/`.
