# URI and binary length facets

The production datatype oracle now computes length, minimum length and maximum
length for `xsd:anyURI`, `xsd:hexBinary` and `xsd:base64Binary`. It uses the existing
value map unchanged. The checked cell and oracle correctness theorems cover the
expanded admission domain; actual native validation must accompany the rebuilt
reference executable before reporting production runtime success.

## Meaning and exclusions

URI lengths count Unicode scalar characters, not UTF-8 bytes. The current map
admits XML-character strings and preserves their lexical content: no percent
unescaping, base resolution, whitespace collapse or Unicode normalization is
introduced. Thus `%41` has length three, and a supplementary scalar has length
one. URI and ordinary string values remain distinct constructors.

Binary lengths count decoded octets. Two hex digits describe one octet; base64
padding and allowed interspersed spaces contribute no octets. Equivalent hex
letter case or base64 spacing forms identify the same value and therefore remove
one excluded point. Invalid lexical forms contribute no interpreted value. Hex
and base64 retain distinct constructors even for the same octet sequence.

This separation matches [OWL 2 §4.5](https://www.w3.org/TR/owl2-syntax/#Binary_Data),
which makes the two binary domains disjoint copies of octet sequences.
[OWL 2 §4.6](https://www.w3.org/TR/owl2-syntax/#IRIs) separates URI from string values
and disallows base resolution of relative URI literals. The URI count specifically
targets the current map's [XSD 1.1 XML-character value space and identity mapping](https://www.w3.org/TR/xmlschema11-2/#anyURI);
it does not impose a different RFC URI grammar. [XSD length](https://www.w3.org/TR/xmlschema11-2/#rf-length)
uses characters for URI and octets for binary values. No claim about completeness
of unrelated lexical forms or facets follows from this extension.

`ValueLengthLiteralBridge.uri_literal_value`, `hex_literal_value`, and
`base64_literal_value` connect these statements to actual `litVal` results.
`binary_literal_exclusion` and `uri_literal_exclusion` identify excluded points
with successful interpreted literals. `binary_literal_fixed_encard` and
`uri_literal_fixed_encard` prove exact cardinality after those exclusions.

## Cells and correctness

Each URI/hex/base64 rest cell now carries either an exact length below the largest
mentioned bound plus one, or the infinite tail starting there. Finite counts are
`1112033^n` for URI and `256^n` for each binary domain, minus distinct matching
interpreted points. The empty value has size one in each domain before exclusion.
The existing `ValueLengthCells` proofs establish the power counts and infinite
tails after finite exclusion; `ValueLengthBands` packages them for the actual
exact-length/tail partition. These formulas are executed directly: no strings or
byte sequences are enumerated.

`ValueLengthSemantics` connects the generic executable length to the unchanged
map facet predicate, requiring exactly the ten admitted kinds and a nonnegative
integral bound. `ValueFacetCells` connects URI/binary rest-cell shapes and point
exclusions to the production partition. `encard_uriRest` and `encard_binaryRest`
feed the existing `cellSpec`; `evalCell_correct`, `ext_iff_drEval` and
`oracleSpec_owl` then cover the expanded oracle. The fast frontend hash includes
the new exact-length/tail indices.

The old seven-kind `stringLengthKind` helper and old `facet_string_length` theorem
are preserved. `string_length_atom_preserved` proves that the generalized length
atom has the original meaning on every previously enabled string kind. Numeric,
float and date/time definitions retain their previous meanings. The generic atom
keeps its historical name `strL`; its supported kind check is now
`valueLengthKind`.

Only the three length facet names are newly enabled. Arbitrary patterns,
language ranges and tagged PlainLiteral lengths are still declined. Negative or
fractional length bounds retain the frontend's rejection; at the raw map/oracle
level an ill-typed bound gives an empty restriction. No guessed interpretation
or silent unsupported-facet acceptance is introduced.

## Validation and remaining cost

The new regression module checks empty and one-character/octet capacities,
constructor disjointness, interpreted-value alias removal, contradictory bounds,
infinite tails and continued refusal of unsupported facets. The new native suite
has 37 cases, including exact 255-octet capacity after one excluded decoded value
and rejection of a request for 256 such distinct values. The previous executable
passed all 37 before-controls, correctly declining the newly supported inputs.
The existing 28 string-length and 15 refined-string native suites must also pass
after rebuilding; their two URI/hex refusal expectations are updated to success.

The reproducible receipt is `results/goal-audit/value-length-integration`.
The number of exact cells is linear in the largest length bound, so a large
bound written with few decimal digits can still be expensive. Exact natural
number counts also grow with the requested length. There is no arbitrary
exploration limit and no timeout is treated as a semantic answer. The extension
does not close the remaining pattern, tagged-string, language-range, or broader
OWL completeness obligations.
