# String length native controls

Run `python3 check.py /path/to/km-owl-reference --before` for the source snapshot
before length support, and omit `--before` for the candidate. Save JSONL output.
The expected table distinguishes new supported cases, unchanged controls,
unchanged parser rejection, and still unsupported restrictions. The two malformed
bound cases must be rejected by the OFN parser; they are not consistency answers.

The supplementary-plane string has one Unicode character and four UTF-8 bytes.
Its length-one and length-two fixtures distinguish character counting from byte
counting. Length zero, minimum-only tails, intervals and contradictory bounds
are covered alongside all seven untagged string kinds.

Exact large cardinalities and duplicate literal subtraction are checked in
`OracleStringLengthTests.lean`; the native fixtures check acceptance and
consistency through the production OFN route.
