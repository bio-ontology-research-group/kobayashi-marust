The eight cases of review r6 (December 2026) for a literal of `rdf:PlainLiteral` in OWL/XML,
each as functional syntax (`.ofn`) and OWL/XML (`.owx`), as the reviewer wrote them.

`<Literal datatypeIRI="...#PlainLiteral">x@en</Literal>` is the literal `"x@en"^^rdf:PlainLiteral`:
the string `x` with the language tag `en`. Up to 2.1.5 the OWL/XML reader took the text as the plain
string `x@en` (and `x@` as the plain string `x@`), so x1, x4, x7 and x8 got the opposite answer to
their functional-syntax twins. Test: `engine/tests/release216_review_r6.rs`.

`j_dj_*.ofn` and `j_du.ofn` are the reviewer's cases for a disjointness whose operands become the
same expression once an unknown datatype is read as `rdfs:Literal`. A session must answer them as
`classify` does (same test file).
