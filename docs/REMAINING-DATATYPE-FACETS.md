# Remaining datatype facets after untagged string lengths

The next production slice should enable length, minLength and maxLength for
`xsd:anyURI`, `xsd:hexBinary`, and `xsd:base64Binary`. Their current value spaces
admit closed finite counts and explicit infinite tails. New counting proofs can
be developed without changing the frozen production partition or oracle.

## Source boundary and priorities

| Domain | Current semantics | Oracle gap | Next proof |
| --- | --- | --- | --- |
| URI lengths | XML-valid strings | Three length facets | Power count, point removal |
| Binary lengths | Decoded octet lists | Three length facets | Power count, point removal |
| PlainLiteral lengths | Tagged or untagged strings | Three length facets | Tagged fixed-length infinitude |
| Language ranges | Basic tag prefix filtering | All restrictions | Exact tag membership cells |
| Patterns | Arbitrary parameter `pat` | All restrictions | Concrete matcher and exact automata |
| Digit facets | No map branch | Outside present map | No OWL-required extension |

Concrete definitions are `Map.kindSem`, `strPart`, `octets`, `stringish`,
`facetSem`, and `langMatch` in `lean/ContextCalculus/OWL/Datatypes/Map.lean`.
`Lexical.ValOf` represents URI, hex and base64 values by separate constructors;
`Parse.facetsOf` accepts the three length facets on all three domains. The
production `Oracle.drSupported` currently enables length facets only for the
seven untagged string kinds.

OWL 2 requires the three length facets for binary types; their value spaces are
disjoint copies of finite octet sequences. URI additionally requires pattern.
Numeric normative facets are the four bounds, so totalDigits/fractionDigits
are not missing required OWL 2 facets. See [OWL 2 §4.1, §4.5 and §4.6](https://www.w3.org/TR/owl2-syntax/#Datatype_Maps).

The map's URI representation is consistent with XSD 1.1: its value and lexical
spaces contain finite XML-character strings and its lexical mapping is identity.
No narrower ASCII or URI grammar is needed for these counts. See
[XSD 1.1 §3.3.17](https://www.w3.org/TR/xmlschema11-2/#anyURI).

## Exact counting construction

The new `ValueLengthCells` module develops these statements against actual `Val`
values and a finite list of interpreted literal values:

```
binary_fixed_encard hex points n:
  card { v | v = binaryVal hex bytes, bytes.length = n, v off points }
    = 256^n - number of distinct matching binary points

uri_fixed_encard points n:
  card { v | v = uri s, XML-valid s, s.length = n, v off points }
    = 1112033^n - number of distinct matching URI points
```

The binary Boolean selects the hex or base64 constructor, preserving their
disjointness. Removal is by decoded octet value, so alternate hex letter case or
base64 spellings of the same value remove one point. A hex point never removes a
base64 point, and a string point never removes a URI point.

The reference binary enumeration maps `Fin n → Fin 256` to lists of `UInt8`.
The bijection yields the power formula; production evaluation must use that
formula, never enumerate the `256^n` lists. URI counts reuse the already proved
full-Unicode XML-character count. `binary_tail_encard` and `uri_tail_encard`
shift repeated-zero-octet and repeated-`a` witnesses past any input bound and
remove an arbitrary finite excluded set. There are no closure, finite-alphabet
coverage, or nonemptiness assumptions supplied by a caller.

For production integration, extend the existing length atom's domain or add
URI/binary length atoms using the same `lengthBound`, `lengthCells`, and tail
comparison theorem. Extend URI, hex and base64 rest cells with `Option Nat`:
`some n` is exact length and `none` is the tail above every bound. Their kind
membership remains constant; numeric, float, time and refined string partitions
are untouched. Then reprove `cellSpec`, `evalCell_correct`, `ext_iff_drEval`, and
`oracleSpec_owl`, and extend the fast frontend cell hash. No current production
source is changed by the foundation work.

Required controls include each empty binary value having size one, each
one-octet space having size 256, hex/base64 disjointness, decoded-point
deduplication, two-character hex lexical forms counting as one octet,
base64 padding not contributing to length, URI Unicode character counts,
contradictory bounds, and infinite minimum-only tails. Retain the prior 28
string-length native controls.

## Later obligations

PlainLiteral length needs the existing seven finite untagged profiles plus
tagged cells. A tagged cell at any fixed text length is infinite because tags
can vary; even empty text has infinitely many tagged values. This requires an
injective valid lowercase-tag family, not a string-length witness that changes
the text. The existing `langW` family supplies the current map's tag grammar;
the separately documented `langTagOK` approximation still needs full BCP 47
validation before claiming complete standard conformance.

Basic language-range restrictions require exact Boolean cells of tag-prefix
predicates. Do not assume all nonempty cells are infinite: sufficiently many
negative child-prefix constraints can isolate a single tag. A finite trie
combined with the proved language scanner can separate finite accepting paths
from reachable accepting cycles and count the former. This is a concrete
regular-language obligation, unlike the role-language obstruction.

`pat : String → String → Prop` is arbitrary in the current map. It supplies
neither a decision algorithm nor regularity. A concrete XML Schema regex parser,
Unicode character classes, a matcher with proved intended matching semantics,
and exact Boolean-language cardinality procedures are needed before enabling
pattern. An ASCII restriction or an assumed automaton would not discharge this
obligation. `xmlLexical` also remains a documented approximation; these length
counts do not repair XML fragment parsing/canonicalization.

The next ABI extension inherits the existing linear number of length cells in
the largest bound. A large decimal bound can therefore require much more work
than its spelling suggests; no fixed cutoff should become a semantic answer.
