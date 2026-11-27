# Original-source universal role queries

`FreshRoleQueries` proves that role inclusion `r ⊑ s` is equivalent to the
class assertion `not hasValue(r,b) or hasValue(s,b)` at `a`, provided the two
individual names are distinct and neither occurs in the original source named
domain. It covers ordinary/inverse roles and every fixed datatype map and
built-in interpretation, including source keys and DL-safe rules. The source
is never extended with declarations before rule grounding. Distinct **names**
are required, but their denotations may coincide; no unique-name assumption is
made.

Top/bottom object roles are replaced in this query expression by Thing/Nothing.
Their unsupported syntax is therefore absent from the resulting typed query,
without changing its meaning. The source still has its existing admission
requirements. The exact theorem `checked_inclusion` connects either Boolean
result of the current typed checker to the original role inclusion.

A kernel countermodel proves why the two names cannot be reused: an irreflexive
role has no diagonal edges, yet can have off-diagonal edges. Testing only one
name would wrongly identify it as empty. Four guards check the source named
scope, builtin elimination and ordinary-IRI distinction.

Six standard-axiom capstones compile. Thirteen native controls pass in about
2.2 seconds total with unchanged frozen binaries, covering both Boolean
polarities, inverses, empty roles, inconsistency and all builtin-role cases.
These are small query controls. The separate larger rule/data fixture still
exposes a datatype-reduction memory failure and is not claimed repaired here.

This new leaf proof does not change Java property collection APIs, the public
query parser or production admission. A future collector must additionally
check its complete property universe and every required positive/negative bit,
preserve fresh names and exact original source, and verify directness and
serialization. No full property-hierarchy certification follows from this
reduction alone.
