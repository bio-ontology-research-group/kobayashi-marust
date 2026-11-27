# General nominal and ranked queries over rules and object keys

Three new proof modules lift the proved general decisions to the existing
DL-safe rule and object-key encoding. They retain the original rule domain:
individual variables range over the named individuals in the source, not
over names introduced by a query or by the encoding.

`GeneralRuleQueries.lean` provides exact consistency, ordinary named-class
subsumption, atomic/built-in type queries and same/different-individual
queries. It uses the existing class/individual-preserving model extension
and runs the ranked general solver on `rulesOntoK R` before adding the
query counterexample. Named and anonymous individuals remain distinct.

Arbitrary class and role queries need an additional safeguard. Grounding
adds a fresh helper role. A query mentioning precisely that role name would
read encoding facts that are absent from the original source. For example,
with a source named individual `o`, the encoded source asserts the helper
edge from its anchor to `o`; that edge says nothing about an independently
queried original role with the same string.

`RuleReservedRoles.lean` adds declarations for query object-property names
before grounding. These declarations mention no individuals. The module
proves exact equality of the named domains and equality of source models,
including the object-key interpretation. The helper role is then fresh with
respect to every reserved query role. The stronger model-extension theorem
preserves satisfaction of every query axiom over those roles, including
arbitrary class expressions and datatype atoms.

`GeneralRuleTypedQueries.lean` uses this transport for all six typed general
queries: named-class subsumption, arbitrary admitted class assertions,
same/different individuals, and positive/negative object-role assertions.
Inverse roles, Self expressions, fresh names, and anonymous individuals
use the same typed syntax and source semantics as the ordinary query route.
Role declarations are the only additions before grounding; the actual query
counterexample is added afterwards to the encoded source.

The main API is `GeneralRules.typedQuery R q hint : Option Bool`.
`typedQuery_sound` proves that either returned Boolean answers the original
source entailment at `owl2MapP pat`, for every reading of rule built-ins.
`typedQueryAdmittedB` inspects the actual reserved, grounded source and its
actual counterexample without exhaustive model search.
`typedQuery_isSome_iff` identifies this exact admission boundary independently
of hints. `typedQuery_result_iff` proves both positive and negative answers
complete within that executable boundary; it assumes no unproved solver or
fresh-name property.

The new modules directly compile with only the standard Lean axioms. The
28 interpreted controls include helper-role capture, source-domain
preservation, all six query forms, Self, object keys and data-key refusal.
The separate 14-case native harness is described in
`lean/testdata/general-rules/README.md`; its actual run evidence is recorded
separately after the target is built.

The existing rule encoding's supported atom grammar and instance cap remain
admission restrictions. Data-property keys remain unsupported. Ordinary or
ranked role admission, simple-role constraints and supported datatype checks
also remain. The parser, native compiler and supervisor are still trust
boundaries, and this does not certify the production saturation transitions
or claim unrestricted OWL/rule completeness. Existing runtime paths remain
unchanged until separately integrated and checked.
