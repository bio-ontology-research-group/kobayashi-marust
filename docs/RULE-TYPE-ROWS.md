# Type decisions for rules and object keys

The `sroiq-c2a` reference route accepts `--type CLASS INDIVIDUAL` on
ontologies containing DL-safe rules or supported object-property keys. A
successful answer uses the existing `owl-type-v1` JSON format. Both Boolean
answers are tied to the original source ontology by `owlRulesType_sound`.

The query uses the original source's named-individual domain. Rules and keys
are encoded first; the negated class assertion is added afterwards. A fresh
individual mentioned only in a query does not become a DL-safe grounding
individual. `--check` and `--print-index` inspect that same query extension.

`RuleQueryTransport.lean` strengthens consistency preservation to model
extension: every source model extends to an encoding model with unchanged
class and individual interpretations. Together with model restriction, this
proves exact preservation of type queries. The semantic theorem reads class
IRIs through `clsOf`, including the actual OWL meanings of Thing and Nothing.
The `sroiq-c2a` CLI accepts explicit Thing type requests through this
transport, including on ordinary sources without rules or keys. Older routes
retain their existing refusal of those requests.

This does not prove that every query receives an answer. The existing C2a
procedure and grounding grammar retain their limitations, including refusal
of data keys. It does not certify the default Rust publication path.
