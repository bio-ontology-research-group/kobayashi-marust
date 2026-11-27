# Semantic reductions for additional Boolean queries

Positive and negative data-property assertions can be checked as class
assertions of `DataHasValue` and its complement. Arbitrary subclass queries
can be checked as membership in `not C or D` for a fresh named individual.
Seven Lean capstones establish these equivalences and connect existing typed
query acceptance to both Boolean answer polarities. They quantify over every
fixed datatype map and built-in interpretation, including source keys and
DL-safe rules. No source axiom or named grounding domain is changed.

For subclass queries, the chosen individual must occur neither in the original
source's named domain nor in either query class expression. It must not be
declared in the source before rule grounding. Query individuals retain their
named/anonymous distinctions. Data literals are interpreted through the map,
so lexical aliases are not compared as raw strings. A missing positive data
assertion does not establish a negative data assertion.

The existing native typed checker accepts 12 controls covering literal aliases,
positive and negative open-world answers, anonymous individuals, and compound
and builtin-class subsumption reductions. Three additional probes involving
top/bottom **data properties** are correctly refused by the existing admission
boundary. Their initial unmet acceptance expectations are retained alongside
the subsequent explicit-refusal checks; they are not counted as answers.

The proof module `OWLFrontend.QueryReductions` is registered in the root and axiom gate. This slice changes
no parser, Java API or production admission rule. Java can use these reductions
once its exact serialization, freshness, final checking and refusal paths are
integrated and tested. The native query document still contains the canonical
class assertion, not the original data/subclass axiom; the semantic equivalence
is the bridge between the two. There is no claim of universal source-syntax
refinement or full query completeness.

Evidence: `results/goal-audit/query-reductions/`; run its `verify.py` with
`--artifacts` while the private compiled output and native snapshots remain.
