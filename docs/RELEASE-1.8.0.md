# KM 1.8.0: a Lean completeness proof for SROIQ-regular ontologies

KM 1.8.0 adds a Lean proof that KM's reference decision procedure always
terminates and decides OWL 2 consistency correctly on every ontology whose
property hierarchy is regular in the sense of SROIQ. The release does not
change which answers `km classify` gives; the production engine is not yet
routed through the proved procedure.

## What is proved, and what is not

| Component | Sound | Complete and terminating | Where |
|---|---|---|---|
| Lean reference procedure, consistency (`km-owl-reference`) | Proved, on every input it answers | Proved on SROIQ-regular inputs with simple counting roles and supported datatype facets | `OWLFrontend/HKSCompleteness.lean` |
| Lean reference procedure, entailment queries (subclass, type, data assertion) | Proved | Not yet stated for the SROIQ-regular domain | `OWLFrontend/StrongGeneralFallback.lean` |
| Rust engine (`km classify`, Protégé plugin) | Not proved; answers can be checked by the Lean checkers, and strict mode refuses unchecked answers | Not proved | `engine/` |

"Supported datatype facets" excludes `xsd:pattern` and some others; see
`GOAL-COMPLETION-AUDIT.md`. The Lean procedure reads its input with its own
parser. The parser and the Lean compiler are trusted, not proved.

All theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The role condition, and a gap in the OWL 2 specification

The proof covers role hierarchies that satisfy Definition 2 of Horrocks, Kutz
and Sattler (KR 2006). The W3C OWL 2 text (§11.2) is weaker. Taken literally,
it admits ontologies that encode disjointness of two context-free grammars, so
no always-terminating complete procedure exists for everything it admits. OWL
API and HermiT already apply the SROIQ condition. See
[`OWL2-ROLE-ORDER-GAP.md`](OWL2-ROLE-ORDER-GAP.md) and
[`HKS-ROLE-COMPLETENESS.md`](HKS-ROLE-COMPLETENESS.md).

## Other changes since 1.7.0

- Strict mode refuses answers that no Lean checker accepted, including
  session, model, worker and extended API output.
- The Java/Protégé side checks Boolean queries, data assertions, general
  subclass queries and complete named class hierarchies against the original
  input.
- Lean proofs for string, URI and binary length facets, Unicode pattern
  cell counts, finite nominal covers, rule and object-key query rows,
  original-source query reductions, and the general nominal completeness
  theorem.
- The checker deadline covers inherited pipes and startup retries.

## Not in this release

- Routing `km classify` to the proved procedure, with refusal of inputs
  outside the SROIQ condition.
- Completeness for `xsd:pattern` and other unsupported facets.
- Completeness statements for queries other than consistency.
- Per-answer certification of every Rust output (the separate Lean
  certification release).
