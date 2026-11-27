# General normalized nominal completeness

Eleven new modules construct a reachable quiescent forest, extract an actual
finite-core realisation and reindex it to the certificate checker's `Fin k`
carrier. The bound depends only on the ontology and finite vocabulary. The
proof requires no C2a restriction, finite semantic domain, supplied fuel,
successful run, support table or unique-name assumption.

The full aggregate build passes (8,896 targets); every printed theorem audit
uses only `propext`, `Classical.choice`, and `Quot.sound`. The compressed full
log, direct extraction logs, source hashes and exact commit are retained here.
A separate audit of all 68,517 loaded project-owned declarations, including
private constants, also passes with only the same three axioms.
This reuses pinned cached dependencies and is not a clean bootstrap.

`consistentN_iff_bounded_realisation` gives both directions under the existing
`IsALCHOIQ` normalized-shape premise. The unrestricted model-to-certificate
direction is `general_nominal_complete`. Neither theorem alone provides the
production executable refinement or removes the separate OWL Self, role and
datatype translation conditions. The old C2a procedure remains intact while
general search and source integration proceed.

See [`MODEL-GUIDED-FOREST-PROOF.md`](../../../docs/MODEL-GUIDED-FOREST-PROOF.md)
for the construction, strict progress argument and extraction details.

```sh
python3 results/goal-audit/general-nominal/verify.py
```
