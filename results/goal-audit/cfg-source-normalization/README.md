# Universal grammar source-normalization proof

The receipt records eight directly compiled Lean modules and 17 capstone axiom audits. The capstone proves that every finite grammar pair maps to an OWL source tree passing the actual source normalization and role-regularity check; a combined theorem gives exact arbitrary-domain OWL consistency iff the two original grammar languages are disjoint.

See [the scope report](../../../docs/CFG-SOURCE-NORMALIZATION.md) for hypotheses, model quantification, primary references, and the remaining text-parser/Rust boundary.

```sh
python3 results/goal-audit/cfg-source-normalization/verify.py --artifacts --dependencies
```

The optional artifact check needs the original private compiler cache. The optional dependency check verifies the captured project-source import closure; it does not claim every cached dependency was rebuilt. The copied original compiler helper documents the actual invocation and historical absolute cache paths, and is not a portable rebuild launcher.

No production registration, publication completeness, new full gate run, or internal computability/undecidability theorem is claimed. The original reduction receipt remains unchanged; this new receipt closes its formerly open universal source-normalizer obligation.
