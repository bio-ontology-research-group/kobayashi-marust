# Fresh-individual top extraction

Three new leaf modules prove the original-source OWL/key/DL-safe-rule equivalence between a fresh individual's class assertion and universal class inclusion. Both Boolean polarities, exact-text query acceptance and the accepted whole-classification signature are covered. See [the scope report](../../../docs/FRESH-INDIVIDUAL-TOP.md).

```sh
python3 results/goal-audit/fresh-individual-top/verify.py --artifacts
```

The verifier checks the new sources, logs, 17 axiom audits, eight evaluated guards and historical project dependency sources at `fd676bb5`. The optional artifact check verifies the three privately compiled outputs. Dependency artifact hashes are recorded for provenance but are not assumed to remain available after later builds. The copied compiler helper records the original invocation and absolute cache paths; it is not a portable build launcher.

The parent completed the dependency snapshot's 12,826-job build and 73,361-declaration audit before this slice. These new private compiles do not claim another production-gate run. No Java or native publication behavior changed in this proof slice.
