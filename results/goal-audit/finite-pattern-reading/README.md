# Finite pattern reading and production-cell refinement receipt

Four new Lean leaves prove correspondence between the finite parser and an independent supported XSD grammar, bind the resulting reading to actual datatype-map facets, and count refinements of existing production string-cell fibers. Unsupported source meanings remain arbitrary; every executable result proves source admission. This is not production pattern admission or full regex support.

Source commit `075b804f` contains the four leaves and scope document. The 50 existing dependency sources match `840aad78` byte for byte; the four new leaves are also archived. `manifest.json` binds all 54 recursive local source hashes, build metadata, 15 standard-axiom capstones, proof replay, and two native runs of the same binary. No compiled artifact is committed.

The first bounded native run passed 24 of 24 controls in 21.56 seconds, at 68,112 KiB RSS, with one CPU, a 3 GiB address limit and a 45-second timeout. The negative-pattern/unbounded-language-tail case took 18.15 seconds: the remaining general product-DFA cost is explicit, not treated as fast production coverage. The replay retains the same limits and checks the executable hash before and after. Controls exercise all seven existing string profiles, actual old length/tail indices, duplicate interpreted literal exclusions, foreign point values, escaped newline, ordinary caret/dollar, empty alternatives, Unicode, contradictory truth bits, and refusals for unsupported negative/later sources, unknown escapes and invalid cell indices.

`generated-wrapper.txt.gz` preserves the actual generated cell-size wrapper and its full generated-file hash. It checks the old cell index before calling the source-bound parsed profile counter.

Run `python3 results/goal-audit/finite-pattern-reading/verify.py --current` to verify current source binding; omit `--current` to check archived/committed sources. `check-proofs.py` recompiles only the four new modules in the private one-CPU cache after checking current hashes. It does not use Lake or write the shared build cache.

For a local native rebuild, use a completed parent cache matching the bound dependencies, copy `FinitePatternReadingRuntime.lean` to `.work/FinitePatternReadingRuntime.lean`, then run `build-native.py` and `run-native.py` from the repository root. These scripts use a separate cache and bounded native process; their workstation paths require adjustment elsewhere. Existing imported source and production modules are not changed.

The later root import is `ContextCalculus.OWL.Datatypes.FinitePatternReadingTests`. [Scope and exact semantic specialization](../../../docs/FINITE-PATTERN-READING.md) records the primary specification links, arbitrary fallback treatment, unchanged old interfaces and outstanding full cell-enumeration/OracleSpec/admission work.
