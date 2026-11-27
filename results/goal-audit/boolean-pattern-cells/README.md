# Boolean finite-pattern cells: private proof/native receipt

The five new modules prove executable exact cardinality for positive/negative finite-pattern membership cells of untagged XML strings, with syntax-derived length facets and interpreted-value exclusions. This remains an unimported foundation: no production pattern acceptance or full-XSD semantics claim.

The complete source slice is committed as `1dc793a5`. The 27 existing Lean dependencies match commit `fd676bb5` byte for byte; the five new leaves are frozen in `new-sources.tar.gz`. `manifest.json` binds all 32 source files, build metadata, 12 standard-axiom capstones, and both native runs. The bounded native executable passed 18 of 18 controls twice with a 3 GiB address-space limit. The first run took 0.717 seconds and peaked at 61,152 KiB RSS. No binary is included. `generated-sharing.txt.gz` shows the transition table and acceptance array allocated before their lookup closures, with the complete generated-C hash.

Run `python3 results/goal-audit/boolean-pattern-cells/verify.py --current` from the repository to check the current source, or omit `--current` to verify historical source binding. `check-proofs.py` recompiles only the five leaf modules in the private cache on one CPU; it does not use Lake or write the shared build cache.

For a local native rebuild, first verify current sources and use the matching completed parent cache. Copy `BooleanPatternRuntime.lean` to `.work/BooleanPatternRuntime.lean`, then run `build-native.py` and `run-native.py` from the repository root. The builder recompiles the five modules in a separate private cache and links frozen parent dependencies; it does not rebuild or alter production modules. Paths identify the local workstation cache and need adjustment elsewhere.

[Scope, theorem and cost](../../../docs/BOOLEAN-PATTERN-CELLS.md): product-state growth, other string kinds, full regex syntax and the production semantic-map bridge remain explicit obligations. The root import for later registration is `ContextCalculus.OWL.Datatypes.FinitePatternMembershipTests`; `manifest.json` lists the exact 12 capstones.
