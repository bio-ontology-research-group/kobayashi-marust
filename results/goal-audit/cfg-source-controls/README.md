# CFG textual source controls

All six declared Functional Syntax fixtures pass the Rust frontend's ordinary input-conformance path, with no trusted-rewrite or lenient flag. They cover overlapping and disjoint languages, epsilon and unit productions, nonlinear recursion, an empty terminal alphabet, and empty mutually recursive languages. Normalized clause outputs are retained; no saturation or consistency result is claimed from this frontend test.

`lean/testdata/cfg-source/EvaluatedTextControls.lean` evaluates twelve controls: the parsed AST representation matches the corresponding exact `Source.declaredOntology` reduction, and the actual source normalizer reports regularity. This is finite evaluated evidence, not a universal serializer/parser theorem. The separately attempted kernel equality proofs are not counted here.

The universal structural admission and semantic reduction are established separately in `cfg-source-normalization` and `cfg-regularity-reduction`. These controls help connect that mathematical encoding to actual textual inputs without overstating Rust refinement.
