# Grammar reduction through the actual source normalizer

The Lean proof now establishes that every finite pair of context-free grammars has a declared OWL source ontology which passes the current source syntax and normalized role-regularity checks, and whose consistency is exactly disjointness of the two grammar languages. This closes the universal source-normalizer gap recorded in the earlier [reduction report](CFG-REGULARITY-REDUCTION.md). It does not assert that the complete-reasoning publication routes admit every such ontology.

## Exact theorem boundary

`ContextCalculus.SROIQ.CFG.Normalizer.grammar_pair_normalized_regular`, in [CFGNormalizerRegularity.lean](../lean/ContextCalculus/SROIQ/CFGNormalizerRegularity.lean), quantifies over arbitrary finite terminal and nonterminal alphabets, arbitrary finite rule lists for both grammars, and their start symbols. It proves:

```lean
normalizedRegular (Source.declaredOntology
  (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b))) = true
```

There is no restriction to linear grammars, no nonempty-word restriction, no fuel, no finite-model assumption, and no externally supplied symbol table or automaton. Empty productions, unit productions and recursive productions are included. A start symbol requires a nonempty nonterminal alphabet; the terminal alphabet may be empty.

`grammar_pair_source_boundary` combines that theorem with the earlier exact source interpretation. For each fixed datatype map `DM`, the source passes `isSROIQDKB` and `normalizedRegular`, and existence of an OWL model over any nonempty object domain is equivalent to the absence of a word in both original Mathlib grammar languages. The converse model has domain all terminal words; it is not bounded or required to be finite. The datatype map is arbitrary, so this statement also specializes to the production datatype map without changing it.

`normalizedRegular` runs the actual functions `roleOff`, `translateSHOIQD`, `roleCls`, `dosnC`, `dbase`, `objPart` and `Proc.regularB`. It stops before role-language compilation or consistency search. Neither `StrongGeneral.Admitted` nor successful publication follows from this theorem. In particular, the stronger legacy/ranked/strong-order route union is a different predicate.

## Why the symbol allocation does not leave a premise

The proof traces object-role chains through nominal, datatype and ABox preprocessing, then through the actual structural translator. Every resulting chain is either an identity inclusion or the image of a source chain. The translator's well-formed role table supplies a decoder; inverse roles commute with it. Pulling back the already proved colored-grammar strict order establishes the actual final `regularB` result, even when target symbol numbers differ from source numbers.

The reverse membership lemmas prove that every source property is interned and its actual `roleOfT` lookup succeeds. Identity inclusions retained by `roleOff` cover properties whose original chains were temporarily removed. Consequently, the final theorem discharges both source translation and extracted-role lookup rather than assuming either succeeded.

The new proof slice has eight modules and 17 printed capstone axiom audits. All audits contain only `propext`, `Classical.choice` and `Quot.sound`. These are direct Lean compilation results against the recorded dependency cache; this receipt is not a new production-gate or release certification result.

## Consequence and limits of the reduction

The constructors give a finite effective reduction at the level of Lean source syntax. Combined with classical undecidability of intersection emptiness for two context-free grammars, a total computable sound and complete consistency procedure covering this entire structural source boundary would decide an undecidable problem. A primary proof of the grammar result appears in [Hesselink, section 4](https://wimhesselink.nl/pub/whh513.pdf). The external undecidability result and the computability composition are not formalized in this Lean slice. No theorem here says that an arbitrary Boolean function cannot select the answer: a noncomputable selector is a different claim.

This concerns the exact current weak regularity predicate. It does not refute decidability of standard SROIQ or claim equivalence of the current predicate to its standard restriction. The distinction between the literal printed [OWL 2 restriction](https://www.w3.org/TR/owl2-syntax/#The_Restrictions_on_the_Axiom_Closure) and the original SROIQ ordered hierarchy is documented with primary sources in the earlier report.

## Text and Rust remain separate boundaries

The universal result begins with an OWL abstract syntax tree, not Functional Syntax bytes. Inspection found no existing generic OWL-tree serializer with a proved parser round trip. The Rust `serialize_node` in `engine/src/frontend/parse.rs` serializes parsed S-expression nodes for datatype/rule keys; it is not an inverse theorem for the OWL source constructor. The Lean parser and its existing tests likewise do not provide that universal bridge.

The Rust role checker in `engine/src/frontend/conformance/roles.rs` generates strict chain edges and excludes reverse ordinary-hierarchy paths. The colored construction is compatible with that algorithm by inspection: strict edges end at high-role copies, while ordinary hierarchy edges from those copies reach only the corresponding same-color low copy; production operands use the opposite color. This inspection is not a universal Rust-to-Lean refinement proof or a proof of every other Rust conformance check.

The parent task separately owns six exact textual fixtures and their Rust parser/conformance runs under `lean/testdata/cfg-source`. Successful finite controls, and even kernel proofs that those six strings parse to the exact source trees, do not replace a universal serializer/parser theorem. Those controls are intentionally not included as universal claims or as dependency evidence in this receipt.

A reusable next bridge would define a small serializer for just the constructors emitted by `Source.declaredOntology`, prove fresh-IRI and list serialization lemmas, and prove parsing that serializer returns the source tree. It need not cover arbitrary OWL syntax. A separate refinement argument is still needed to turn Rust conformance inspection into a universal implementation theorem. Neither bridge is needed for the current unrestricted Lean-AST structural-boundary theorem.

## Evidence

The [receipt](../results/goal-audit/cfg-source-normalization/receipt.json) binds all eight new sources, their compiler logs and private object artifacts, the prior reduction receipt, the toolchain and package manifest, and the project import-source closure captured when the receipt was written. The verifier checks the frozen source/log evidence by default; `--artifacts` additionally checks private compiled objects, and `--dependencies` checks that the captured import sources are still current. Capturing their hashes is not an assertion that every dependency was rebuilt in this direct compilation.

```sh
python3 results/goal-audit/cfg-source-normalization/verify.py --artifacts --dependencies
```

No production entry point, root import, certification gate or release reference was changed by this slice.

Dependency capture correction: the original late source walk raced subsequent URI/binary edits. Its full receipt is retained as `dependency-capture-attempt1.json`. The corrected 343-source closure uses the committed pre-edit sources and frozen CFG modules, and matches the production source snapshot built before the capstone compilation. This correction does not claim a new dependency rebuild.
