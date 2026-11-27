# Finite-model certificate milestone

The production finite-cover SAT search now exports candidate interpretations,
and an independent native Lean checker evaluates them against the original OWL
source. This milestone proves and tests accepted consistency and negative-query
witnesses. It does not certify positive entailments, UNSAT, or full classification.

Implementation source: `eaa414b07f750239062e9e7531e20c93f4d63ba0`.
The changes are split into the finite-model implementation commit `53a200a8`
and the subsequent root/gate registration. The receipt includes source hashes,
native binary hashes, and hashes of the recorded evidence.

## Results

- The current-source Lean build passed, reporting 1,364 jobs. Nineteen
  finite-cover/model theorem audits use only `propext`, `Classical.choice`,
  and `Quot.sound`.
- The Rust development build passed; 13 finite-cover regression tests and
  nine prefix-canonicalization tests passed.
- The native integration suite passed 72 checks, including 14 SAT-produced
  models. It exercises merged and distinct individuals, Boolean expressions,
  nominals, cardinalities, inverse roles, chains, object-property axioms,
  source changes, altered queries, missing tables, malformed indices,
  duplicate symbols, and unsupported source constructors.

The suite exposed and the implementation fixed two binding mistakes before
this receipt: abbreviated source names were not expanded in exported tables,
and literal full IRIs `<owl:Thing>` / `<owl:Nothing>` could be mistaken for the
OWL constants. Tests now distinguish those ordinary IRIs, the bare conventional
shorthand, and the actual full OWL namespace IRIs. The formerly false accepted
negative type query is retained as a rejection test.

## Reproduce

From the repository root, using the dependency versions in the Lean manifest:

```sh
python3 results/goal-audit/finite-model-certificates/verify.py
cd lean
LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536 lake build km-owl-finite-model-check \
  ContextCalculus.OWLFrontend.FiniteModelCompleteness \
  ContextCalculus.SROIQ.AutomatonRankedTests ContextCalculus.SROIQ.ChainRanked
cd ..
CARGO_BUILD_JOBS=1 cargo build --manifest-path engine/Cargo.toml --bin km
python3 lean/testdata/finite-model/check.py \
  --km engine/target/debug/km \
  --checker lean/.lake/build/bin/km-owl-finite-model-check \
  --work-dir .work/finite-model-reproduction
```

If `CARGO_TARGET_DIR` is set, use its binary path. Tests cap each process at
3 GiB of address space, one CPU/thread and 45 seconds; Lean's runtime reserves
substantial address space even for small inputs. These are verification limits,
not benchmark settings. Recorded Rust warnings predate this change.

The checker accepts models without requiring a nominal cover. The Rust producer
retains its small-cover eligibility limits. The bounded-completeness theorem
ranges over Boolean interpretations; it does not yet prove exhaustive table
enumeration or refinement of the Rust SAT solver. The source parser and native
compiler remain explicit parts of the executable trust boundary.

The full five release gates are tracked separately. Passing this milestone
does not finish the two requested Lean releases. See
[the scope audit](../../../docs/GOAL-COMPLETION-AUDIT.md) and
[the certificate interface](../../../docs/FINITE-MODEL-CERTIFICATES.md).
