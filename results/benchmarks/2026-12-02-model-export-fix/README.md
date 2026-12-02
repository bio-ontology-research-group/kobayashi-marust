# KM's model export, checked (2026-12-02)

The wrong-answer proofs (`2026-12-01-wrong-answer-proofs` on branch
`goal/wrong-answer-proofs`) found 53 inputs on which `km classify
--export-model` (KM 1.9.0) wrote a structure that is not a model of the input.
This directory re-runs those 53 inputs and the two minimal tests with the fixed
KM and checks every export independently.

## Result

| outcome | inputs |
|---|---|
| a model with every class separation KM's classification claims | 45 |
| a model, `partial`: some class pairs no finite model found separates (listed in `unseparated_rows`) | 7 |
| export refused (exit 1, `declined` header): no finite model exists | 1 (`w0953_v4`) |

- Every exported model (52 inputs plus both minimal tests) is accepted by the
  Lean finite-model checker `km-owl-finite-model-check`, by an axiom-by-axiom
  evaluation with the OWL API (`scripts/ModelCheck.java`), and by HermiT and
  Openllet, which find the ontology plus the model's full diagram consistent
  (positive and negative class assertions over the signature, all role
  assertions and their negations, all elements different).
- Before the fix, all 55 exports were rejected by both the Lean checker and the
  OWL API evaluation (52 `ht-bridge`, 1 `cb-horn`, 2 minimal tests `ht-bridge`).
- KM's classification is right on all 55 (equal to HermiT's:
  `classification_vs_hermit`); only the exports were wrong.
- `w0953_v4` (functional and inverse-functional `r`, `A ⊑ ∃r.A ⊓ ∃r.C ⊓ ∃r.B`,
  `x ∈ A ⊓ ¬B`): the r-chain from `x` never returns (every element has at most
  one r-predecessor and `x`'s successor is in B, `x` is not), so every model is
  infinite and no finite export exists. KM now refuses instead of printing its
  folded structure.
- The 7 partial exports miss separations that finite models cannot have, e.g.
  `w0736_v1`: with functional `r`, every B element needs an r-predecessor in
  C ⊑ B, so in a finite model B ⊑ C, though B ⋢ C. (That the other 6 are of
  this kind is not proved; the search ran 40 s on each.)
- `w0928_v1`: the default run now takes the `cb-horn` route, which declines
  export (as before for such inputs, exit 0); `results.tsv` has the default run
  and the `--route ht_bridge` run (a partial model, 3 pairs).

## Causes

- `ht-bridge` builds its export from the consistency completion graph,
  per-class probe graphs and unfoldings of Konclude's saturation graph. A
  saturation node becomes one element reused as the successor of several
  parents, which breaks functional and inverse-functional roles (29 of the 53
  first failures) and inverse existentials; probe graphs truncated by caching
  are appended without their successors (`export-inverse.ofn`).
- `cb-horn` (`w1147_v2`): an individual with two assertion markers got a new
  element whose copy of the witness's reflexive self-loop pointed to the
  witness, and no RBox closure. Fixed at the cause in `apply_post_hooks`.
- No route checked what it wrote. Now every export is checked against the
  source before it is written (`engine/src/orchestrate/model_check.rs`); a
  failing one is replaced by a SAT-searched finite model with the same class
  separations or refused (docs/MODEL-EXPORT.md, "Checked before publication").

## Cost

`cost.tsv`: the generated benchmark inputs (25 to 25,000 axioms), export run
before and after. Where the check reads the export (10 inputs), it took
0.4 ms to 1.1 s, median 5 % of the run, at most 31 % (150 ms of 0.48 s,
`el-2500-1`). 10 exports have blocked nodes and are not checked (`"checked":
false`); 4 are declined by their route, 4 inputs are inconsistent.
`sroiq-25-2`'s `ht-bridge` export failed the check and was replaced by a
16-element model. The Lean checker takes about 66 ms per small export
(process start of a 119 MB binary) and reads at most 64 elements without data
values, so KM does not call it at run time.

## Files

- `cases/`: the 53 inputs (`wNNNN_vK.ofn` is variant K of witness wNNNN, J
  without axiom K plus the witness assertions), `list.txt` the original Lean
  verdicts. The minimal tests are
  `engine/tests/fixtures/export_model_is_a_model/export-*.ofn`.
- `results.tsv`, `models/`: the final run (KM of this branch) and its exports.
- `scripts/recheck.sh`: reruns everything
  (`KM=… LEAN=…/lean/.lake/build/bin TOOLS_JAR=…/tools.jar OUT=… bash recheck.sh`);
  `to_finite.py` (the proofs' converter, also accepting `partial`),
  `ModelCheck.java`, `ClassCompare.java`, `cost.sh`.
