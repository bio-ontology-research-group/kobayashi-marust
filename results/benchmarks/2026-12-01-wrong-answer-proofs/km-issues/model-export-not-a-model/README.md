# KM's model export is sometimes not a model

Found while checking the wrong-answer proofs: `km classify --export-model` (route
`ht-bridge`) writes interpretations that the Lean finite-model checker
(`km-owl-finite-model-check`) rejects, on inputs that are consistent. KM's
classification answers on these inputs are right (HermiT, Openllet, JFact,
Konclude master and KM agree); only the exported model is wrong. The export
claims `"status":"ok","witness_exact":true`.

- `export-inverse.ofn` (one class axiom plus two assertions): the export has a
  second element in `D` whose `src`-successor in `F` has no `tgt`-predecessor in
  `P`, which `D ≡ V ⊓ ∃dev.∃src.(F ⊓ ∃tgt⁻.P)` requires. The part of the export
  connected to the individual `x` is a model (the checker accepts it); the extra
  per-class witness elements are not.
- `export-self-inverse-functional.ofn` (inverse-functional `r`, `A ⊑ ∃r.Self`,
  `C ⊑ ∃r⁻.A ⊓ ∃r⁻.B`): the `C` elements of the export have no `r`-predecessor.
  Here the part connected to `x` is rejected too. A model exists (domain {a, c}:
  a ∈ A ⊓ B, c ∈ C, r = {(a,a), (a,c)}, s = {(a,a), (a,c)}; `hand-model-self-inverse-functional.json`,
  accepted by the Lean checker).

Run `bash check.sh KM LEAN_BIN_DIR` (exit 1 while the bug is present). In the
proofs, 53 of 4,656 minimality checks hit this (the variant is still shown
consistent by the reasoners; only the Lean model check is missing there).

Side note: the export writes prefixed names (`:D`) when the input uses a
`Prefix` declaration, although docs/MODEL-EXPORT.md says full IRIs; the
checker then cannot match the names. The witness files of the proofs use full
IRIs, so they are not affected.
