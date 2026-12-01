import Lake
open Lake DSL

/-
Proofs about the Aeneas translation of `engine/src/elcore.rs`.

`aeneas-lib` is a symlink to the Lean backend of the Aeneas checkout used for
the translation (`backends/lean` at the commit recorded in
docs/EL-RUST-REFINEMENT.md); it brings Mathlib 4.36.0.
-/
require aeneas from "aeneas-lib"

package «elcore-proof» where

/-- The import-free calculus files of the main project, compiled from the
same sources under this toolchain. -/
lean_lib ContextCalculus where
  srcDir := "../lean"
  roots := #[`ContextCalculus.ELCompletion, `ContextCalculus.ELCompletionRefinement,
    `ContextCalculus.ELCompletionRelativeRefinement,
    -- the flat-route models (import closure: these and ELCompletion,
    -- ELTaxonomyEdgeElision, ELFlatNF1, ELAcyclicNF1, OWL.Fragment,
    -- OWL.Semantics), so that the Aeneas-level theorems can be joined to
    -- them by a Lean theorem (FlatCore/Link.lean)
    `ContextCalculus.OWL.Semantics, `ContextCalculus.OWL.Fragment,
    `ContextCalculus.ELTaxonomyEdgeElision, `ContextCalculus.ELFlatNF1,
    `ContextCalculus.ELAcyclicNF1,
    `ContextCalculus.ELFlatDirect, `ContextCalculus.ELSparseHorn,
    `ContextCalculus.ELSparseHornUnion, `ContextCalculus.ELSparseHornABox,
    `ContextCalculus.ELEmptyTaxonomy,
    -- the copy of the common-source recogniser (import closure: Basic,
    -- CheckerTerm, ELCompletion); see docs/EL-RUST-REFINEMENT.md section 12
    `ContextCalculus.ELCommonSourceRecognizerCopy]

@[default_target] lean_lib ELCore where

/-- Proofs about the Aeneas translation of `engine/src/flatcore.rs` (the
flat direct route's graph searches). -/
lean_lib FlatCore where

/-- Proofs about the Aeneas translation of `engine/src/idxcore.rs` (the
per-trigger rule lists of the bare EL route's index). -/
lean_lib IdxCore where

/-- Proofs about the Aeneas translation of `engine/src/nfcore.rs` (the
clause-to-normal-form step of the bare EL route, `to_nf`). Elaborated
without async tasks: on this machine the strict overcommit limit refuses
the threads when other builds run. -/
lean_lib NfCore where
  leanOptions := #[⟨`Elab.async, false⟩]

/-- The joined statement of the bare EL route: `to_nf`'s normal forms, the
index, the seeding, the rule loop and the readout in one theorem. -/
lean_lib Join where
  leanOptions := #[⟨`Elab.async, false⟩]
