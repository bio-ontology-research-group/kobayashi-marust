import ContextCalculus.OWL.Datatypes.StringRefinementCells

/-! Kernel-evaluated boundary controls and exact-cardinality regressions. -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Tests

theorem seven_examples :
    (["\t", " ", "", "1", ":", "_", "a"].map fun s => profile s.toList) =
      [0, 1, 2, 3, 4, 5, 6] := by decide +kernel

theorem witness_controls :
    (List.finRange 7).all (fun level => [0, 1, 17].all fun n =>
      profile (witness level n) == level) = true := by decide +kernel

theorem lexical_boundaries :
    (["a b", "a  b", " a", "a\tb", "1a", "a:b", "α", "a--b", "a-123"].map
      fun s => profile s.toList) = [2, 1, 1, 0, 3, 4, 5, 5, 6] := by decide +kernel

theorem normalized_not_token_infinite :
    selectedSize (fun m => m 0 && !(m 1)) = ⊤ := by decide +kernel

theorem ncname_without_name_impossible :
    selectedSize (fun m => m 4 && !(m 3)) = 0 := by decide +kernel

theorem name_without_language_infinite :
    selectedSize (fun m => m 3 && !(m 5)) = ⊤ := by decide +kernel

theorem every_cell_survives_literal_removal (points : List Val) (level : Fin 7) :
    (selected {v | v ∈ points} (fun m => decide (m = mask level))).encard = ⊤ := by
  rw [fiber_encard]
  simp

theorem impossible_fiber (points : List Val) :
    (selected {v | v ∈ points} (fun m => decide (m = fun i => i == 5))).encard = 0 := by
  rw [fiber_encard]
  have h : ¬ ∃ level, mask level = fun i => i == 5 := by decide +kernel
  simp [h]

end ContextCalculus.OWL.Datatypes.StringRefinement.Tests

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Tests.witness_controls
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Tests.every_cell_survives_literal_removal
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Tests.impossible_fiber
