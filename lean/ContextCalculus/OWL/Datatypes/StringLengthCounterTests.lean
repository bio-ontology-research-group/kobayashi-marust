import ContextCalculus.OWL.Datatypes.StringLengthCells

/-! Small executable controls, including Unicode cardinalities and interpreted
literal deduplication. No reference string enumeration is evaluated. -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests

theorem token_counts :
    tokenCount 0 = 1 ∧ tokenCount 1 = 1112029 ∧
    tokenCount 2 = 1112029 ^ 2 ∧ tokenCount 3 = 1112029 ^ 3 + 1112029 ^ 2 := by
  decide +kernel

theorem language_counts :
    languageCount 0 = 0 ∧ languageCount 1 = 52 ∧ languageCount 2 = 52 ^ 2 ∧
    languageCount 3 = 52 ^ 3 + 52 * 62 := by
  decide +kernel

theorem partition_length_two :
    ((List.finRange 7).map fun level => profileCount level 2).sum = 1112033 ^ 2 := by
  decide +kernel

theorem duplicate_literal_points :
    fixedSize [.str "A" none, .str "A" none, .str "B" none, .num 0] 6 1 = 50 := by
  decide +kernel

theorem wrong_cell_literal_points :
    fixedSize [.str "1" none, .str ":" none, .str "a-a" none] 6 1 = 52 := by
  decide +kernel

theorem empty_string_point :
    fixedSize [.str "" none, .str "" none] 2 0 = 0 := by
  decide +kernel

theorem colon_and_unicode_point :
    fixedSize [.str ":" none, .str "α" none] 4 1 = 0 ∧
    fixedSize [.str ":" none, .str "α" none] 5 1 = 971452 := by
  decide +kernel

theorem finite_point_removal_tail (points : List Val) (level : Fin 7) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      100 ≤ s.length ∧ v ∉ points}.encard = ⊤ :=
  tail_encard level 100 _ (List.finite_toSet points)

end ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests.partition_length_two
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests.duplicate_literal_points
