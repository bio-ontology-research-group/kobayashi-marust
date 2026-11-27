import ContextCalculus.OWL.Datatypes.StringProfileCounts

/-! # Exact finite and unbounded string cells after literal removal -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

theorem langW_length (n : Nat) : (langW n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : langW (n + 1) = ['a', '-'] ++ langW n := by
      simp [langW, List.replicate_succ, List.intercalate_cons_cons]
    rw [he, List.length_append, ih]
    simp
    omega

theorem witness_length_lower (level : Fin 7) (n : Nat) : n < (witness level n).length := by
  unfold witness
  split_ifs
  · simp
  · rw [langW_length]
    omega

/-- Every tail is infinite after removing any finite set of actual values. -/
theorem tail_encard (level : Fin 7) (bound : Nat) (excluded : Set Val)
    (hfinite : excluded.Finite) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      bound ≤ s.length ∧ v ∉ excluded}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  let f := fun n => witnessVal level (bound + n)
  have hf : Function.Injective f := by
    intro n m h
    exact Nat.add_left_cancel (witnessVal_injective level h)
  refine ((Set.infinite_range_of_injective hf).diff hfinite).mono ?_
  rintro v ⟨⟨n, rfl⟩, hn⟩
  refine ⟨String.ofList (witness level (bound + n)), rfl,
    witness_xml level _, ?_, ?_, hn⟩
  · simp [witness_profile]
  · have h := witness_length_lower level (bound + n)
    simp only [String.length_ofList]
    omega

def stringPoint : ValOf ℚ → Option String
  | .str s none => some s
  | _ => none

def stringPoints (points : List (ValOf ℚ)) : List String :=
  (points.filterMap stringPoint).dedup

theorem stringPoint_eq (point : ValOf ℚ) (s : String) :
    stringPoint point = some s ↔ toVal point = .str s none := by
  cases point with
  | str t tag => cases tag <;> simp [stringPoint, toVal, ValOf.map]
  | _ => simp [stringPoint, toVal, ValOf.map]

theorem mem_stringPoints (points : List (ValOf ℚ)) (s : String) :
    s ∈ stringPoints points ↔ ∃ point ∈ points, toVal point = .str s none := by
  simp [stringPoints, List.mem_filterMap, stringPoint_eq]

def removedCount (points : List (ValOf ℚ)) (level : Fin 7) (n : Nat) : Nat :=
  ((stringPoints points).toFinset.filter fun s => s.length == n && xmlString s &&
    decide (profile s.toList = level)).card

def fixedSize (points : List (ValOf ℚ)) (level : Fin 7) (n : Nat) : Nat :=
  profileCount level n - removedCount points level n

theorem fixedSize_strings (points : List (ValOf ℚ)) (level : Fin 7) (n : Nat) :
    {s : String | s.length = n ∧ xmlString s = true ∧ profile s.toList = level ∧
      s ∉ stringPoints points}.encard = (fixedSize points level n : ENat) := by
  have he := fixedCell_remove_encard n (fun m => decide (m = mask level)) (stringPoints points)
  simp only [signature_profile, mask_injective.eq_iff, decide_eq_true_eq] at he
  rw [he, fixedCell_remove_card]
  simp only [signature_profile, mask_injective.eq_iff]
  rw [← profileCount_correct]
  rfl

/-- Exact fixed-length cardinality of the actual datatype values, off literals. -/
theorem fixed_encard (points : List (ValOf ℚ)) (level : Fin 7) (n : Nat) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      s.length = n ∧ ¬ ∃ point ∈ points, toVal point = v}.encard =
      (fixedSize points level n : ENat) := by
  let source : Set String := {s | s.length = n ∧ xmlString s = true ∧ profile s.toList = level ∧
    s ∉ stringPoints points}
  have he : {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      s.length = n ∧ ¬ ∃ point ∈ points, toVal point = v} =
      (fun s => ValOf.str s none) '' source := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_image, source, mem_stringPoints]
    constructor
    · rintro ⟨s, rfl, hx, hp, hl, hn⟩
      exact ⟨s, ⟨hl, hx, hp, hn⟩, rfl⟩
    · rintro ⟨s, ⟨hl, hx, hp, hn⟩, rfl⟩
      exact ⟨s, rfl, hx, hp, hl, hn⟩
  rw [he, Function.Injective.encard_image (fun _ _ h => by simpa using h)]
  exact fixedSize_strings points level n

end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.tail_encard
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.fixed_encard
