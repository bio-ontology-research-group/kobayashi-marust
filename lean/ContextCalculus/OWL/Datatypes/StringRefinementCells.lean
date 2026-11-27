import ContextCalculus.OWL.Datatypes.StringRefinement
import Mathlib.Data.Set.Card

/-! # Exact cardinalities for Boolean cells of refined strings

Every Boolean combination of the six existing refined-string membership tests
is a union of the seven proved profiles. Each profile is infinite, even after
excluding any finite set of literal points. The executable cardinality computes
all seven masks; it requires neither supplied witnesses nor a coverage premise.

This covers untagged XML-valid strings and datatype membership only. It does not
cover length, pattern, or language-range facets. The production cell oracle
uses the same partition through Cells, CellsSpec, and CellsEval.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement

def witnessVal (level : Fin 7) (n : Nat) : Val :=
  .str (String.ofList (witness level n)) none

theorem witnessVal_injective (level : Fin 7) : Function.Injective (witnessVal level) := by
  intro n m h
  apply witness_injective level
  exact String.ofList_injective (by simpa [witnessVal] using h)

/-- A Boolean selection of membership profiles, excluding the literal points. -/
def selected (excluded : Set Val) (accept : (Fin 6 → Bool) → Bool) : Set Val :=
  {v | ∃ s, v = .str s none ∧ xmlString s = true ∧
    accept (signature s.toList) = true ∧ v ∉ excluded}

/-- Finite, executable test for a nonempty Boolean membership cell. -/
def inhabitedB (accept : (Fin 6 → Bool) → Bool) : Bool :=
  (List.finRange 7).any fun level => accept (mask level)

theorem inhabitedB_iff (accept : (Fin 6 → Bool) → Bool) :
    inhabitedB accept = true ↔ ∃ level, accept (mask level) = true := by
  simp [inhabitedB, List.any_eq_true]

/-- The exact cardinality of the non-point part: zero or infinite. -/
def selectedSize (accept : (Fin 6 → Bool) → Bool) : ENat :=
  if inhabitedB accept then ⊤ else 0

theorem selected_infinite {excluded : Set Val} (hfinite : excluded.Finite)
    {accept : (Fin 6 → Bool) → Bool} {level : Fin 7}
    (haccept : accept (mask level) = true) : (selected excluded accept).Infinite := by
  refine ((Set.infinite_range_of_injective (witnessVal_injective level)).diff hfinite).mono ?_
  rintro v ⟨⟨n, rfl⟩, hnot⟩
  refine ⟨String.ofList (witness level n), rfl, witness_xml level n, ?_, hnot⟩
  simpa only [String.toList_ofList, signature_profile, witness_profile] using haccept

theorem selected_empty {excluded : Set Val} {accept : (Fin 6 → Bool) → Bool}
    (h : inhabitedB accept = false) : selected excluded accept = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro v ⟨s, rfl, _, hs, _⟩
  have ht : inhabitedB accept = true := inhabitedB_iff accept |>.2
    ⟨profile s.toList, by rwa [signature_profile] at hs⟩
  rw [h] at ht
  contradiction

/-- Unconditional coverage and exact size, with only finiteness of removed points. -/
theorem selected_encard {excluded : Set Val} (hfinite : excluded.Finite)
    (accept : (Fin 6 → Bool) → Bool) :
    (selected excluded accept).encard = selectedSize accept := by
  unfold selectedSize
  split_ifs with h
  · obtain ⟨level, haccept⟩ := (inhabitedB_iff accept).1 h
    exact Set.encard_eq_top_iff.2 (selected_infinite hfinite haccept)
  · have hf : inhabitedB accept = false := Bool.eq_false_iff.2 h
    rw [selected_empty hf]
    simp

/-- The finite-point premise is discharged for an actual finite list of literals. -/
theorem selected_list_encard (points : List Val) (accept : (Fin 6 → Bool) → Bool) :
    (selected {v | v ∈ points} accept).encard = selectedSize accept :=
  selected_encard (List.finite_toSet points) accept

/-- Exact full Boolean-membership fibers, including all impossible masks. -/
theorem fiber_encard (points : List Val) (pattern : Fin 6 → Bool) :
    (selected {v | v ∈ points} (fun actual => decide (actual = pattern))).encard =
      if ∃ level, mask level = pattern then ⊤ else 0 := by
  rw [selected_list_encard]
  simp only [selectedSize, inhabitedB, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq]

end ContextCalculus.OWL.Datatypes.StringRefinement

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.selected_encard
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.selected_list_encard
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.fiber_encard
