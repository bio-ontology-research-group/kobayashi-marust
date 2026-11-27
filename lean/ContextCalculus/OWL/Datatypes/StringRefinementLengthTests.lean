import ContextCalculus.OWL.Datatypes.StringRefinementLength

/-! Small controls for weighted counting and Unicode boundaries. No Unicode
alphabet or fixed-length string enumeration is evaluated by these tests. -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests

def twoOfSix (a : Fin 6) : Bool := a.val < 2
def parity (s : Fin 2) (b : Bool) : Fin 2 := if b then 1 - s else s
def evenState (s : Fin 2) : Bool := s == 0

theorem class_multiplicities : weight twoOfSix true = 2 ∧ weight twoOfSix false = 4 := by
  decide +kernel

theorem two_letter_even_count : weightedDP (weight twoOfSix) parity evenState 2 0 = 20 := by
  decide +kernel

theorem three_letter_even_count : weightedDP (weight twoOfSix) parity evenState 3 0 = 112 := by
  decide +kernel

theorem full_unicode_roundtrip :
    Char.ofOrdinal 'α'.ordinal = 'α' ∧ Char.ofOrdinal '😀'.ordinal = '😀' := by
  decide +kernel

theorem surrogate_gap :
    (Char.ofOrdinal ⟨0xD7FF, by decide⟩).toNat = 0xD7FF ∧
    (Char.ofOrdinal ⟨0xD800, by decide⟩).toNat = 0xE000 := by
  decide +kernel

end ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Tests.three_letter_even_count
