import ContextCalculus.OWL.Datatypes.FiniteDFABoolean
import ContextCalculus.OWL.Datatypes.FinitePatternWeighted
import ContextCalculus.OWL.Datatypes.StringLengthCells

/-! Cardinalities are transported to actual untagged datatype values. Exclusions
are interpreted values, not lexical spellings; tagged and nonstring values cannot
remove an untagged string. The finite exclusion list is deduplicated. -/
namespace ContextCalculus.OWL.Datatypes.FiniteDFA.Machine
open StringRefinement.Length XSDPattern
variable {C : Type} [Fintype C] [DecidableEq C]

def stringTest (M : Machine C) (classify : Char → C) (s : String) : Bool :=
  M.test (s.toList.map classify)

def valueSize (M : Machine C) (alphabet : List C) (classify : Char → C) (weights : C → Nat)
    (points : List (ValOf ℚ)) : Option Nat :=
  M.sizeWithout alphabet (fun u : Unicode => classify (Char.ofOrdinal u)) weights
    ((stringPoints points).map stringWord)

def valueCell (M : Machine C) (classify : Char → C) (points : List (ValOf ℚ)) : Set Val :=
  {v | ∃ s, v = .str s none ∧ M.stringTest classify s = true ∧
    ¬ ∃ point ∈ points, toVal point = v}

theorem valueSize_correct (M : Machine C) (alphabet : List C)
    (complete : ∀ c, c ∈ alphabet) (classify : Char → C) (weights : C → Nat)
    (hw : weights = weight (fun u : Unicode => classify (Char.ofOrdinal u)))
    (points : List (ValOf ℚ)) :
    (M.valueCell classify points).encard =
      (M.valueSize alphabet classify weights points).elim ⊤ (fun n => (n : ENat)) := by
  let words : Set (List Unicode) := {w | M.test (w.map fun u => classify (Char.ofOrdinal u)) = true ∧
    w ∉ (stringPoints points).map stringWord}
  let encode := fun w : List Unicode => (ValOf.str (wordString w) none : Val)
  have hi : Function.Injective encode := by
    intro u v h
    have hs : wordString u = wordString v := by simpa [encode] using h
    exact wordString_injective hs
  have he : M.valueCell classify points = encode '' words := by
    ext v
    constructor
    · rintro ⟨s,rfl,hs,hn⟩
      refine ⟨stringWord s,⟨?_,?_⟩,by simp [encode]⟩
      · simpa [stringWord,List.map_map,Function.comp_def,stringTest] using hs
      · intro hm
        obtain ⟨t,ht,he⟩ := List.mem_map.1 hm
        have ht' : t = s := by simpa using congrArg wordString he
        exact hn ((mem_stringPoints points s).1 (ht' ▸ ht))
    · rintro ⟨w,⟨hw,hn⟩,rfl⟩
      refine ⟨wordString w,rfl,?_,?_⟩
      · simpa [stringTest,wordString,List.map_map,Function.comp_def] using hw
      · intro hp
        exact hn (List.mem_map.2 ⟨wordString w,(mem_stringPoints points _).2 hp,by simp⟩)
  rw [he,hi.encard_image]
  exact M.sizeWithout_correct alphabet complete _ weights hw _

end ContextCalculus.OWL.Datatypes.FiniteDFA.Machine
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.valueSize_correct
