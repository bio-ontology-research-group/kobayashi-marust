import ContextCalculus.OWL.Datatypes.FinitePatternSyntax

/-! Exact cardinality bridge for actual Unicode strings and duplicate excluded
strings. This is a reference specification: enumerating all Unicode words and
all powerset states is not an intended production counting implementation. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern

noncomputable section

local instance : Finite Char := Finite.of_surjective Char.ofOrdinal
  (fun c => ⟨c.ordinal, Char.ofOrdinal_ordinal⟩)

-- Keep the reference enumeration erased from executable parser/matcher imports.
local instance : Fintype Char := Fintype.ofFinite Char


def stringLanguage (bs : Finset Branch) : Set String :=
  {s | ∃ p ∈ bs, branchMatches p s.toList}


def referenceSizeWithout (bs : Finset Branch) (excluded : List String) : Option Nat :=
  FiniteDFA.languageSizeWithout (compile bs) (excluded.map String.toList)


theorem stringLanguage_eq_image (bs : Finset Branch) (excluded : List String) :
    stringLanguage bs \ {s | s ∈ excluded} =
      String.ofList '' ((compile bs).accepts \ {w | w ∈ excluded.map String.toList}) := by
  ext s
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨s.toList, ⟨(compile_correct bs s.toList).2 hs, ?_⟩, by simp⟩
    intro hw
    obtain ⟨x, hx, he⟩ := List.mem_map.1 hw
    have hxs : x = s := String.toList_injective he
    exact hn (hxs ▸ hx)
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [stringLanguage] using (compile_correct bs w).1 hw
    · intro h
      apply hn
      exact List.mem_map.2 ⟨String.ofList w, h, by simp⟩


theorem referenceSizeWithout_correct (bs : Finset Branch) (excluded : List String) :
    (stringLanguage bs \ {s | s ∈ excluded}).encard =
      (referenceSizeWithout bs excluded).elim ⊤ (fun n => (n : ENat)) := by
  rw [stringLanguage_eq_image, Function.Injective.encard_image (fun _ _ h => String.ofList_injective h)]
  exact FiniteDFA.languageSizeWithout_correct (compile bs) (excluded.map String.toList)

theorem compile_accepts_finite (bs : Finset Branch) : (compile bs).accepts.Finite := by
  apply (List.finite_length_le Char (bs.sup List.length)).subset
  intro w hw
  exact compile_length_le bs w hw

theorem compile_no_productive_cycle (bs : Finset Branch) :
    ¬ FiniteDFA.ProductiveCycle (compile bs) := by
  intro h
  exact (compile_accepts_finite bs).not_infinite (FiniteDFA.productiveCycle_infinite (compile bs) h)

theorem referenceSizeWithout_isSome (bs : Finset Branch) (excluded : List String) :
    (referenceSizeWithout bs excluded).isSome = true := by
  have hn : FiniteDFA.infiniteB (compile bs) ≠ true := fun h =>
    compile_no_productive_cycle bs ((FiniteDFA.infiniteB_correct (compile bs)).1 h)
  simp [referenceSizeWithout, FiniteDFA.languageSizeWithout, FiniteDFA.languageSize, hn]

end
end ContextCalculus.OWL.Datatypes.XSDPattern

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.referenceSizeWithout_correct

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.compile_no_productive_cycle
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.referenceSizeWithout_isSome
