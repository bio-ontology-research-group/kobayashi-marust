import ContextCalculus.CBAlg.SameNom

/-!
# Non-vacuity of `SameNom`

* `nv_collapsed`: `SameIndividual(a, b)` with `DifferentIndividuals(a, b)`:
  the representative map collapses the pair and the source is inconsistent.
* `nv_repN`, `nv_not_repOK`, `nv_merged_entails`: `SameIndividual(o₀, o₁)`
  for two nominal individuals with `{o₀} ⊑ B`: the map `o₁ ↦ o₀` satisfies
  `RepN` but not `ComposedI.RepOK` (which needs every nominal to be its own
  representative), and through `fentailsN_iff` the source entails
  `{o₁} ⊑ B`.
* `nv_singleton`: `⊤ ⊑ A`, `A ⊑ {o}` and `A(a)`: the Horn closure forces
  `A`, every model has the one element `o`, so `a = o` in every model and
  adding `SameIndividual(a, o)` changes no answer.
-/

namespace ContextCalculus.CBAlg.NVSameNom

open ContextCalculus.CBAlg Front FrontABox FrontQG FrontSRIQG AboxSep NomNeg Composed ComposedI
  SameNom

/-! ## A collapsed pair -/

abbrev sD : SrcI (Fin 1) (Fin 1) (Fin 2) :=
  ⟨⟨[], [], ⟨[], []⟩, ⟨[], []⟩, [], [], [(0, 1)]⟩, [(0, 1)]⟩

theorem clsD : ∀ x : Fin 2, Relation.ReflTransGen (SameP sD.sames) x ((fun _ => 0) x) := by
  intro x
  fin_cases x
  · exact .refl
  · exact .single (Or.inr (by simp))

theorem nv_collapsed : ¬ FConsistentI (fun _ : Fin 2 => (0 : Fin 1)) sD :=
  collapsed_diff_inconsistent clsD (a := 0) (b := 1) (by simp) rfl

/-! ## Two nominal individuals in one class -/

/-- Names: `0 = {o₀}`, `1 = {o₁}`, `2 = B`; axiom `{o₀} ⊑ B`. -/
abbrev sN : SrcI (Fin 3) (Fin 1) (Fin 2) :=
  ⟨⟨[.sub (.atom 0) (.atom 2)], [], ⟨[], []⟩, ⟨[], []⟩, [0, 1], [], []⟩, [(0, 1)]⟩

abbrev nomN : Fin 2 → Fin 3 := fun i => ⟨i.val, by omega⟩

abbrev ρN : Fin 2 → Fin 2 := fun _ => 0

theorem nv_repN : RepN ρN sN where
  same _ _ := rfl
  cls x := by
    fin_cases x
    · exact .refl
    · exact .single (Or.inr (by simp))
  idem _ := rfl
  nomRep _ _ := by simp

theorem nv_not_repOK : ¬ RepOK ρN sN := fun h => absurd (h.fixS 1 (by simp)) (by decide)

/-- **`{o₁} ⊑ B` follows through the merged nominal.** -/
theorem nv_merged_entails : FEntailsI nomN sN 1 2 := by
  rw [fentailsN_iff nv_repN]
  intro D I ind hm d h1
  have hO := hm.1.1.1.1
  have h10 : ∀ d, gext I (.atom 1) d → gext I (.atom 0) d :=
    hO (.sub (.atom 1) (.atom 0)) (by simp [renN, eqAx])
  have h02 : ∀ d, gext I (.atom 0) d → gext I (.atom 2) d :=
    hO (.sub (.atom 0) (.atom 2)) (by simp [renN])
  exact h02 d (h10 d h1)

/-! ## A forced one-element domain -/

/-- Names: `0 = A`, `1 = {o}`; `⊤ ⊑ A`, `A ⊑ {o}`, `A(a)` (`o = 0`, `a = 1`). -/
abbrev sF : SrcI (Fin 2) (Fin 1) (Fin 2) :=
  ⟨⟨[.sub .top (.atom 0), .sub (.atom 0) (.atom 1)], [], ⟨[], []⟩, ⟨[(.atom 0, 1)], []⟩, [0], [],
    []⟩, []⟩

abbrev nomF : Fin 2 → Fin 2 := fun _ => 1

theorem hornF : HornValid nomF sF [([], 0)] := by
  intro p hp D I ind hm d _
  simp only [List.mem_singleton] at hp
  subst hp
  exact hm.1.1.1.1.1 (.sub .top (.atom 0)) (by simp) d trivial

theorem mergeF : MergeValid nomF sF [0] 0 := by
  intro D I ind hm d hb
  have h0 : I.conc 0 d := hb 0 (by simp)
  have h1 : I.conc 1 d := hm.1.1.1.1.1 (.sub (.atom 0) (.atom 1)) (by simp) d h0
  exact (hm.1.2.1 0 (by simp) d).1 h1

theorem forcedF : ∀ c ∈ [(0 : Fin 2)], Forced [([], (0 : Fin 2))] c := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact .step [] 0 (by simp) (by simp)

/-- **Every model identifies `a` with `o`, and the engine's added pair
changes no answer.** -/
theorem nv_singleton :
    (∀ (D : Type) (I : DInterp (Fin 2) (Fin 1) D) (ind : Fin 2 → D), FModelI nomF I ind sF →
      ind 1 = ind 0) ∧
    (FConsistentI nomF (addSames sF [1] 0) ↔ FConsistentI nomF sF) :=
  ⟨fun _ _ _ hm => forced_singleton hornF mergeF forcedF hm _,
    singleton_consistent_iff hornF mergeF forcedF [1]⟩

end ContextCalculus.CBAlg.NVSameNom
