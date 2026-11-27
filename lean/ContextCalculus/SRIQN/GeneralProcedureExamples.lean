import ContextCalculus.SRIQN.GeneralProcedure

/-!
# General nominal search regressions

The principal example forces an infinite successor chain from a nominal
with no predecessor. It lies outside C2a, has a model over the naturals,
and has no finite model. The generalized search is proved to accept it
using its exactness theorem, independently of finite-model enumeration.
-/
namespace ContextCalculus.SRIQN.GeneralExamples
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQN.Proc

def empty : Ontology (Fin 0) (Fin 0) := []
def clash : Ontology (Fin 0) (Fin 0) := [.base (.gci [] [])]

def infiniteChain : Ontology (Fin 2) (Fin 1) :=
  [.nom 1, .base (.gci [] [0]), .base (.exRight 0 (.pos 0) 0),
   .base (.atMost 0 1 (.inv 0) 0), .base (.atMost 1 0 (.inv 0) 0)]

def natChain : Interp Nat (Fin 2) (Fin 1) :=
  ⟨fun a x => a = 0 ∨ x = 0, fun _ x y => y = x + 1⟩

theorem infiniteChain_shape : IsALCHOIQ infiniteChain := by
  intro body role h
  simp [basePart, infiniteChain] at h

theorem infiniteChain_not_c2a : ¬ IsC2a infiniteChain := by
  intro hc
  have hex : SRIQ.Clause.exRight 0 (.pos 0) 0 ∈ basePart infiniteChain := by
    simp [basePart, infiniteChain]
  have hu : SRIQ.Clause.atMost 0 1 (.inv 0) 0 ∈ basePart infiniteChain := by
    simp [basePart, infiniteChain]
  have hn : ¬ NomOnly infiniteChain 0 := by
    intro h
    exact h.2 _ hex rfl
  exact hc (0, 1, .pos 0, 0) (SRIQ.mem_lowerL.2 (Or.inl ⟨rfl, hex⟩))
    (by simp [noms, infiniteChain]) hn (0, 1, .inv 0, 0) (SRIQ.mem_upperL.2 hu)
    Relation.ReflTransGen.refl

theorem natChain_models : models natChain infiniteChain := by
  intro cl hcl
  simp only [infiniteChain, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    intro y
    simp [natChain]
  · intro x _
    exact ⟨0, by simp, Or.inl rfl⟩
  · intro x _
    exact ⟨x + 1, rfl, Or.inl rfl⟩
  · intro x _ l hnd hp
    have hs : l.toFinset ⊆ {x - 1} := by
      intro y hy
      have hr := (hp y (List.mem_toFinset.1 hy)).1
      change x = y + 1 at hr
      simp only [Finset.mem_singleton]
      omega
    simpa only [List.toFinset_card_of_nodup hnd, Finset.card_singleton] using Finset.card_le_card hs
  · intro x hx l _ hp
    have hx0 : x = 0 := by simpa [natChain] using hx
    subst x
    cases l with
    | nil => simp
    | cons y ys =>
        have hr := (hp y (by simp)).1
        change 0 = y + 1 at hr
        omega

/-- This accepted ontology cannot be discharged by any finite model. -/
theorem infiniteChain_no_finite_model {D : Type} [Fintype D] (I : Interp D (Fin 2) (Fin 1)) :
    ¬ models I infiniteChain := by
  classical
  intro hI
  have hnom := hI (.nom 1) (by simp [infiniteChain])
  obtain ⟨z, hz⟩ := hnom
  have ha : ∀ x, I.c 0 x := by
    intro x
    obtain ⟨a, ha, hax⟩ := hI (.base (.gci [] [0])) (by simp [infiniteChain]) x (by simp)
    have heq : a = 0 := by simpa using ha
    exact heq ▸ hax
  have he : ∀ x, ∃ y, I.rt (.pos 0) x y := by
    intro x
    obtain ⟨y, hy, _⟩ := hI (.base (.exRight 0 (.pos 0) 0)) (by simp [infiniteChain]) x (ha x)
    exact ⟨y, hy⟩
  let f : D → D := fun x => (he x).choose
  have hf : ∀ x, I.rt (.pos 0) x (f x) := fun x => (he x).choose_spec
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hcount := hI (.base (.atMost 0 1 (.inv 0) 0)) (by simp [infiniteChain])
      (f x) (ha (f x)) [x, y] (by simp [hne]) (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw | hw
        · subst w
          exact ⟨hf x, ha x⟩
        · subst w
          exact ⟨hxy.symm ▸ hf y, ha y⟩)
    simp at hcount
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hinj) z
  have hcount := hI (.base (.atMost 1 0 (.inv 0) 0)) (by simp [infiniteChain])
    z ((hz z).2 rfl) [x] (by simp) (by
      intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact ⟨hx ▸ hf x, ha x⟩)
  simp at hcount

theorem infiniteChain_accepted : searchGeneralN infiniteChain = true :=
  (searchGeneralN_iff infiniteChain_shape).2 ⟨Nat, inferInstance, natChain, natChain_models⟩

theorem infiniteChain_has_checked_certificate :
    ∃ h : HintN 2 1, checkRealisationN (basePart infiniteChain) (noms infiniteChain) h = true := by
  obtain ⟨h, _, _, _, hc⟩ := cert_complete_general
    (O := infiniteChain) ⟨Nat, inferInstance, natChain, natChain_models⟩
  exact ⟨h, hc⟩

end ContextCalculus.SRIQN.GeneralExamples

#print axioms ContextCalculus.SRIQN.GeneralExamples.infiniteChain_no_finite_model
#print axioms ContextCalculus.SRIQN.GeneralExamples.infiniteChain_accepted
#print axioms ContextCalculus.SRIQN.GeneralExamples.infiniteChain_has_checked_certificate
