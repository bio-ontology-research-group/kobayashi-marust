import ContextCalculus.CBAlg.FrontSelfN

/-!
# Non-vacuity of `FrontSelfN.self_entails`

`nvS`: the source `A ⊑ ∃r.Self` (`A` = 0, the loop concept of `r` = 1,
decoded as `A ⊑ σ r`) and KM's clause `A(x) → r(x, x)`.  The run's clause set
`E` is `elimN σ O` = `[A(x) → σ r(x)]`.  Every hypothesis of `self_entails`
holds (each decided), so it gives `Entails E A A ↔ DEntailsS …`, and
`self_entails` also yields that the source entails nothing about `A` that the
run does not: the run has no clause into `B` = 2, and the source does not
entail `A ⊑ B` (`nv_not_entails`).
-/

namespace ContextCalculus.CBAlg.FrontSelfN.NV

open ContextCalculus.CBAlg FrontSelf FrontCheck

def σ : Fin 1 → Fin 3 := fun _ => 1
def Rs : List (Fin 1) := [0]
def O : List (SClause (Fin 1) (Fin 3) (Fin 1)) := [⟨[.o (.cx 0)], [.self 0]⟩]
def E : List (OClause (Fin 1) (Fin 3) (Fin 1)) := [⟨[.cx 0], [.cx 1]⟩]

def nvS : FIn (Fin 1) (Fin 3) (Fin 1) where
  S := #[.sub (.atom 0) (.atom 1)]
  O := #[⟨[.cx 0], [.cx 1]⟩]
  psi := fun _ => none
  owner := fun _ => none
  shint := #[[0]]
  chint := #[[.cl 0]]
  fuel := 4

def H : List (List (ℕ × (ℕ → ℕ))) := [[(0, id)]]

theorem nv_frontOK : frontOK nvS = true := by decide +kernel
theorem nv_pru : nvS.pru = [] := rfl
theorem nv_O : nvS.O.toList = O.map (deloop σ) := rfl
theorem nv_loopOK : LoopOK σ Rs O := loopOK_of_b (by decide)
theorem nv_psi : ∀ R ∈ Rs, nvS.psi (σ R) = none := by decide
theorem nv_elimN : elimN σ O = E := rfl
theorem nv_h₁ : coverAll (elimN σ O).toArray E H = true := by rw [nv_elimN]; decide
theorem nv_h₂ : coverAll E.toArray (elimN σ O) H = true := by rw [nv_elimN]; decide

/-- The hypotheses hold together. -/
theorem nv_self_entails (B : Fin 3) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E 0 B ↔ DEntailsS σ Rs nvS.S.toList 0 B :=
  self_entails nvS nv_frontOK nv_pru nv_O nv_loopOK nv_psi nv_h₁ nv_h₂ rfl rfl
    (by decide) hB

/-- The source does not entail `A ⊑ B`: the one-point model with a loop. -/
theorem nv_not_entails : ¬ DEntailsS σ Rs nvS.S.toList 0 2 := by
  intro h
  have := h Unit ⟨fun c _ => c = 0, fun _ _ _ => True⟩ (by
    intro ax hax
    simp [nvS] at hax
    subst hax
    intro d _
    simp [selfDI, lookR, σ, Rs, gext]) () rfl
  simp at this

/-- So the run does not entail it either. -/
theorem nv_run_not_entails : ¬ Entails E 0 2 :=
  fun h => nv_not_entails ((nv_self_entails 2 (by decide)).1 h)

end ContextCalculus.CBAlg.FrontSelfN.NV
