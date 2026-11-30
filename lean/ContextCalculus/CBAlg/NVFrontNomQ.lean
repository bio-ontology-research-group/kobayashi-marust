import ContextCalculus.CBAlg.FrontNomQ
import ContextCalculus.CBAlg.NVCertNom

/-!
# Non-vacuity of `FrontNomQ`

The source of `NVCertNom` (`A ⊑ ∃r.{o}`, proxy `N`) with `τ N = {A, N, Q}`:
`Op` is KM's clauses plus the forcing clauses `N → A`, `N → N`, `N → Q`
(no uniformity clause).  Every clause is merge-safe, the one-point model
with every name and the loop `r` is a model of `Op` with `N` nonempty, so
`NomOK.of_forcing` gives `NomOK` (`nvQ_nomOK`) and the readouts of
`FrontNom` apply to this `Op` (`nvQ_front_entailsNom`,
`nvQ_front_consistentNom`).
-/

namespace ContextCalculus.CBAlg.FrontNom.NVQ

open ContextCalculus.CBAlg ContextCalculus.CBAlg.FrontCheck ContextCalculus.CBAlg.FrontNom
open ContextCalculus.CBAlg.FrontNom.NV

def opQ : List (OClause (Fin 1) (Fin 3) (Fin 1)) := nvN.O.toList ++ [fCl N A, fCl N N, fCl N Q]

def tauQ : Fin 3 → Fin 3 → Bool := fun _ _ => true

theorem nvQ_ms : ∀ oc ∈ opQ, msB oc = true := by
  intro oc hoc
  simp only [opQ, nvN, fCl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with (rfl | rfl | rfl) | rfl | rfl | rfl <;> decide

/-- One point with every name and the loop `r`. -/
def I1 : Interp (Fin 1) (Fin 3) (Fin 1) Unit := ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ => ()⟩

theorem I1_model : Model I1 opQ := by
  intro oc hoc d e _
  simp only [opQ, nvN, fCl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with (rfl | rfl | rfl) | rfl | rfl | rfl <;> simp [holdsO, I1]

theorem nvQ_ne : ∀ n ∈ [N], ¬ Unsat opQ n := by
  intro n hn hU
  simp only [List.mem_singleton] at hn
  subst hn
  exact hU Unit I1 I1_model () trivial

theorem nvQ_nomOK : NomOK nvN.O.toList opQ [N] tauQ := by
  refine NomOK.of_forcing nvN.O.toList opQ [N] tauQ (fun oc hoc => List.mem_append_left _ hoc)
    nvQ_ms ?_ ?_ nvQ_ne
  · intro n hn P _
    simp only [List.mem_singleton] at hn
    subst hn
    simp only [opQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    right
    fin_cases P
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · intro n _ P hP
    simp [tauQ] at hP

theorem nvQ_front_entailsNom :
    (Entails nvN.O.toList N A → DEntailsN nvN.S.toList [N] N A) ∧
      (DEntailsN nvN.S.toList [N] N A → Entails opQ N A) :=
  front_entailsNom nv_frontOK nvQ_nomOK (by decide) (by decide)

/-- The forcing clauses are used: `Op` entails `N ⊑ A`, which `O` does not. -/
theorem nvQ_forced : Entails opQ N A := by
  intro D I hI d hd
  obtain ⟨a, ha, hh⟩ := hI (fCl N A) (by simp [opQ, fCl]) d (fun _ => d) (by
    intro a ha
    simp only [fCl, List.mem_singleton] at ha
    subst ha
    exact hd)
  simp only [fCl, List.mem_singleton] at ha
  subst ha
  exact hh

theorem nvQ_consistent : Consistent opQ := ⟨Unit, I1, ⟨()⟩, I1_model⟩

theorem nvQ_front_consistentNom : DConsistentN nvN.S.toList [N] :=
  (front_consistentNom nv_frontOK nvQ_nomOK).1 nvQ_consistent

end ContextCalculus.CBAlg.FrontNom.NVQ
