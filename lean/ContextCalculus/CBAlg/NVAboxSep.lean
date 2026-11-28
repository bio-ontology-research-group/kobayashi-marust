import ContextCalculus.CBAlg.AboxSep
import ContextCalculus.CBAlg.NVSRIQ

/-!
# Non-vacuity of the ABox shortcuts (`AboxSep`)

* `nv_pos_abox`: classes `A B C` = `0 1 2`, one role `r`; `A ⊑ ∃r.B`,
  `∃r.B ⊑ C`, ABox `A(a)`, `r(a, a)`.  Every hypothesis of
  `km_pos_abox_entails` holds: the ontology with its ABox is consistent and
  the engine's TBox run derives `A ⊑ C`.
* `nv_atomic_abox`: the SRIQG instance of `NVSRIQ` (`A` unsatisfiable through
  an inverse number restriction and a transitive role) with the ABox `A(a)`:
  `km_atomic_abox_consistent` and the engine's run give that the ontology is
  inconsistent.
-/

namespace ContextCalculus.CBAlg.AboxSep.NV

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontQG FrontSRIQG EqGlobal EqRust EqProc FrontSRIQ.NV FrontABox

abbrev C3 := Fin 3
abbrev R1 := Fin 1

def pO : List (Axiom C3 R1) :=
  [.sub (.atom 0) (.ex (.name 0) (.atom 1)), .sub (.ex (.name 0) (.atom 1)) (.atom 2)]
def pX : List (CAxG C3 R1) := []
def pRs : List R1 := [0]
def pIntro : Concept C3 R1 → Bool := fun _ => true
def pRb : RBox (RSym R1) := ⟨[], []⟩
def pAb : ABox C3 R1 Unit := ⟨[(.atom 0, ())], [(.name 0, (), ())]⟩

theorem p_hyp : EncHyp pIntro pO pRs pX pRb [] where
  cov := by
    intro ax hax
    simp only [pO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, ConOK, RoleOK, pRs]
  neg := by
    intro ax hax
    simp only [pO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, Front.NegOK]
  cg := fun _ h => by cases h
  ng := fun _ h => by cases h
  tr := fun _ _ => Or.inl (fun _ _ R _ => simple_of R (fun c hc => by cases hc))
  enc := fun _ h => by cases h
  mir := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  subT := fun _ h => by cases h
  simple := fun _ h => by cases h
  inv := fun r h => by simp [rbRoles, pRb] at h

theorem p_entails : SGEntailsA pO pX pRb pAb [] 0 2 := by
  intro D I ind hI d hA
  have h1 := hI.1.1.1 (.sub (.atom 0) (.ex (.name 0) (.atom 1))) (by simp [pO]) d hA
  exact hI.1.1.1 (.sub (.ex (.name 0) (.atom 1)) (.atom 2)) (by simp [pO]) d h1

attribute [local irreducible] saturateE runE

/-- **Non-vacuity of `km_pos_abox_entails`.** -/
theorem nv_pos_abox :
    SGConsistentA pO pX pRb pAb [] ∧
      (PClause.bot ∈ saturateE (rustSetupE (finLE (kmSG pIntro pO pRs pX (mkS []))
          (symsSG pIntro pO pRs pX [])) (fid _) (fid _))
          (.inl (some (sgname pIntro pO pRs pX [] 0))) ∨
        unitG (.p (.c (sgname pIntro pO pRs pX [] 2)) none) ∈
          saturateE (rustSetupE (finLE (kmSG pIntro pO pRs pX (mkS []))
            (symsSG pIntro pO pRs pX [])) (fid _) (fid _))
            (.inl (some (sgname pIntro pO pRs pX [] 0)))) := by
  have := km_pos_abox_entails (Ab := pAb) (idn := []) p_hyp (fid_inj _) (fid_inj _)
    (fun o => o) (fn := False) (fun h => h.elim)
    (by
      intro ax hax
      simp only [pO, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl <;> simp [PosAx, PosC, nnf])
    (fun _ h => by cases h)
    (by intro p hp; simp [pAb] at hp; subst hp; simp [PosC, nnf])
    (fun _ h => by cases h) 0 2
  exact ⟨this.1, this.2.2 p_entails⟩

open FrontSRIQG.NV in
/-- **Non-vacuity of `km_atomic_abox_consistent`.** -/
theorem nv_atomic_abox :
    ¬ SGConsistentA hO hX hRb (⟨[(.atom 0, ())], []⟩ : ABox C3 R2 Unit) [] := by
  intro hc
  have hh : EncHyp hIntro hO hRs hX hRb hEncs :=
    ⟨h_cov, h_neg, h_cg, h_ng, h_trAdm, h_enc, h_mirror, fun p hp => by simp [hRb] at hp,
      h_card, h_inv⟩
  have := (km_atomic_abox_consistent (Ab := (⟨[(.atom 0, ())], []⟩ : ABox C3 R2 Unit)) (idn := [])
    hh (fid_inj _) (fid_inj _) rfl (fun _ h => by cases h)
    (by intro p hp; simp at hp; subst hp; exact ⟨0, rfl⟩)
    (by intro p hp q hq _; simp at hp hq; rw [hp, hq])
    (by simp)).1 hc 0 () (by simp)
  exact this nv_sriqg_unsat

/-- **Non-vacuity of `precheck_sound`**: `A ⊑ B`, `B ⊓ C ⊑ ⊥`, `Domain(r, C)`,
ABox `A(a)`, `r(a, b)`: the precheck derives `B(a)` and `C(a)` and reports the
clash. -/
theorem nv_precheck :
    ¬ SGConsistentA ([.sub (.atom 0) (.atom 1), .sub (.and (.atom 1) (.atom 2)) .bot,
      .sub (.ex (.name 0) .top) (.atom 2)] : List (Axiom C3 R1)) [] ⟨[], []⟩
      (⟨[(.atom 0, false)], [(.name 0, false, true)]⟩ : ABox C3 R1 Bool) [] :=
  precheck_sound (Y := 1) (Y' := 2) (a := false)
    (.edge (.asrt (by simp)) (C := .atom 0) (E := .atom 1) (by simp) rfl rfl)
    (.dom (R := .name 0) (b := true) (by simp) (by simp))
    (Or.inr (Or.inr (by simp)))

end ContextCalculus.CBAlg.AboxSep.NV
