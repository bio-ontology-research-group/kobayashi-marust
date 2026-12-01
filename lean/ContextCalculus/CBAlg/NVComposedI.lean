import ContextCalculus.CBAlg.ComposedI
import ContextCalculus.CBAlg.NVComposed

/-!
# Non-vacuity of `ComposedI`

* `nv_composedI_skip`: a positive ABox `A(a)`, `r(a, b)` with
  `SameIndividual(a, b)` and the quotient map `b ↦ a` takes the shortcut;
  the theorem's hypotheses hold and it gives consistency (any tuning).
* `nv_composedI_tbox`: the SRIQG instance of `NVComposed` with no pair and
  the identity map takes the TBox route; the theorem gives `0 ⊑ 1`.
-/

namespace ContextCalculus.CBAlg.NVComposedI

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff Composed ComposedI

attribute [local irreducible] EqProc.saturateE EqProc.runE Ground.gsaturate Ground.grun

/-! ## The shortcut with a `SameIndividual` pair -/

abbrev sP : SrcI (Fin 1) (Fin 1) (Fin 2) :=
  ⟨⟨[], [], ⟨[], []⟩, ⟨[(.atom 0, 0)], [(.name 0, 0, 1)]⟩, [], [], []⟩, [(0, 1)]⟩

abbrev ρP : Fin 2 → Fin 2 := fun _ => 0

theorem repP : RepOK ρP sP := by
  refine ⟨fun p hp => rfl, fun x => ?_, fun _ h => (by simp at h)⟩
  fin_cases x
  · exact .refl
  · exact .single (Or.inr (by simp))

theorem routeP : routeI sP = .skip := by
  unfold routeI
  rw [if_neg (fun h => by simp [TBoxOnly] at h), if_pos]
  refine ⟨rfl, rfl, rfl, fun _ h => (by simp at h), fun _ h => (by simp at h), fun p hp => ?_⟩
  simp at hp; subst hp; trivial

theorem nv_composedI_skip {intro : Concept (Fin 1) (Fin 1) → Bool} {rs : List (Fin 1)}
    {encs : List (Enc (Fin 1) (Fin 1))}
    (t : Tune (fun _ : Fin 2 => (0 : Fin 1)) intro rs encs (renS ρP sP.base)) :
    FConsistentI (fun _ : Fin 2 => (0 : Fin 1)) sP ∧ kmConsistentI sP ρP t := by
  have H := km_composedI_consistent sP ρP repP t (fun h => absurd routeP h)
    (fun h => absurd routeP h)
  have hk : kmConsistentI sP ρP t := by unfold kmConsistentI; rw [routeP]; trivial
  exact ⟨H.2 hk, hk⟩

/-! ## The TBox route through the extended statement -/

section TBox

open FrontSRIQG.NV NVComposed

abbrev sTI : SrcI C3 R2 (Fin 1) := ⟨sT, []⟩

theorem routeT : routeI sTI = .tbox := by
  unfold routeI; rw [if_pos ⟨sT_tbox, rfl⟩]

theorem nv_composedI_tbox (t : Tune (fun _ : Fin 1 => (0 : C3)) hIntro hRs hEncs (renS id sT))
    (hfr : Function.Injective t.fr) (hrid : Function.Injective t.rid) :
    kmEntailsI sTI id t 0 1 := by
  have hq : RepOK id sTI := ⟨fun _ h => (by simp at h), fun _ => Relation.ReflTransGen.refl,
    fun _ _ => rfl⟩
  have hE : FEntailsI (fun _ : Fin 1 => (0 : C3)) sTI 0 1 := by
    rw [fentailsI_iff hq]
    show FEntails _ sT 0 1
    rw [fentails_tbox _ sT_tbox]
    intro D I hI d hA; exact (h_unsat D I hI d hA).elim
  exact (km_composedI_entails sTI id hq t (fun h => by rw [routeT] at h; cases h)
    (fun _ _ => ⟨hfr, hrid, h_cov, h_neg, h_cg, h_ng, h_trAdm, h_enc, h_mirror,
      (fun p hp => by change p ∈ sT.Rb.sub at hp; simp [hRb] at hp), h_card, h_inv⟩)
    (fun _ h => absurd sT_tbox h) (fun ⟨_, h, _⟩ => by simp at h)
    (fun ⟨_, h, _⟩ => by simp at h)).1 hE

end TBox

end ContextCalculus.CBAlg.NVComposedI
