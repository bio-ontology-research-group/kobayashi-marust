import ContextCalculus.SRIQN.ModelGuidedLoopFree

/-! The C2a nominal-core construction preserves forbidden diagonal roles
on every actual core element because its labels come from the source model.
This does not infer diagonal freedom merely from nominal-name labels. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (labelOf mem_labelOf)
variable {CName Role : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]

theorem c2a_loopFree_complete {O : Ontology CName Role} (hC : IsC2a O)
    {lam : List (RoleT Role)} (hc : LoopFreeConsistentN O lam) :
    ∃ k, 0 < k ∧ k ≤ max 1 (noms O).toFinset.card ∧
      ∃ r : RealisationN (basePart O) (noms O) (Fin k), DiagonalFree lam r := by
  classical
  obtain ⟨D,hD,I0,hI0,hloop⟩ := hc
  letI := hD
  let I := shrinkI O I0
  have hI : models I O := shrinkI_models hI0
  obtain ⟨roots,hpos,hbound,hroot,_⟩ := nominal_roots I hI
  let v : Fin roots.card → D := fun c => (roots.equivFin.symm c).val
  have hv : Function.Injective v := fun c d h => roots.equivFin.symm.injective (Subtype.ext h)
  have hcov : ∀ a ∈ noms O, ∀ x, I.c a x → ∃ c, v c = x := by
    intro a ha x hx
    exact ⟨roots.equivFin ⟨x,hroot a ha x hx⟩,by simp [v]⟩
  have hS : ∀ X, NomOnly O X → ∀ x, I.c X x → ∃ c, v c = x := by
    intro X hX x hx
    obtain ⟨a,ha,hax⟩ := shrinkI_nomOnly hX hx
    exact hcov a ha x ((shrinkI_c_of_not I0 (nom_not_nomOnly ha) x).2 hax)
  let r := realOfModelN I hv hI hC hcov hS
  refine ⟨roots.card,hpos,hbound,r,?_⟩
  intro c R hR hmem
  have hrt : I.rt R (v c) (v c) := (mem_labelOf I).1 hmem
  exact hloop R hR (v c) ((shrinkI_rt (O := O) I0 R (v c) (v c)).1 hrt)

theorem loopFree_consistent_iff_c2a_bounded {O : Ontology CName Role}
    (hA : IsALCHOIQ O) (hC : IsC2a O) (lam : List (RoleT Role)) :
    LoopFreeConsistentN O lam ↔
      ∃ k, 0 < k ∧ k ≤ max 1 (noms O).toFinset.card ∧
        ∃ r : RealisationN (basePart O) (noms O) (Fin k), DiagonalFree lam r := by
  refine ⟨c2a_loopFree_complete hC,?_⟩
  rintro ⟨k,hk,_,r,hdiag⟩
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact loopFree_consistent_of_realisation hA r hdiag

end ContextCalculus.SRIQN
#print axioms ContextCalculus.SRIQN.c2a_loopFree_complete
#print axioms ContextCalculus.SRIQN.loopFree_consistent_iff_c2a_bounded
