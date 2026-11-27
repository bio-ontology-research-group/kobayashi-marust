import ContextCalculus.SRIQN.C2aLoopFreeBound
import ContextCalculus.SRIQN.C2aNominalCoreSearch
import ContextCalculus.SRIQN.LazyCoreLoopFree

/-! The C2a construction simultaneously preserves all core diagonal exclusions
and the fact that each core element is named by a nominal when noms is nonempty. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (mem_labelOf)
variable {CName Role : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]

theorem c2a_loopFree_nominal_complete {O : Ontology CName Role} (hC : IsC2a O)
    {lam : List (RoleT Role)} (hc : LoopFreeConsistentN O lam) :
    ∃ k, 0 < k ∧ k ≤ max 1 (noms O).toFinset.card ∧
      ∃ r : RealisationN (basePart O) (noms O) (Fin k),
        DiagonalFree lam r ∧ (noms O = [] ∨ ∀ c, ∃ a ∈ noms O, a ∈ r.ty c) := by
  classical
  obtain ⟨D,hD,I0,hI0,hloop⟩ := hc
  letI := hD
  let I := shrinkI O I0
  have hI : models I O := shrinkI_models hI0
  obtain ⟨roots,hpos,hbound,hroot,hback⟩ := nominal_roots I hI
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
  refine ⟨roots.card,hpos,hbound,r,?_,?_⟩
  · intro c R hR hmem
    have hrt : I.rt R (v c) (v c) := (mem_labelOf I).1 hmem
    exact hloop R hR (v c) ((shrinkI_rt (O := O) I0 R (v c) (v c)).1 hrt)
  · by_cases hn : noms O = []
    · exact Or.inl hn
    · right
      intro c
      obtain ⟨a,ha,hax⟩ := (hback hn (v c)).1 (roots.equivFin.symm c).property
      exact ⟨a,ha,(SRIQ.mem_typeOf I).2 hax⟩

namespace Proc
variable {n m : Nat}

def nominalLoopFreeCoreSize (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (j : Nat) : Bool :=
  funsOwnedNominalAny (basePart O) (noms O) (j + 1)
    (tyCheckLoopFreeLazy (basePart O) (noms O) lam)

def searchC2aLoopFreeNominalCore (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  let bound := max 1 (noms O).toFinset.card
  streamSearch (fun j => decide (j < bound)) (nominalLoopFreeCoreSize O lam)
    ⟨bound,fun _ => by simp⟩ 0

theorem searchC2aLoopFreeNominalCore_iff {O : Ontology (Fin n) (Fin m)}
    (hA : IsALCHOIQ O) (hC : IsC2a O) (lam : List (RoleT (Fin m))) :
    searchC2aLoopFreeNominalCore O lam = true ↔ LoopFreeConsistentN O lam := by
  rw [searchC2aLoopFreeNominalCore,streamSearch_iff]
  simp only [Nat.zero_le,true_and,decide_eq_true_eq,nominalLoopFreeCoreSize,funsOwnedNominalAny_iff]
  constructor
  · rintro ⟨j,hj,ty,ht,_,hchk⟩
    rw [tyCheckLoopFreeLazy_eq] at hchk
    simp only [tyCheckLoopFree,Bool.and_eq_true,decide_eq_true_eq] at hchk
    obtain ⟨hnom,half,hd,hfree,hs⟩ := hchk
    have hc : coreOKN (noms O) ty (SRIQ.Proc.mkLab half) := ⟨SRIQ.Proc.mkLab_symm hd,hnom⟩
    haveI : Nonempty (Fin (j + 1)) := ⟨0⟩
    let r := realOfCoreN hc fun b => by
      obtain ⟨C,hCm,hok⟩ := hs b
      refine ⟨C,hok,fun e he => (good_iff_mem_aliveN _).2 ?_⟩
      exact (mem_candsA.1 ((SRIQ.Proc.mem_listsUpTo _ _).1 hCm |>.2 e he)).1
    exact loopFree_consistent_of_realisation hA r hfree
  · intro hc
    obtain ⟨k,hk,hbound,r,hfree,hcov⟩ := c2a_loopFree_nominal_complete hC hc
    obtain ⟨j,rfl⟩ : ∃ j,k = j + 1 := ⟨k - 1,by omega⟩
    refine ⟨j,by omega,r.ty,fun c => ⟨(r.kids c).choose_spec.1.closed,?_⟩,r.nom,?_⟩
    · rcases hcov with hn | hn
      · exact Or.inl hn
      · exact Or.inr (hn c)
    · rw [tyCheckLoopFreeLazy_eq]
      simp only [tyCheckLoopFree,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨r.nom,fun p => r.lab p.1.1 p.1.2,?_,?_,?_⟩
      · intro b; rw [SRIQ.Proc.mkLab_half r.symm]; exact r.symm b b
      · intro b R hR; rw [SRIQ.Proc.mkLab_half r.symm]; exact hfree b R hR
      · intro b; rw [SRIQ.Proc.mkLab_half r.symm]; exact supBlkN_of_real r b
end Proc
end ContextCalculus.SRIQN
#print axioms ContextCalculus.SRIQN.c2a_loopFree_nominal_complete
#print axioms ContextCalculus.SRIQN.Proc.searchC2aLoopFreeNominalCore_iff
