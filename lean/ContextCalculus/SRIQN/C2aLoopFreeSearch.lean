import ContextCalculus.SRIQN.C2aLoopFreeBound
import ContextCalculus.SRIQN.PrunedTypes
import ContextCalculus.SRIQN.LazyCoreLoopFree

/-! The small loop-free search is exact only under checked C2a and ALCHOIQ
hypotheses. It checks every actual core diagonal, not only named roots. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Closed flipL)
open ContextCalculus.SRIQ.Proc (mkLab mkLab_half mkLab_symm mem_listsUpTo)
variable {n m : Nat}

def smallLoopFreeCoreSize (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (j : Nat) : Bool :=
  funsClosedAny (basePart O) (j + 1)
    (tyCheckLoopFreeLazy (basePart O) (noms O) lam)

theorem smallLoopFreeCoreSize_eq (O : Ontology (Fin n) (Fin m))
    (lam : List (RoleT (Fin m))) (j : Nat) :
    smallLoopFreeCoreSize O lam j = coreSizeLoopFree O lam j := by
  unfold smallLoopFreeCoreSize coreSizeLoopFree
  rw [funsClosedAny_eq]
  rw [show tyCheckLoopFreeLazy (basePart O) (noms O) lam =
    tyCheckLoopFree (basePart O) (noms O) lam (k := j) from funext (tyCheckLoopFreeLazy_eq _ _ _)]
  exact funsAny_closedTypes _ _ _

def searchLoopFreeSmall (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  let bound := max 1 (noms O).toFinset.card
  streamSearch (fun j => decide (j < bound)) (smallLoopFreeCoreSize O lam)
    ⟨bound,fun _ => by simp⟩ 0

theorem searchLoopFreeSmall_spec (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    searchLoopFreeSmall O lam = true ↔
      ∃ j ∈ List.range (max 1 (noms O).toFinset.card),
        ∃ ty ∈ funsL ((allTypesN n).filter fun t => decide (Closed (basePart O) t)) (j + 1),
          tyCheckLoopFree (basePart O) (noms O) lam ty = true := by
  rw [searchLoopFreeSmall,streamSearch_iff]
  simp only [Nat.zero_le,true_and,decide_eq_true_eq,smallLoopFreeCoreSize_eq,coreSizeLoopFree,
    funsAny_eq,List.any_eq_true,List.mem_range]

theorem searchLoopFreeSmall_iff {O : Ontology (Fin n) (Fin m)}
    (hA : IsALCHOIQ O) (hC : IsC2a O) (lam : List (RoleT (Fin m))) :
    searchLoopFreeSmall O lam = true ↔ LoopFreeConsistentN O lam := by
  rw [searchLoopFreeSmall_spec]
  constructor
  · rintro ⟨j,_,ty,_,hchk⟩
    simp only [tyCheckLoopFree,Bool.and_eq_true,decide_eq_true_eq] at hchk
    obtain ⟨hnom,half,hd,hfree,hs⟩ := hchk
    have hc : coreOKN (noms O) ty (mkLab half) := ⟨mkLab_symm hd,hnom⟩
    haveI : Nonempty (Fin (j + 1)) := ⟨0⟩
    let r := realOfCoreN hc fun b => by
      obtain ⟨C,hCm,hok⟩ := hs b
      refine ⟨C,hok,fun e he => (good_iff_mem_aliveN _).2 ?_⟩
      exact (mem_candsA.1 ((mem_listsUpTo _ _).1 hCm |>.2 e he)).1
    exact loopFree_consistent_of_realisation hA r hfree
  · intro hc
    obtain ⟨k,hk,hb,r,hfree⟩ := c2a_loopFree_complete hC hc
    obtain ⟨j,rfl⟩ : ∃ j,k = j + 1 := ⟨k - 1,by omega⟩
    refine ⟨j,List.mem_range.2 (by omega),r.ty,mem_funsL _ fun b => List.mem_filter.2
      ⟨mem_allTypesN _,decide_eq_true (r.kids b).choose_spec.1.closed⟩,?_⟩
    simp only [tyCheckLoopFree,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨r.nom,fun p => r.lab p.1.1 p.1.2,?_,?_,?_⟩
    · intro b; rw [mkLab_half r.symm]; exact r.symm b b
    · intro b R hR; rw [mkLab_half r.symm]; exact hfree b R hR
    · intro b; rw [mkLab_half r.symm]; exact supBlkN_of_real r b

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.smallLoopFreeCoreSize_eq
#print axioms ContextCalculus.SRIQN.Proc.searchLoopFreeSmall_iff
