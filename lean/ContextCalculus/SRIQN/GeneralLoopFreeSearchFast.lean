import ContextCalculus.SRIQN.GeneralSearchFast
import ContextCalculus.SRIQN.LazyCoreLoopFree
import ContextCalculus.SRIQN.C2aLoopFreeSearch
import ContextCalculus.SRIQN.C2aLoopFreeNominalCore

/-! Preserve all diagonal exclusions while avoiding eager type and anonymous
record universes. Checked C2a inputs use the proved small loop-free core bound;
other inputs retain the general bound. There is no arbitrary search cap. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
variable {n m : Nat}

def coreSizeLoopFreePruned (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (j : Nat) : Bool :=
  funsClosedAny (basePart O) (j + 1)
    (tyCheckLoopFreeLazy (basePart O) (noms O) lam)

theorem coreSizeLoopFreePruned_eq (O : Ontology (Fin n) (Fin m))
    (lam : List (RoleT (Fin m))) (j : Nat) :
    coreSizeLoopFreePruned O lam j = coreSizeLoopFree O lam j := by
  unfold coreSizeLoopFreePruned coreSizeLoopFree
  rw [funsClosedAny_eq]
  rw [show tyCheckLoopFreeLazy (basePart O) (noms O) lam =
    tyCheckLoopFree (basePart O) (noms O) lam (k := j) from funext (tyCheckLoopFreeLazy_eq _ _ _)]
  exact funsAny_closedTypes _ _ _

def searchLoopFreeGeneralNFast (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then searchC2aLoopFreeNominalCore (Support.restrictSupport (NominalFacts.prepare O)) lam
  else
    streamSearch (fun j => coreBoundAtLeast O (j + 1)) (coreSizeLoopFreePruned O lam)
      ⟨nominalCoreBound O,fun j => by rw [coreBoundAtLeast_iff]; omega⟩ 0

theorem searchLoopFreeGeneralNFast_eq (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    searchLoopFreeGeneralNFast O lam = searchLoopFreeGeneralN O lam := by
  unfold searchLoopFreeGeneralNFast
  split_ifs with h
  · apply Bool.eq_iff_iff.2
    rw [searchC2aLoopFreeNominalCore_iff (Support.isALCHOIQ_restrictSupport (NominalFacts.isALCHOIQ_prepare h.1))
      (Support.isC2a_restrictSupport (NominalFacts.isC2a_prepare h.2)),Support.loopFreeConsistent_restrictSupport,NominalFacts.loopFreeConsistent_prepare,
      searchLoopFreeGeneralN_iff h.1]
  · rw [show coreSizeLoopFreePruned O lam = coreSizeLoopFree O lam from funext (coreSizeLoopFreePruned_eq O lam)]
    rfl

def consistentLoopFreeGeneralNFast (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  hint.any (checkLoopFreeHint O lam) || searchLoopFreeGeneralNFast O lam

@[csimp] theorem consistentLoopFreeGeneralN_eq_fast :
    @consistentLoopFreeGeneralN = @consistentLoopFreeGeneralNFast := by
  funext n m O lam hint
  simp only [consistentLoopFreeGeneralN,consistentLoopFreeGeneralNFast,searchLoopFreeGeneralNFast_eq]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.coreSizeLoopFreePruned_eq
#print axioms ContextCalculus.SRIQN.Proc.searchLoopFreeGeneralNFast_eq
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralN_eq_fast
