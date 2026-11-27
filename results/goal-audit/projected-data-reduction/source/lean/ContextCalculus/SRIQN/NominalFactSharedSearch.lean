import ContextCalculus.SRIQN.NominalFactShared
import ContextCalculus.SRIQN.NominalFactRoleClosure
import ContextCalculus.SRIQN.GeneralLoopFreeSearchFast

namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
variable {n m : Nat}

def searchGeneralNShared (O : Ontology (Fin n) (Fin m)) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then
    searchC2aNominalCore (Support.restrictSupport (NominalFacts.prepareCached O))
  else searchGeneralNFast O

theorem searchGeneralNShared_eq (O : Ontology (Fin n) (Fin m)) :
    searchGeneralNShared O = searchGeneralN O := by
  rw [← searchGeneralNFast_eq]
  unfold searchGeneralNShared
  split_ifs with h
  · simp only [NominalFacts.prepareCached_eq,searchGeneralNFast,if_pos h]
  · rfl

def consistentGeneralNShared (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) : Bool :=
  hint.any (checkRealisationN (basePart O) (noms O)) || searchGeneralNShared O

theorem consistentGeneralNShared_eq (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) :
    consistentGeneralNShared O hint = consistentGeneralN O hint := by
  simp only [consistentGeneralNShared,consistentGeneralN,searchGeneralNShared_eq]

def searchLoopFreeGeneralNShared (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then
    searchC2aLoopFreeNominalCore (Support.restrictSupport (NominalFacts.prepareCached O)) lam
  else searchLoopFreeGeneralNFast O lam

theorem searchLoopFreeGeneralNShared_eq (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    searchLoopFreeGeneralNShared O lam = searchLoopFreeGeneralN O lam := by
  rw [← searchLoopFreeGeneralNFast_eq]
  unfold searchLoopFreeGeneralNShared
  split_ifs with h
  · simp only [NominalFacts.prepareCached_eq,searchLoopFreeGeneralNFast,if_pos h]
  · rfl

def consistentLoopFreeGeneralNShared (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  hint.any (checkLoopFreeHint O lam) || searchLoopFreeGeneralNShared O lam

theorem consistentLoopFreeGeneralNShared_eq (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) :
    consistentLoopFreeGeneralNShared O lam hint = consistentLoopFreeGeneralN O lam hint := by
  simp only [consistentLoopFreeGeneralNShared,consistentLoopFreeGeneralN,searchLoopFreeGeneralNShared_eq]
def searchGeneralNWithRoles (O : Ontology (Fin n) (Fin m)) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then
    searchC2aNominalCore (Support.restrictSupport (NominalFacts.prepareRoles O))
  else searchGeneralNFast O

theorem searchGeneralNWithRoles_eq (O : Ontology (Fin n) (Fin m)) :
    searchGeneralNWithRoles O = searchGeneralN O := by
  unfold searchGeneralNWithRoles
  split_ifs with h
  · apply Bool.eq_iff_iff.2
    rw [searchC2aNominalCore_iff (Support.isALCHOIQ_restrictSupport (NominalFacts.isALCHOIQ_prepareRoles h.1))
      (Support.isC2a_restrictSupport (NominalFacts.isC2a_prepareRoles h.2)),Support.consistent_restrictSupport,
      NominalFacts.consistent_prepareRoles,searchGeneralN_iff h.1]
  · exact searchGeneralNFast_eq O

def consistentGeneralNWithRoles (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) : Bool :=
  hint.any (checkRealisationN (basePart O) (noms O)) || searchGeneralNWithRoles O

theorem consistentGeneralNWithRoles_eq (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) :
    consistentGeneralNWithRoles O hint = consistentGeneralN O hint := by
  simp only [consistentGeneralNWithRoles,consistentGeneralN,searchGeneralNWithRoles_eq]

def searchLoopFreeGeneralNWithRoles (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then
    searchC2aLoopFreeNominalCore (Support.restrictSupport (NominalFacts.prepareRoles O)) lam
  else searchLoopFreeGeneralNFast O lam

theorem searchLoopFreeGeneralNWithRoles_eq (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    searchLoopFreeGeneralNWithRoles O lam = searchLoopFreeGeneralN O lam := by
  unfold searchLoopFreeGeneralNWithRoles
  split_ifs with h
  · apply Bool.eq_iff_iff.2
    rw [searchC2aLoopFreeNominalCore_iff (Support.isALCHOIQ_restrictSupport (NominalFacts.isALCHOIQ_prepareRoles h.1))
      (Support.isC2a_restrictSupport (NominalFacts.isC2a_prepareRoles h.2)),Support.loopFreeConsistent_restrictSupport,
      NominalFacts.loopFreeConsistent_prepareRoles,searchLoopFreeGeneralN_iff h.1]
  · exact searchLoopFreeGeneralNFast_eq O lam

def consistentLoopFreeGeneralNWithRoles (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  hint.any (checkLoopFreeHint O lam) || searchLoopFreeGeneralNWithRoles O lam

theorem consistentLoopFreeGeneralNWithRoles_eq (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) :
    consistentLoopFreeGeneralNWithRoles O lam hint = consistentLoopFreeGeneralN O lam hint := by
  simp only [consistentLoopFreeGeneralNWithRoles,consistentLoopFreeGeneralN,searchLoopFreeGeneralNWithRoles_eq]
end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralNShared_eq
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralNShared_eq

#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralNWithRoles_eq
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralNWithRoles_eq
