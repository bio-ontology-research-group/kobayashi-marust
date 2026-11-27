import ContextCalculus.SRIQN.GeneralProcedure
import ContextCalculus.SRIQN.PrunedTypes
import ContextCalculus.SRIQN.LazyCoreCheck
import ContextCalculus.SRIQN.C2aNominalCoreSearch
import ContextCalculus.SRIQN.SupportedConcepts
import ContextCalculus.SRIQN.NominalFactPreprocess

/-! Exact runtime replacements: propagate GCI units before enumerating types,
avoid anonymous-record search when it cannot contribute, and use the proved
small C2a bound only after checking its hypotheses. No source admission changes. -/
namespace ContextCalculus.SRIQN.Proc
variable {n m : Nat}

def coreSizePruned (O : Ontology (Fin n) (Fin m)) (j : Nat) : Bool :=
  funsClosedAny (basePart O) (j + 1)
    (tyCheckLazy (basePart O) (noms O))

theorem coreSizePruned_eq (O : Ontology (Fin n) (Fin m)) (j : Nat) :
    coreSizePruned O j = coreSizeCheck O j := by
  unfold coreSizePruned coreSizeCheck
  rw [funsClosedAny_eq]
  rw [show tyCheckLazy (basePart O) (noms O) = tyCheck (basePart O) (noms O) (k := j) from funext (tyCheckLazy_eq _ _)]
  exact funsAny_closedTypes _ _ _

def searchSmallPruned (O : Ontology (Fin n) (Fin m)) (bound : Nat) : Bool :=
  streamSearch (fun j => decide (j < bound)) (coreSizePruned O)
    ⟨bound,fun _ => by simp⟩ 0

theorem searchSmallPruned_spec (O : Ontology (Fin n) (Fin m)) (bound : Nat) :
    searchSmallPruned O bound = true ↔ SearchPropUpTo bound (basePart O) (noms O) := by
  rw [searchSmallPruned,streamSearch_iff]
  simp only [Nat.zero_le,true_and,decide_eq_true_eq,coreSizePruned_eq,coreSizeCheck,
    funsAny_eq,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,ty,ht,hc⟩
    exact ⟨j,List.mem_range.2 hj,ty,ht,hc⟩
  · rintro ⟨j,hj,ty,ht,hc⟩
    exact ⟨j,List.mem_range.1 hj,ty,ht,hc⟩

def searchGeneralNFast (O : Ontology (Fin n) (Fin m)) : Bool :=
  if IsALCHOIQ O ∧ IsC2a O then
    searchC2aNominalCore (Support.restrictSupport (NominalFacts.prepare O))
  else
    streamSearch (fun j => coreBoundAtLeast O (j + 1)) (coreSizePruned O)
      ⟨nominalCoreBound O,fun j => by rw [coreBoundAtLeast_iff]; omega⟩ 0

theorem searchGeneralNFast_eq (O : Ontology (Fin n) (Fin m)) :
    searchGeneralNFast O = searchGeneralN O := by
  unfold searchGeneralNFast
  split_ifs with h
  · apply Bool.eq_iff_iff.2
    rw [searchC2aNominalCore_iff (Support.isALCHOIQ_restrictSupport (NominalFacts.isALCHOIQ_prepare h.1))
      (Support.isC2a_restrictSupport (NominalFacts.isC2a_prepare h.2)),Support.consistent_restrictSupport,NominalFacts.consistent_prepare,searchGeneralN_iff h.1]
  · rw [show coreSizePruned O = coreSizeCheck O from funext (coreSizePruned_eq O)]
    rfl

def consistentGeneralNFast (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) : Bool :=
  hint.any (checkRealisationN (basePart O) (noms O)) || searchGeneralNFast O

@[csimp] theorem consistentGeneralN_eq_fast : @consistentGeneralN = @consistentGeneralNFast := by
  funext n m O hint
  simp only [consistentGeneralN,consistentGeneralNFast,searchGeneralNFast_eq]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.coreSizePruned_eq
#print axioms ContextCalculus.SRIQN.Proc.searchGeneralNFast_eq
#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralN_eq_fast
