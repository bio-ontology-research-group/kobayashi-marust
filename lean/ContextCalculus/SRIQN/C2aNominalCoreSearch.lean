import ContextCalculus.SRIQN.GeneralProcedure
import ContextCalculus.SRIQN.LazyCoreCheck
import ContextCalculus.SRIQN.NominalFamilySearch

/-! C2a searches only nominal-covered core types when nominal names exist.
Completeness uses the existing model-to-core coverage theorem; the source
ontology and general non-C2a fallback are unchanged. -/
namespace ContextCalculus.SRIQN.Proc
variable {n m : Nat}

def nominalCoreSize (O : Ontology (Fin n) (Fin m)) (j : Nat) : Bool :=
  funsOwnedNominalAny (basePart O) (noms O) (j + 1)
    (tyCheckLazy (basePart O) (noms O))

def searchC2aNominalCore (O : Ontology (Fin n) (Fin m)) : Bool :=
  let bound := max 1 (noms O).toFinset.card
  streamSearch (fun j => decide (j < bound)) (nominalCoreSize O)
    ⟨bound,fun _ => by simp⟩ 0

theorem searchC2aNominalCore_iff {O : Ontology (Fin n) (Fin m)}
    (hA : IsALCHOIQ O) (hC : IsC2a O) :
    searchC2aNominalCore O = true ↔ ConsistentN O := by
  rw [searchC2aNominalCore,streamSearch_iff]
  simp only [Nat.zero_le,true_and,decide_eq_true_eq,nominalCoreSize,funsOwnedNominalAny_iff]
  constructor
  · rintro ⟨j,hj,ty,ht,_,hcheck⟩
    apply (searchN_iff hA hC).1
    unfold searchN
    rw [decide_eq_true_iff]
    exact ⟨j,List.mem_range.2 hj,ty,mem_funsL _ fun c => List.mem_filter.2
      ⟨mem_allTypesN _,decide_eq_true (ht c).1⟩,
      by simpa only [tyCheckLazy_eq] using hcheck⟩
  · intro hc
    obtain ⟨k,hk,hbound,r,hcov⟩ := c2a_complete hC hc
    obtain ⟨j,rfl⟩ : ∃ j,k = j + 1 := ⟨k - 1,by omega⟩
    refine ⟨j,by omega,r.ty,fun c => ⟨(r.kids c).choose_spec.1.closed,?_⟩,r.nom,?_⟩
    · rcases hcov with hn | hn
      · exact Or.inl hn
      · exact Or.inr (hn c)
    · rw [tyCheckLazy_eq]
      simp only [tyCheck,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨r.nom,fun p => r.lab p.1.1 p.1.2,?_,?_⟩
      · intro b
        rw [SRIQ.Proc.mkLab_half r.symm]
        exact r.symm b b
      · intro b
        rw [SRIQ.Proc.mkLab_half r.symm]
        exact supBlkN_of_real r b

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.searchC2aNominalCore_iff
