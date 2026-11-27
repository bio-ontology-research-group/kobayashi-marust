import ContextCalculus.SRIQD.DataSubjectProjection
import ContextCalculus.SRIQN.GeneralDataParts
import ContextCalculus.SRIQN.GeneralLoopFreeDataParts
import ContextCalculus.SRIQN.NominalFactSharedSearch

/-! A semantically equivalent datatype reduction with projected forbidden
patterns. The object interpretation and every excluded diagonal are unchanged.
The shorter clause list is not claimed equal to the old full-type reduction. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (Interp RoleT)
namespace DataProjection
variable {n m p q : Nat}

def reduce (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) : Ontology (Fin n) (Fin m) :=
  ofSRIQ (SRIQD.Proc.DataProjection.reduce (dbase O) card) ++
    (dnoms O).map fun a => .nom (id a)

theorem basePart_reduce (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) :
    basePart (reduce O card) = SRIQD.Proc.DataProjection.reduce (dbase O) card :=
  basePart_ofSRIQ_noms _ _ _

theorem noms_reduce (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) : noms (reduce O card) = dnoms O := by
  rw [reduce,noms_append,noms_ofSRIQ]
  simp [noms,List.filterMap_map]

theorem models_reduce_iff {D : Type} (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (I : Interp D (Fin n) (Fin m)) :
    models I (reduce O card) ↔ models I (reduceNQ O card) := by
  rw [models_iff,models_iff,basePart_reduce,noms_reduce,reduceNQ,
    basePart_reduceN,noms_reduceN]
  exact and_congr (SRIQD.Proc.DataProjection.models_reduce_eq_old (dbase O) card I) Iff.rfl

theorem consistent_reduce_iff (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) :
    ConsistentN (reduce O card) ↔ ConsistentN (reduceNQ O card) := by
  constructor <;> rintro ⟨D,hD,I,hI⟩
  · exact ⟨D,hD,I,(models_reduce_iff O card I).1 hI⟩
  · exact ⟨D,hD,I,(models_reduce_iff O card I).2 hI⟩

theorem loopFree_reduce_iff (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (lam : List (RoleT (Fin m))) :
    LoopFreeConsistentN (reduce O card) lam ↔ LoopFreeConsistentN (reduceNQ O card) lam := by
  constructor <;> rintro ⟨D,hD,I,hI,hl⟩
  · exact ⟨D,hD,I,(models_reduce_iff O card I).1 hI,hl⟩
  · exact ⟨D,hD,I,(models_reduce_iff O card I).2 hI,hl⟩

theorem isALCHOIQ_reduce {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (hA : SRIQD.IsALCHIQ (dbase O)) (card : Finset (Fin q) → Option Nat) :
    IsALCHOIQ (reduce O card) := by
  unfold IsALCHOIQ
  rw [basePart_reduce]
  exact SRIQD.Proc.DataProjection.isALCHIQ_reduce hA card

theorem isALCHOIQ_old {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (hA : SRIQD.IsALCHIQ (dbase O)) (card : Finset (Fin q) → Option Nat) :
    IsALCHOIQ (reduceNQ O card) := by
  unfold IsALCHOIQ reduceNQ
  rw [basePart_reduceN]
  exact SRIQD.isALCHIQ_reduceWith hA _ _

end DataProjection
variable {n m p q : Nat}

def consistentGeneralDNSProjected (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (hint : Option (HintN (n + encKD O) m)) : Bool :=
  consistentGeneralNWithRoles (DataProjection.reduce (encTransDN O) card) hint

theorem consistentGeneralDNSProjected_eq (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (hint : Option (HintN (n + encKD O) m)) :
    consistentGeneralDNSProjected O card hint = consistentGeneralDNS O card hint := by
  have hA : SRIQD.IsALCHIQ (dbase (encTransDN O)) := by
    rw [dbase_encTransDN]
    exact SRIQD.Proc.encTransQD_isALCHIQ _
  apply Bool.eq_iff_iff.2
  rw [consistentGeneralDNSProjected,consistentGeneralNWithRoles_eq,consistentGeneralDNS,reduceS,
    consistentGeneralN_iff (DataProjection.isALCHOIQ_reduce hA card),
    consistentGeneralN_iff (DataProjection.isALCHOIQ_old hA card),
    DataProjection.consistent_reduce_iff]

/-- Preserve the old function even outside its admitted object fragment. -/
def consistentLoopFreeGeneralDProjected (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  if IsALCHOIQ (objN O) then
    consistentLoopFreeGeneralNWithRoles (DataProjection.reduce O card) lam hint
  else consistentLoopFreeGeneralD O card lam hint

theorem consistentLoopFreeGeneralDProjected_eq (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) :
    consistentLoopFreeGeneralDProjected O card lam hint = consistentLoopFreeGeneralD O card lam hint := by
  unfold consistentLoopFreeGeneralDProjected
  split_ifs with hA
  · have hD : SRIQD.IsALCHIQ (dbase O) := by
      simpa only [IsALCHOIQ,basePart_objN,SRIQD.IsALCHIQ] using hA
    apply Bool.eq_iff_iff.2
    rw [consistentLoopFreeGeneralNWithRoles_eq,consistentLoopFreeGeneralD,
      consistentLoopFreeGeneralN_iff (DataProjection.isALCHOIQ_reduce hD card),
      consistentLoopFreeGeneralN_iff (DataProjection.isALCHOIQ_old hD card),
      DataProjection.loopFree_reduce_iff]
  · rfl

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.DataProjection.models_reduce_iff
#print axioms ContextCalculus.SRIQN.Proc.DataProjection.loopFree_reduce_iff
#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralDNSProjected_eq
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralDProjected_eq

namespace ContextCalculus.SRIQN
variable {K : Type} [DecidableEq K] {n m p q s : Nat}

def consistentPartsGeneralNProjected (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (cells : List K) (size : K → Option Nat) (sp : K → Bool)
    (E : Fin q → K → (Fin s → Bool) → Bool)
    (hint : Option (Proc.HintN (n + Proc.encKD O) m)) : Bool :=
  (SRIQD.partsOf size s (cells.filter sp)).any fun x =>
    Proc.consistentGeneralDNSProjected O (SRIQD.partCard cells size sp E (SRIQD.toPart s x)) hint

theorem consistentPartsGeneralNProjected_eq (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (cells : List K) (size : K → Option Nat) (sp : K → Bool)
    (E : Fin q → K → (Fin s → Bool) → Bool)
    (hint : Option (Proc.HintN (n + Proc.encKD O) m)) :
    consistentPartsGeneralNProjected O cells size sp E hint =
      consistentPartsGeneralN O cells size sp E hint := by
  simp only [consistentPartsGeneralNProjected,consistentPartsGeneralN,
    Proc.consistentGeneralDNSProjected_eq]

def consistentPartsLoopFreeGeneralNProjected (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (cells : List K) (size : K → Option Nat) (sp : K → Bool)
    (E : Fin q → K → (Fin s → Bool) → Bool) (lam : List (SRI.RoleT (Fin m)))
    (hint : Option (Proc.HintN n m)) : Bool :=
  (SRIQD.partsOf size s (cells.filter sp)).any fun x =>
    Proc.consistentLoopFreeGeneralDProjected O (SRIQD.partCard cells size sp E (SRIQD.toPart s x)) lam hint

theorem consistentPartsLoopFreeGeneralNProjected_eq (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (cells : List K) (size : K → Option Nat) (sp : K → Bool)
    (E : Fin q → K → (Fin s → Bool) → Bool) (lam : List (SRI.RoleT (Fin m)))
    (hint : Option (Proc.HintN n m)) :
    consistentPartsLoopFreeGeneralNProjected O cells size sp E lam hint =
      consistentPartsLoopFreeGeneralN O cells size sp E lam hint := by
  simp only [consistentPartsLoopFreeGeneralNProjected,consistentPartsLoopFreeGeneralN,
    Proc.consistentLoopFreeGeneralDProjected_eq]
end ContextCalculus.SRIQN
#print axioms ContextCalculus.SRIQN.consistentPartsGeneralNProjected_eq
#print axioms ContextCalculus.SRIQN.consistentPartsLoopFreeGeneralNProjected_eq
