import ContextCalculus.SRIQN.GeneralDataParts
import ContextCalculus.SRIQN.GeneralLoopFreeDataParts

/-! Proved hint-first implementations avoid materialising every forbidden
datatype type before checking a supplied local certificate. Loop-free
hints additionally check every selected core diagonal before acceptance. -/
namespace ContextCalculus.SRIQN.Proc
variable {n m p q : Nat}
open ContextCalculus.SRI (RoleT)

def consistentGeneralDNSF (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (hint : Option (HintN (n + encKD O) m)) : Bool :=
  hint.any (fun h => checkRedN (SRIQD.objPart (dbase (encTransDN O)))
      (SRIQD.Proc.dataSatB (dbase (encTransDN O)) card) (dnoms (encTransDN O)) h) ||
    consistentGeneralN (reduceS O card) hint

@[csimp] theorem consistentGeneralDNS_eq_F : @consistentGeneralDNS = @consistentGeneralDNSF := by
  funext n m p q O card hint
  unfold consistentGeneralDNSF
  cases hint with
  | none => simp [consistentGeneralDNS]
  | some h =>
    by_cases hc : checkRedN (SRIQD.objPart (dbase (encTransDN O)))
        (SRIQD.Proc.dataSatB (dbase (encTransDN O)) card) (dnoms (encTransDN O)) h = true
    · have hr : checkRealisationN (basePart (reduceS O card)) (noms (reduceS O card)) h = true := by
        rw [reduceS, reduceNQ, basePart_reduceN, noms_reduceN]
        exact checkRealisationN_of_red (allGci_forbidWith _) (fun t ht => closed_forbidWith
          (fun hb => (SRIQD.Proc.mem_badQ t).1 hb ((SRIQD.Proc.dataSatB_iff t).1 ht))) hc
      simp [consistentGeneralDNS, consistentGeneralN, hc, hr]
    · simp [consistentGeneralDNS, hc]

def consistentLoopFreeGeneralDF (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  hint.any (fun h => hintDiagonalFree lam h && checkRedN (SRIQD.objPart (dbase O))
      (SRIQD.Proc.dataSatB (dbase O) card) (dnoms O) h) ||
    consistentLoopFreeGeneralN (reduceNQ O card) lam hint

@[csimp] theorem consistentLoopFreeGeneralD_eq_F :
    @consistentLoopFreeGeneralD = @consistentLoopFreeGeneralDF := by
  funext n m p q O card lam hint
  unfold consistentLoopFreeGeneralDF
  cases hint with
  | none => simp [consistentLoopFreeGeneralD]
  | some h =>
    by_cases hc : (hintDiagonalFree lam h && checkRedN (SRIQD.objPart (dbase O))
        (SRIQD.Proc.dataSatB (dbase O) card) (dnoms O) h) = true
    · have hr : checkRealisationN (basePart (reduceNQ O card)) (noms (reduceNQ O card)) h = true := by
        rw [reduceNQ, basePart_reduceN, noms_reduceN]
        exact checkRealisationN_of_red (allGci_forbidWith _) (fun t ht => closed_forbidWith
          (fun hb => (SRIQD.Proc.mem_badQ t).1 hb ((SRIQD.Proc.dataSatB_iff t).1 ht)))
          ((Bool.and_eq_true _ _) ▸ hc).2
      have hf := ((Bool.and_eq_true _ _) ▸ hc).1
      simp [consistentLoopFreeGeneralD, consistentLoopFreeGeneralN, checkLoopFreeHint, hc, hf, hr]
    · simp [consistentLoopFreeGeneralD, hc]
end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralDNS_eq_F
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralD_eq_F
