import ContextCalculus.SRIQN.ProjectedDataReduction

/-! Exact compiler replacements for general datatype-cell decisions. Import
before frontend callers are compiled; source admission and hints are unchanged.
Adapters retain the original functions' implicit-parameter order. -/
namespace ContextCalculus.SRIQN

def consistentPartsGeneralNProjectedRuntime {K : Type} [DecidableEq K] {q s n m p : Nat}
    (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (cells : List K)
    (size : K → Option Nat) (sp : K → Bool) (E : Fin q → K → (Fin s → Bool) → Bool)
    (hint : Option (Proc.HintN (n + Proc.encKD O) m)) : Bool :=
  consistentPartsGeneralNProjected O cells size sp E hint

@[csimp] theorem consistentPartsGeneralN_eq_projected :
    @consistentPartsGeneralN = @consistentPartsGeneralNProjectedRuntime := by
  funext K inst q s n m p O cells size sp E hint
  exact (consistentPartsGeneralNProjected_eq O cells size sp E hint).symm

def consistentPartsLoopFreeGeneralNProjectedRuntime {n m p q : Nat} {K : Type} [DecidableEq K] {s : Nat}
    (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (cells : List K)
    (size : K → Option Nat) (sp : K → Bool) (E : Fin q → K → (Fin s → Bool) → Bool)
    (lam : List (SRI.RoleT (Fin m))) (hint : Option (Proc.HintN n m)) : Bool :=
  consistentPartsLoopFreeGeneralNProjected O cells size sp E lam hint

@[csimp] theorem consistentPartsLoopFreeGeneralN_eq_projected :
    @consistentPartsLoopFreeGeneralN = @consistentPartsLoopFreeGeneralNProjectedRuntime := by
  funext n m p q K inst s O cells size sp E lam hint
  exact (consistentPartsLoopFreeGeneralNProjected_eq O cells size sp E lam hint).symm
end ContextCalculus.SRIQN
#print axioms ContextCalculus.SRIQN.consistentPartsGeneralN_eq_projected
#print axioms ContextCalculus.SRIQN.consistentPartsLoopFreeGeneralN_eq_projected
