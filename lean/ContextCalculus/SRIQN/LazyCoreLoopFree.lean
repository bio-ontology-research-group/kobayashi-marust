import ContextCalculus.SRIQN.LazyCoreCheck
import ContextCalculus.SRIQN.GeneralLoopFreeProcedure

namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (StarOK flipL)
open ContextCalculus.SRIQ.Proc (mkLab nbrsL)

variable {n m k : Nat}

def CoreLabPropLoopFree (B : SRIQ.Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (ty : Fin (k + 1) → Finset (Fin n)) : Prop :=
  ∃ half : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} → Finset (RoleT (Fin m)),
    (∀ b, mkLab half b b = flipL (mkLab half b b)) ∧
    (∀ b, ∀ R ∈ lam, R ∉ mkLab half b b) ∧
    ∀ b, StarOK B (ty b) (nbrsL ty (mkLab half) b)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
instance (B : SRIQ.Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (ty : Fin (k + 1) → Finset (Fin n)) : Decidable (CoreLabPropLoopFree B lam ty) := by
  unfold CoreLabPropLoopFree
  infer_instance

theorem labPropLoopFree_core_iff {B : SRIQ.Ontology (Fin n) (Fin m)} {N : List (Fin n)}
    {ty : Fin (k + 1) → Finset (Fin n)} (lam : List (RoleT (Fin m)))
    (h : NoAnonymousLower B N ty) :
    LabPropLoopFree B lam (aliveN B N ty) ty ↔ CoreLabPropLoopFree B lam ty := by
  unfold LabPropLoopFree CoreLabPropLoopFree
  simp only [supBlkN_core_iff h]

def tyCheckLoopFreeLazy (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (lam : List (RoleT (Fin m))) (ty : Fin (k + 1) → Finset (Fin n)) : Bool :=
  decide (NomOK N ty) &&
    if NoAnonymousLower B N ty then decide (CoreLabPropLoopFree B lam ty)
    else decide (LabPropLoopFree B lam (aliveN B N ty) ty)

theorem tyCheckLoopFreeLazy_eq (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (lam : List (RoleT (Fin m))) (ty : Fin (k + 1) → Finset (Fin n)) :
    tyCheckLoopFreeLazy B N lam ty = tyCheckLoopFree B N lam ty := by
  unfold tyCheckLoopFreeLazy tyCheckLoopFree
  dsimp only
  by_cases h : NoAnonymousLower B N ty
  · simp only [if_pos h, labPropLoopFree_core_iff lam h]
  · rw [if_neg h]

end ContextCalculus.SRIQN.Proc

#print axioms ContextCalculus.SRIQN.Proc.tyCheckLoopFreeLazy_eq
