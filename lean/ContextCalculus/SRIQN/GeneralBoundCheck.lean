import ContextCalculus.SRIQN.ModelGuidedCompleteness
import Mathlib.Data.Fintype.Powerset

/-!
# Comparing a candidate core size without constructing the full bound

The syntax bound is geometric in an exponential pattern depth. Computing
that entire natural number before trying a small core is unnecessary.
The comparison below reduces the candidate size by inverse arithmetic;
for positive initial root count and branching, each recursive comparison
has a strictly smaller target. The bound itself is never constructed.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (upperL)

/-- Number of all pair patterns, computed arithmetically rather than by
enumerating the finite types and role-label sets. -/
def promotionDepthFin (n m : Nat) : Nat := 2 ^ n * (2 ^ (m + m) * 2 ^ n) + 1

theorem promotionDepthFin_eq (n m : Nat) :
    promotionDepthFin n m = promotionDepth (CName := Fin n) (Role := Fin m) := by
  have hr : Fintype.card (RoleT (Fin m)) = m + m := by
    rw [Fintype.card_congr (SRIQ.roleTEquivSum (Role := Fin m))]
    simp
  simp [promotionDepthFin, promotionDepth, PromotionPattern, Fintype.card_finset, hr]

/-- `target ≤ promotionBound branching initial depth`, evaluated without
building that bound. The zero-branch case exits immediately. -/
def geometricAtLeast (branching initial : Nat) : Nat → Nat → Bool
  | 0, target => decide (target ≤ initial)
  | depth + 1, target =>
      if target ≤ initial then true
      else if branching = 0 then false
      else geometricAtLeast branching initial depth ((target - initial - 1) / branching + 1)

theorem geometricAtLeast_iff (branching initial depth target : Nat) :
    geometricAtLeast branching initial depth target = true ↔
      target ≤ promotionBound branching initial depth := by
  induction depth generalizing target with
  | zero => simp [geometricAtLeast, promotionBound]
  | succ depth ih =>
      by_cases hk : target ≤ initial
      · simp only [geometricAtLeast, if_pos hk, Bool.true_eq, true_iff, promotionBound]
        omega
      · by_cases hb : branching = 0
        · simp [geometricAtLeast, hk, hb, promotionBound]
        · simp only [geometricAtLeast, if_neg hk, if_neg hb, ih, promotionBound]
          rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hb)]
          omega

/-- With the nonempty initial core used below, the target strictly
decreases on every recursive comparison. Large depth does not force a
large number of iterations merely to compare against a small candidate. -/
theorem geometric_target_decreases {branching initial target : Nat}
    (hi : 0 < initial) (ht : initial < target) :
    (target - initial - 1) / branching + 1 < target := by
  have hd := Nat.div_le_self (target - initial - 1) branching
  omega

def coreBoundAtLeast {n m : Nat} (O : Ontology (Fin n) (Fin m)) (target : Nat) : Bool :=
  geometricAtLeast ((upperL (basePart O)).map fun q => q.2.1).sum
    (max 1 (noms O).toFinset.card) (promotionDepthFin n m) target

theorem coreBoundAtLeast_iff {n m : Nat} (O : Ontology (Fin n) (Fin m)) (target : Nat) :
    coreBoundAtLeast O target = true ↔ target ≤ nominalCoreBound O := by
  rw [coreBoundAtLeast, geometricAtLeast_iff, promotionDepthFin_eq]
  rfl

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.geometricAtLeast_iff
#print axioms ContextCalculus.SRIQN.coreBoundAtLeast_iff
