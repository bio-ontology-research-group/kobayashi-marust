import ContextCalculus.SROIQ.ChainRanked
import ContextCalculus.SROIQ.AutomatonClosureObstacle

/-! Kernel-checked positive recursion controls and explicit domain separation.
These tests do not evaluate the potentially large exhaustive state listing. -/

namespace ContextCalculus.SROIQ.Ranked.Tests

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology)
open AutomatonClosureObstacle

def recursionRank : RoleT (Fin 4) → Nat
  | .pos r | .inv r => if r = 0 then 1 else 0

theorem right_checked : rankCheck rightRecursive recursionRank 2 = true := by decide +kernel
theorem left_checked : rankCheck leftRecursive recursionRank 2 = true := by decide +kernel

theorem right_total : Proc.closedB rightRecursive (listing recursionRank 2 a) = true :=
  (checked_listing right_checked a).2

theorem left_total : Proc.closedB leftRecursive (listing recursionRank 2 a) = true :=
  (checked_listing left_checked a).2

def hierarchy : Ontology (Fin 1) (Fin 4) := [.chain [c, c] b, .chain [b] a]

def hierarchyRank : RoleT (Fin 4) → Nat
  | .pos r | .inv r => if r = 0 then 2 else if r = 1 then 1 else 0

theorem hierarchy_checked : rankCheck hierarchy hierarchyRank 2 = true := by decide +kernel

theorem zero_rank_refused : rankCheck rightRecursive (fun _ => 0) 2 = false := by decide +kernel
theorem small_width_refused : rankCheck hierarchy hierarchyRank 1 = false := by decide +kernel
theorem zero_width_refused : rankCheck rightRecursive recursionRank 0 = false := by decide +kernel

/-- The accepted-regular counterexample has no valid rank, not merely a bad
choice of annotation. Its infinite raw stack runs preclude this invariant. -/
theorem obstacle_no_rank (ranking : RoleT (Fin 4) → Nat) (width : Nat) :
    ¬ StackRank ontology ranking width := by
  intro hRank
  exact no_closed_list (listing ranking width a) (init_total ranking width a)
    (closed_total hRank (ranking a + 1))

theorem obstacle_refused (ranking : RoleT (Fin 4) → Nat) (width : Nat) :
    rankCheck ontology ranking width = false := by
  cases h : rankCheck ontology ranking width
  · rfl
  · exact (obstacle_no_rank ranking width (rankCheck_iff.1 h)).elim

end ContextCalculus.SROIQ.Ranked.Tests

#print axioms ContextCalculus.SROIQ.Ranked.Tests.right_total
#print axioms ContextCalculus.SROIQ.Ranked.Tests.left_total
#print axioms ContextCalculus.SROIQ.Ranked.Tests.obstacle_no_rank
#print axioms ContextCalculus.SROIQ.Ranked.Tests.obstacle_refused
