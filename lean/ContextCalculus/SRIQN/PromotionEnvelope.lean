import ContextCalculus.SRIQN.CountedNeighbours
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite envelopes for model-guided nominal introduction

The counted-neighbour relation may have infinite paths. This module only
bounds its finite-depth envelopes; `PromotionTrace` will derive the needed
depth from blocking and the return-edge redirection rule, rather than assume
that the transitive counted-neighbour closure is finite.
-/
namespace ContextCalculus.SRIQN
open scoped BigOperators
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (typeOf labelOf upperL)

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

abbrev CountedEdge (x y : D) : Prop :=
  Counted B (typeOf I x) (labelOf I x y) (typeOf I y)

/-- An introduction path in the actual model, with its exact edge length. -/
inductive CountedReach (roots : Finset D) : Nat → D → Prop
  | root {x} : x ∈ roots → CountedReach roots 0 x
  | step {n x y} : CountedReach roots n x → CountedEdge B I x y → CountedReach roots (n + 1) y

/-- The geometric root bound, without division or exceptional branching cases. -/
def promotionBound (branching initial : Nat) : Nat → Nat
  | 0 => initial
  | depth + 1 => initial + promotionBound branching initial depth * branching

theorem promotionBound_mono_initial (branching depth : Nat) {a b : Nat} (h : a ≤ b) :
    promotionBound branching a depth ≤ promotionBound branching b depth := by
  induction depth with
  | zero => exact h
  | succ depth ih => exact Nat.add_le_add h (Nat.mul_le_mul_right branching ih)

variable (hI : SRIQ.models I B)

noncomputable def countedSet (x : D) : Finset D :=
  (counted_neighbours_bound I hI x).choose

theorem mem_countedSet (x y : D) : y ∈ countedSet B I hI x ↔ CountedEdge B I x y :=
  (counted_neighbours_bound I hI x).choose_spec.1 y

theorem card_countedSet (x : D) :
    (countedSet B I hI x).card ≤ ((upperL B).map fun q => q.2.1).sum :=
  (counted_neighbours_bound I hI x).choose_spec.2

/-- Roots and all counted successors within the indicated number of steps. -/
noncomputable def promotionEnvelope (roots : Finset D) : Nat → Finset D
  | 0 => roots
  | n + 1 => by
      classical
      exact roots ∪ (promotionEnvelope roots n).biUnion (countedSet B I hI)

theorem mem_promotionEnvelope (roots : Finset D) (depth : Nat) (y : D) :
    y ∈ promotionEnvelope B I hI roots depth ↔
      ∃ n, n ≤ depth ∧ CountedReach B I roots n y := by
  classical
  induction depth generalizing y with
  | zero =>
      constructor
      · intro hy; exact ⟨0, Nat.le_refl _, .root hy⟩
      · rintro ⟨n, hn, hr⟩
        have : n = 0 := by omega
        subst n
        cases hr with | root hx => exact hx
  | succ depth ih =>
      simp only [promotionEnvelope, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (hy | ⟨x, hx, hxy⟩)
        · exact ⟨0, Nat.zero_le _, .root hy⟩
        · obtain ⟨n, hn, hr⟩ := (ih x).1 hx
          exact ⟨n + 1, Nat.add_le_add_right hn 1, .step hr ((mem_countedSet B I hI x y).1 hxy)⟩
      · rintro ⟨n, hn, hr⟩
        cases hr with
        | root hx => exact Or.inl hx
        | @step n x y hr hxy =>
          exact Or.inr ⟨x, (ih x).2 ⟨n, by omega, hr⟩, (mem_countedSet B I hI x y).2 hxy⟩

/-- The finite envelope has the usual geometric branching bound. -/
theorem card_promotionEnvelope (roots : Finset D) (depth : Nat) :
    (promotionEnvelope B I hI roots depth).card ≤
      promotionBound ((upperL B).map fun q => q.2.1).sum roots.card depth := by
  classical
  induction depth with
  | zero => exact Nat.le_refl _
  | succ depth ih =>
      let E := promotionEnvelope B I hI roots depth
      let b := ((upperL B).map fun q => q.2.1).sum
      have hu : (E.biUnion (countedSet B I hI)).card ≤ E.card * b := by
        calc
          _ ≤ ∑ x ∈ E, (countedSet B I hI x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ E, b := Finset.sum_le_sum fun x _ => card_countedSet B I hI x
          _ = E.card * b := by simp
      exact (Finset.card_union_le roots _).trans
        (Nat.add_le_add_left (hu.trans (Nat.mul_le_mul_right b ih)) roots.card)

include hI in
/-- A root set whose introduction paths have bounded depth is finite with
an explicit size bound. No finiteness of the interpretation domain is used. -/
theorem promotion_roots_bound (roots current : Finset D) (depth : Nat)
    (hreach : ∀ x ∈ current, ∃ n, n ≤ depth ∧ CountedReach B I roots n x) :
    current.card ≤ promotionBound ((upperL B).map fun q => q.2.1).sum roots.card depth := by
  have hs : current ⊆ promotionEnvelope B I hI roots depth :=
    fun x hx => (mem_promotionEnvelope B I hI roots depth x).2 (hreach x hx)
  exact (Finset.card_le_card hs).trans (card_promotionEnvelope B I hI roots depth)

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.mem_promotionEnvelope
#print axioms ContextCalculus.SRIQN.card_promotionEnvelope
#print axioms ContextCalculus.SRIQN.promotion_roots_bound
