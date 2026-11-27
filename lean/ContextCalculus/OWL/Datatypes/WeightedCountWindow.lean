import ContextCalculus.OWL.Datatypes.FiniteDFAWeighted
import ContextCalculus.OWL.Datatypes.WeightedArrayDP

/-! Materialize all required word-length counts in one pass. Each preceding
state layer is shared, and each length is evaluated once. -/
namespace ContextCalculus.OWL.Datatypes.FiniteDFA
open StringRefinement.Length
open scoped BigOperators
variable {C : Type} [Fintype C] {m : Nat}

def countWindow (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) : Nat → Array Nat × List Nat
  | 0 =>
    let layer := weightedLayers weights step accept 0
    (layer, [layer.getD start.val 0])
  | n+1 =>
    let previous := countWindow weights step accept start n
    let layer := Array.ofFn fun q : Fin m =>
      ∑ c, weights c * previous.1.getD (step q c).val 0
    (layer, previous.2 ++ [layer.getD start.val 0])

theorem countWindow_correct (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (n : Nat) :
    countWindow weights step accept start n =
      (weightedLayers weights step accept n,
       (List.range (n+1)).map (fun k => weightedFixedCount step accept start weights k)) := by
  induction n with
  | zero =>
    simp [countWindow,weightedFixedCount,← weightedDPArray_correct,weightedDPArray]
  | succ n ih =>
    simp only [countWindow,ih]
    rw [List.range_succ (n := n+1),List.map_append,List.map_singleton]
    have he := weightedDPArray_correct weights step accept (n+1) start
    simp only [weightedDPArray,weightedLayers] at he
    simpa only [weightedLayers,weightedFixedCount,he]

theorem countWindow_get (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (n i : Nat) (hi : i ≤ n) :
    ((countWindow weights step accept start n).2.toArray).getD i 0 =
      weightedFixedCount step accept start weights i := by
  rw [countWindow_correct]
  simp [Array.getD_eq_getD_getElem?,List.getElem?_map, List.getElem?_range, Nat.lt_succ_of_le hi]

def weightedSizeWindow (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (weights : C → Nat) : Option Nat :=
  let counts := (countWindow weights step accept start (2*m)).2.toArray
  if (List.range m).any (fun i => decide (0 < counts.getD (m+i) 0))
  then none
  else some (∑ n ∈ Finset.range m, counts.getD n 0)

theorem weightedSizeWindow_eq (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (weights : C → Nat) :
    weightedSizeWindow step accept start weights = weightedSize step accept start weights := by
  have ha : (List.range m).any (fun i => decide (0 <
      ((countWindow weights step accept start (2*m)).2.toArray).getD (m+i) 0)) =
      (List.range m).any (fun i => decide (0 < weightedFixedCount step accept start weights (m+i))) := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨i,hi,h⟩ <;> refine ⟨i,hi,?_⟩
    all_goals
      simpa only [countWindow_get _ _ _ _ _ _ (show m+i ≤ 2*m by
        have := List.mem_range.1 hi; omega)] using h

  have hs : (∑ n ∈ Finset.range m,
      ((countWindow weights step accept start (2*m)).2.toArray).getD n 0) =
      ∑ n ∈ Finset.range m, weightedFixedCount step accept start weights n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact countWindow_get _ _ _ _ _ _ (by have := Finset.mem_range.1 hn; omega)
  simp only [weightedSizeWindow,weightedSize,ha,hs]

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
def weightedSizeWithoutWindow (classify : A → C) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (weights : C → Nat)
    (excluded : List (List A)) : Option Nat :=
  (weightedSizeWindow step accept start weights).map fun n =>
    n - removedCount (classifiedDFA classify step accept start) excluded

theorem weightedSizeWithoutWindow_eq (classify : A → C) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (start : Fin m) (weights : C → Nat)
    (excluded : List (List A)) :
    weightedSizeWithoutWindow classify step accept start weights excluded =
      weightedSizeWithout classify step accept start weights excluded := by
  simp only [weightedSizeWithoutWindow,weightedSizeWithout,weightedSizeWindow_eq]
end ContextCalculus.OWL.Datatypes.FiniteDFA
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.countWindow_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSizeWithoutWindow_eq
