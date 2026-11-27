import ContextCalculus.OWL.Datatypes.StringRefinementLength

/-! Native-stable sharing for weighted word counting. The recursive result is
an array, so querying multiple states cannot rebuild the preceding layer. -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

open scoped BigOperators

variable {C : Type} [Fintype C] {m : Nat}

def weightedLayers (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) : Nat → Array Nat
  | 0 => Array.ofFn fun q : Fin m => if accept q then 1 else 0
  | n + 1 =>
    let previous := weightedLayers weights step accept n
    Array.ofFn fun q : Fin m => ∑ c, weights c * previous.getD (step q c).val 0

theorem weightedLayers_size (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (n : Nat) : (weightedLayers weights step accept n).size = m := by
  cases n <;> simp [weightedLayers]

def weightedDPArray (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (n : Nat) (q : Fin m) : Nat :=
  (weightedLayers weights step accept n).getD q.val 0

theorem weightedDPArray_correct (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (n : Nat) (q : Fin m) :
    weightedDPArray weights step accept n q = weightedDP weights step accept n q := by
  induction n generalizing q with
  | zero => simp [weightedDPArray, weightedLayers, weightedDP]
  | succ n ih =>
    simp only [weightedDPArray, weightedLayers, weightedDP]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, q.isLt, dif_pos, Option.getD_some, Array.getElem_ofFn]
    apply Finset.sum_congr rfl
    intro c hc
    congr 1
    simpa only [weightedDPArray, Array.getD_eq_getD_getElem?] using ih (step q c)

/-- A proof-preserving compiler replacement; importing this module activates it. -/
@[csimp] theorem weightedDP_eq_array : @weightedDP = @weightedDPArray := by
  funext C inst m weights step accept n q
  exact (weightedDPArray_correct weights step accept n q).symm

end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.weightedDPArray_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.weightedDP_eq_array
