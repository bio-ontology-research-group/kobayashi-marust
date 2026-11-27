import ContextCalculus.OWL.Datatypes.WeightedCountWindow
import ContextCalculus.OWL.Datatypes.FiniteTransitionTable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sort

/-! Finite numeric automata compose before counting. Boolean complements are
relative to the supplied alphabet; callers must intersect their datatype domain.
Length monitors saturate at a syntax-derived boundary, never a search budget. -/
namespace ContextCalculus.OWL.Datatypes.FiniteDFA

structure Machine (C : Type) where
  count : Nat
  start : Fin count
  step : Fin count → C → Fin count
  accept : Fin count → Bool

namespace Machine
variable {C : Type}

def run (M : Machine C) (w : List C) : Fin M.count := w.foldl M.step M.start
def test (M : Machine C) (w : List C) : Bool := M.accept (M.run w)

def combine (op : Bool → Bool → Bool) (M N : Machine C) : Machine C where
  count := M.count * N.count
  start := finProdFinEquiv (M.start,N.start)
  step q c := finProdFinEquiv (M.step (finProdFinEquiv.symm q).1 c,
    N.step (finProdFinEquiv.symm q).2 c)
  accept q := op (M.accept (finProdFinEquiv.symm q).1) (N.accept (finProdFinEquiv.symm q).2)

theorem combine_fold (op : Bool → Bool → Bool) (M N : Machine C)
    (w : List C) (q : Fin M.count) (r : Fin N.count) :
    w.foldl (combine op M N).step (finProdFinEquiv (q,r)) =
      finProdFinEquiv (w.foldl M.step q,w.foldl N.step r) := by
  induction w generalizing q r with
  | nil => rfl
  | cons c w ih => simpa only [List.foldl_cons,combine,Equiv.symm_apply_apply] using ih (M.step q c) (N.step r c)

@[simp] theorem test_combine (op : Bool → Bool → Bool) (M N : Machine C) (w : List C) :
    (combine op M N).test w = op (M.test w) (N.test w) := by
  change (combine op M N).accept (w.foldl (combine op M N).step (finProdFinEquiv (M.start,N.start))) = _
  rw [combine_fold]
  simp only [combine,Equiv.symm_apply_apply,test,run]

def negate (M : Machine C) : Machine C := { M with accept := fun q => !M.accept q }
@[simp] theorem test_negate (M : Machine C) (w : List C) :
    M.negate.test w = !M.test w := rfl

def lengthState (bound n : Nat) : Fin (bound+2) :=
  ⟨min n (bound+1), by omega⟩

def lengths (bound : Nat) (allowed : Fin (bound+2) → Bool) : Machine C where
  count := bound+2
  start := lengthState bound 0
  step q _ := lengthState bound (q.val+1)
  accept := allowed

theorem lengths_fold (bound : Nat) (allowed : Fin (bound+2) → Bool)
    (w : List C) (n : Nat) :
    w.foldl (lengths bound allowed).step (lengthState bound n) =
      lengthState bound (n+w.length) := by
  induction w generalizing n with
  | nil => simp
  | cons c w ih =>
    change w.foldl (lengths bound allowed).step (lengthState bound ((lengthState bound n).val+1)) = _
    rw [ih]
    apply Fin.ext
    simp only [lengthState,List.length_cons]
    omega

theorem test_lengths (bound : Nat) (allowed : Fin (bound+2) → Bool) (w : List C) :
    (lengths bound allowed : Machine C).test w = allowed (lengthState bound w.length) := by
  change allowed (w.foldl (lengths bound allowed).step (lengthState bound 0)) = _
  simpa only [Nat.zero_add] using congrArg allowed (lengths_fold bound allowed w 0)

variable {A : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def sizeWithout (M : Machine C) (alphabet : List C) (classify : A → C) (weights : C → Nat)
    (excluded : List (List A)) : Option Nat :=
  let table := FiniteTransitionTable.tabulate alphabet M.step
  let accepting := Array.ofFn M.accept
  weightedSizeWithoutWindow classify
    (fun i c => FiniteTransitionTable.lookup alphabet table M.start i c)
    (fun i => FiniteTransitionTable.accept accepting i) M.start weights excluded

theorem sizeWithout_correct (M : Machine C) (alphabet : List C)
    (complete : ∀ c, c ∈ alphabet) (classify : A → C) (weights : C → Nat)
    (hw : weights = StringRefinement.Length.weight classify) (excluded : List (List A)) :
    {w : List A | M.test (w.map classify) = true ∧ w ∉ excluded}.encard =
      (M.sizeWithout alphabet classify weights excluded).elim ⊤ (fun n => (n : ENat)) := by
  simp only [sizeWithout,weightedSizeWithoutWindow_eq,
    FiniteTransitionTable.lookup_tabulate alphabet complete,
    FiniteTransitionTable.accept_tabulate]
  have h := weightedSizeWithout_correct classify M.step M.accept M.start weights hw excluded
  simpa only [classifiedDFA,DFA.accepts,DFA.acceptsFrom,DFA.evalFrom,List.foldl_map,
    Set.mem_setOf_eq,test,run] using h

end Machine
end ContextCalculus.OWL.Datatypes.FiniteDFA
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.test_combine
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.test_lengths
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.sizeWithout_correct
