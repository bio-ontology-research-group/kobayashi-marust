import ContextCalculus.OWL.Datatypes.WeightedArrayDP
import ContextCalculus.OWL.Datatypes.FiniteDFACount

/-! Weighted counting implements the exact finite-DFA cardinality result without
enumerating words. Weights are actual alphabet fibers, including empty classes. -/

namespace ContextCalculus.OWL.Datatypes.FiniteDFA

open scoped BigOperators
open StringRefinement.Length

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
variable {m : Nat} (classify : A → C) (step : Fin m → C → Fin m)
  (accept : Fin m → Bool) (start : Fin m)

def classifiedDFA : DFA A (Fin m) where
  step q a := step q (classify a)
  start := start
  accept := {q | accept q = true}

instance classifiedAcceptDecidable :
    DecidablePred (fun q => q ∈ (classifiedDFA classify step accept start).accept) :=
  fun q => inferInstanceAs (Decidable (accept q = true))

def weightedFixedCount (weights : C → Nat) (n : Nat) : Nat :=
  weightedDP weights step accept n start

theorem weightedFixedCount_correct (weights : C → Nat) (hw : weights = weight classify) (n : Nat) :
    weightedFixedCount step accept start weights n =
      fixedCount (classifiedDFA classify step accept start) n := by
  subst hw
  rw [weightedFixedCount, weightedDP_concrete]
  simp [fixedCount, classifiedDFA]

def weightedSize (weights : C → Nat) : Option Nat :=
  if (List.range m).any (fun i => decide (0 < weightedFixedCount step accept start weights (m + i)))
  then none
  else some (∑ n ∈ Finset.range m, weightedFixedCount step accept start weights n)

theorem weightedSize_eq (weights : C → Nat) (hw : weights = weight classify) :
    weightedSize step accept start weights = languageSize (classifiedDFA classify step accept start) := by
  unfold weightedSize languageSize infiniteB finiteCount
  simp only [Fintype.card_fin]
  simp_rw [weightedFixedCount_correct classify step accept start weights hw]

theorem weightedSize_correct (weights : C → Nat) (hw : weights = weight classify) :
    (classifiedDFA classify step accept start).accepts.encard =
      (weightedSize step accept start weights).elim ⊤ (fun n => (n : ENat)) := by
  rw [weightedSize_eq classify step accept start weights hw]
  exact languageSize_correct _

def weightedSizeWithout (weights : C → Nat) (excluded : List (List A)) : Option Nat :=
  (weightedSize step accept start weights).map fun n => n -
    removedCount (classifiedDFA classify step accept start) excluded

theorem weightedSizeWithout_correct (weights : C → Nat) (hw : weights = weight classify)
    (excluded : List (List A)) :
    (((classifiedDFA classify step accept start).accepts : Set (List A)) \
      {word | word ∈ excluded}).encard =
      (weightedSizeWithout classify step accept start weights excluded).elim ⊤ (fun n => (n : ENat)) := by
  unfold weightedSizeWithout
  rw [weightedSize_eq classify step accept start weights hw]
  exact languageSizeWithout_correct _ excluded

end ContextCalculus.OWL.Datatypes.FiniteDFA

#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.weightedFixedCount_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSize_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSizeWithout_correct
