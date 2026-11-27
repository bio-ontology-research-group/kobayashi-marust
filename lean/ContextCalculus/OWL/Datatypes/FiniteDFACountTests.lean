import ContextCalculus.OWL.Datatypes.FiniteDFAWeighted

namespace ContextCalculus.OWL.Datatypes.FiniteDFA.Tests

open StringRefinement.Length

def classifyThree (a : Fin 3) : Bool := a == 0
def threeWeights : Bool → Nat := fun c => if c then 1 else 2

theorem threeWeights_correct : threeWeights = weight classifyThree := by
  funext c
  cases c <;> decide +kernel

def exactlyTwoStep (q : Fin 4) (_ : Bool) : Fin 4 :=
  if q = 0 then 1 else if q = 1 then 2 else 3

def exactlyTwoAccept (q : Fin 4) : Bool := q == 2

-- A reachable dead self-loop is not productive. Unequal class multiplicities
-- still count all nine actual words, not four class words.
theorem exactly_two_words :
    weightedSize exactlyTwoStep exactlyTwoAccept 0 threeWeights = some 9 := by decide +kernel

theorem duplicate_excluded_words :
    weightedSizeWithout classifyThree exactlyTwoStep exactlyTwoAccept 0 threeWeights
      [[0, 0], [0, 0], [0], [1, 2]] = some 7 := by decide +kernel

def unreachableStep (q : Fin 3) (_ : Bool) : Fin 3 := if q = 2 then 2 else 1

theorem unreachable_accepting_cycle :
    weightedSize unreachableStep (fun q => q == 2) 0 threeWeights = some 0 := by decide +kernel

theorem productive_cycle_infinite :
    weightedSize (fun (_ : Fin 1) (_ : Bool) => 0) (fun _ => true) 0 threeWeights = none := by
  decide +kernel

theorem finite_removal_preserves_infinity :
    weightedSizeWithout classifyThree (fun (_ : Fin 1) (_ : Bool) => 0) (fun _ => true) 0
      threeWeights [[], [0], [1], [2]] = none := by decide +kernel

def emptyClassifier : Fin 0 → Unit := fun a => Fin.elim0 a

theorem empty_class_weight : (fun _ : Unit => 0) = weight emptyClassifier := by
  funext c
  cases c
  decide +kernel

-- A class-labelled self-loop with zero concrete letters supplies no nonempty word.
theorem empty_alphabet_only_empty_word :
    weightedSize (fun (_ : Fin 1) (_ : Unit) => 0) (fun _ => true) 0 (fun _ => 0) = some 1 := by
  decide +kernel

theorem exact_actual_word_cardinality :
    (classifiedDFA classifyThree exactlyTwoStep exactlyTwoAccept 0).accepts.encard = 9 := by
  rw [weightedSize_correct classifyThree exactlyTwoStep exactlyTwoAccept 0 threeWeights threeWeights_correct,
    exactly_two_words]
  rfl

end ContextCalculus.OWL.Datatypes.FiniteDFA.Tests

#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Tests.exact_actual_word_cardinality
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Tests.duplicate_excluded_words
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Tests.empty_class_weight
