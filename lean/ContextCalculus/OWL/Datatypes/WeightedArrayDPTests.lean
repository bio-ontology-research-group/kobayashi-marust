import ContextCalculus.OWL.Datatypes.WeightedArrayDP
import ContextCalculus.OWL.Datatypes.StringLengthCounters

/-! Regression call sites compiled with the array replacement in scope. -/
namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

def tokenArrayRuntime (n : Nat) : Nat :=
  weightedDP tokenWeights Token.step Token.accept n 0

def languageArrayRuntime (n : Nat) : Nat :=
  weightedDP languageWeights Language.step Language.accept n 0

theorem tokenArrayRuntime_eq : tokenArrayRuntime = tokenCount := rfl
theorem languageArrayRuntime_eq : languageArrayRuntime = languageCount := rfl

example : weightedDPArray tokenWeights Token.step Token.accept 0 0 = 1 := by decide +kernel
example : weightedDPArray languageWeights Language.step Language.accept 0 0 = 0 := by decide +kernel
example : weightedDPArray tokenWeights Token.step Token.accept 1 0 = 1112029 := by decide +kernel
example : weightedDPArray languageWeights Language.step Language.accept 1 0 = 52 := by decide +kernel

#eval show IO Unit from do
  unless tokenArrayRuntime 3 == 1112029 ^ 2 * 1112030 do
    throw (IO.userError "token length-three count mismatch")
  unless languageArrayRuntime 3 == 52 ^ 3 + 52 * 62 do
    throw (IO.userError "language length-three count mismatch")
  unless tokenArrayRuntime 16 > 0 && languageArrayRuntime 16 > 0 do
    throw (IO.userError "length-sixteen counters unexpectedly empty")
  IO.println "array counter runtime: exact length-three counts and length-sixteen positive controls passed"

end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.tokenArrayRuntime_eq
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.languageArrayRuntime_eq
