import ContextCalculus.SRIQN.SupportedConcepts

/-! Concept support includes every concept-bearing position, not only GCIs.
Unused names receive explicit false defaults before core-type enumeration. -/
namespace ContextCalculus.SRIQN.Support.Tests

def sample : Ontology (Fin 12) (Fin 1) :=
  [.nom 0, .base (.gci [1] [2]), .base (.exRight 3 (.pos 0) 4),
   .base (.allRight 5 (.pos 0) 6), .base (.atLeast 7 2 (.pos 0) 8),
   .base (.atMost 9 1 (.pos 0) 10), .base (.chain [.pos 0] (.pos 0))]

example : names sample = ({0,1,2,3,4,5,6,7,8,9,10} : Finset (Fin 12)) := by decide +kernel
example : unused sample = [11] := by decide +kernel
example : noms (restrictSupport sample) = [0] := by decide +kernel
example : SRIQ.Closed (basePart sample) {11} := by decide +kernel
example : ¬ SRIQ.Closed (basePart (restrictSupport sample)) {11} := by decide +kernel
example : SRIQ.Closed (basePart (restrictSupport sample)) {0} := by decide +kernel
example : ¬ SRIQ.Closed (basePart (restrictSupport sample)) {1} := by decide +kernel
example : SRIQ.Closed (basePart (restrictSupport sample)) {1,2} := by decide +kernel

example (O : Ontology (Fin 81) (Fin 2)) :
    ConsistentN (restrictSupport O) ↔ ConsistentN O := consistent_restrictSupport O
example (O : Ontology (Fin 81) (Fin 2)) (lam : List (SRI.RoleT (Fin 2))) :
    LoopFreeConsistentN (restrictSupport O) lam ↔ LoopFreeConsistentN O lam :=
  loopFreeConsistent_restrictSupport O lam

end ContextCalculus.SRIQN.Support.Tests
#print axioms ContextCalculus.SRIQN.Support.isALCHOIQ_restrictSupport
#print axioms ContextCalculus.SRIQN.Support.noms_restrictSupport
