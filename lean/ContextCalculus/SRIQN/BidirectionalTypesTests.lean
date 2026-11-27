import ContextCalculus.SRIQN.BidirectionalTypes

namespace ContextCalculus.SRIQN.Proc
private def dualB : SRIQ.Ontology (Fin 4) (Fin 0) :=
  [.gci [] [0,0],.gci [0,1,1] [],.gci [2] [1,1],.gci [3] [2]]
#guard forcePositiveB dualB ∅ Finset.univ 0
#guard forceNegativeB dualB {0} Finset.univ 1
#guard forceNegativeB dualB {0} {0,2,3} 2
#guard !forceNegativeB dualB ∅ Finset.univ 1
#guard !forcePositiveB dualB ∅ Finset.univ 1
#guard typeWalkBothAny dualB (List.finRange 4) ∅ (fun t => t == {0})
#guard !typeWalkBothAny dualB (List.finRange 4) ∅ (fun t => decide (1 ∈ t ∨ 2 ∈ t ∨ 3 ∈ t))
#guard (typeWalkBoth dualB (List.finRange 4) ∅) == [{0}]
#guard typeWalkBothAny dualB [0,0,1,1,2,3] ∅ (fun t => t == {0})
#guard !typeWalkBothAny ([.gci [] [0],.gci [0] []] : SRIQ.Ontology (Fin 4) (Fin 0))
  (List.finRange 4) ∅ (fun _ => true)
-- Every callback checks equality against the previous semantics on this finite fixture.
#guard (allTypesN 4).all (fun target =>
  typeWalkBothAny dualB (List.finRange 4) ∅ (fun t => t == target) ==
    (typeWalkUnits dualB (List.finRange 4) ∅).any (fun t => t == target))
end ContextCalculus.SRIQN.Proc
