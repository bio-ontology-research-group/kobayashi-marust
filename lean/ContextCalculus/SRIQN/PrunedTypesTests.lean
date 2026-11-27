import ContextCalculus.SRIQN.PrunedTypes

namespace ContextCalculus.SRIQN.Proc

def unitChain43 : SRIQ.Ontology (Fin 43) (Fin 0) :=
  .gci [] [0] :: (List.finRange 42).map fun i =>
    .gci [⟨i.val,by omega⟩] [⟨i.val + 1,by omega⟩]

def unitClash43 : SRIQ.Ontology (Fin 43) (Fin 0) := unitChain43 ++ [.gci [42] []]
def branchSmall : SRIQ.Ontology (Fin 3) (Fin 0) := [.gci [] [0,1],.gci [0,1] []]

#guard (closedTypes unitChain43).length == 1
#guard (closedTypes unitClash43).isEmpty
#guard closedTypesAny unitChain43 (fun t => decide (42 ∈ t))
#guard !(closedTypesAny unitClash43 (fun _ => true))
#guard (closedTypes branchSmall).length == 4
#guard ((allTypesN 3).filter (fun t => decide (SRIQ.Closed branchSmall t))).all
  (fun t => (closedTypes branchSmall).contains t)
#guard (closedTypes branchSmall).all
  (fun t => ((allTypesN 3).filter (fun t => decide (SRIQ.Closed branchSmall t))).contains t)
#guard funsClosedAny branchSmall 2 (fun f => decide (0 ∈ f 0 ∧ 1 ∈ f 1))
#guard !(funsClosedAny unitClash43 1 (fun _ => true))
#guard funsClosedAny unitClash43 0 (fun _ => true)

end ContextCalculus.SRIQN.Proc
