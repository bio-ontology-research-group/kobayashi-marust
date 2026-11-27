import ContextCalculus.SRIQN.NominalFactPreprocess
import ContextCalculus.SRIQN.C2aLoopFreeNominalCore

namespace ContextCalculus.SRIQN.NominalFacts
private def bad : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3),.base (.gci [0,3] [])]
private def good : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3)]
private def loop : Ontology (Fin 2) (Fin 1) := [.nom 0,.base (.exRight 0 (.pos 0) 0)]

#guard prepareWith bad 0 == bad
#guard Clause.base (.gci [] []) ∈ prepare bad
#guard Clause.base (.gci [] []) ∉ prepare good
#guard noms (prepare good) == noms good
#guard decide (IsALCHOIQ (prepare good) ∧ IsC2a (prepare good))
#guard !Proc.searchC2aNominalCore (prepare bad)
#guard Proc.searchC2aNominalCore (prepare good)
#guard Proc.searchC2aNominalCore (prepare loop)
#guard !Proc.searchC2aLoopFreeNominalCore (prepare loop) [.pos 0]
#guard !Proc.searchC2aLoopFreeNominalCore (prepare loop) [.inv 0]
#guard Proc.searchC2aLoopFreeNominalCore (prepare loop) []
#guard prepare ([] : Ontology (Fin 2) (Fin 1)) == []
end ContextCalculus.SRIQN.NominalFacts
