import ContextCalculus.SRIQN.NominalFactClosure

namespace ContextCalculus.SRIQN.NominalFacts
private def inverseClash : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3),.base (.gci [0,3] [])]
private def inverseOK : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3)]
private def lowerOK : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.atLeast 0 1 (.pos 0) 1)]
private def noLower : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.atLeast 0 0 (.pos 0) 1)]

#guard closure inverseClash 0 == ∅
#guard Fact.pos 0 0 ∈ closure inverseClash 1
#guard Fact.pos 0 2 ∈ closure inverseClash 2
#guard Fact.edge 0 1 (.pos 0) ∈ closure inverseClash 3
#guard Fact.edge 1 0 (.inv 0) ∈ closure inverseClash 4
#guard Fact.pos 0 3 ∈ closure inverseClash 5
#guard Fact.neg 0 0 ∈ closure inverseClash 6
#guard Fact.pos 0 3 ∈ closure inverseOK 8
#guard Fact.neg 0 0 ∉ closure inverseOK 8
#guard Fact.edge 0 1 (.pos 0) ∈ closure lowerOK 3
#guard Fact.edge 0 1 (.pos 0) ∉ closure noLower 3
#guard closure ([] : Ontology (Fin 5) (Fin 1)) 8 == ∅
end ContextCalculus.SRIQN.NominalFacts
