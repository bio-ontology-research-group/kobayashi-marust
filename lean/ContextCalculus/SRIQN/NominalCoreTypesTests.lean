import ContextCalculus.SRIQN.C2aLoopFreeNominalCore

namespace ContextCalculus.SRIQN.Proc

def nominalImp : SRIQ.Ontology (Fin 3) (Fin 0) := [.gci [0] [1]]
def nominalClash : SRIQ.Ontology (Fin 3) (Fin 0) := [.gci [0] []]
def nominalLoop : Ontology (Fin 2) (Fin 1) :=
  [.nom 0,.base (.gci [0] [1]),.base (.exRight 0 (.pos 0) 0)]

#guard (closedTypes (nominalCoreB nominalImp [0])).length == 2
#guard (closedTypes (nominalCoreB nominalImp [])).length == (closedTypes nominalImp).length
#guard (closedTypes (nominalCoreB nominalClash [0])).isEmpty
#guard funsNominalClosedAny nominalImp [0] 1 (fun ty => decide (0 ∈ ty 0 ∧ 1 ∈ ty 0))
#guard !(funsNominalClosedAny nominalClash [0] 1 (fun _ => true))
#guard decide (IsALCHOIQ nominalLoop ∧ IsC2a nominalLoop)
#guard searchC2aNominalCore nominalLoop
#guard searchC2aLoopFreeNominalCore nominalLoop []
#guard !(searchC2aLoopFreeNominalCore nominalLoop [.pos 0])

end ContextCalculus.SRIQN.Proc
