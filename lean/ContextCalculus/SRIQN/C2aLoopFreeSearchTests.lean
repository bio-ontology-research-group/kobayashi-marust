import ContextCalculus.SRIQN.C2aLoopFreeSearch

namespace ContextCalculus.SRIQN.Proc

def allTrue43 : Ontology (Fin 43) (Fin 1) :=
  .nom 0 :: (List.finRange 43).map (fun a => .base (.gci [] [a]))
def forcedLoop43 : Ontology (Fin 43) (Fin 1) :=
  allTrue43 ++ [.base (.exRight 0 (.pos 0) 0)]

#guard decide (IsALCHOIQ forcedLoop43 ∧ IsC2a forcedLoop43)
#guard searchLoopFreeSmall allTrue43 [.pos 0]
#guard searchLoopFreeSmall forcedLoop43 []
#guard !(searchLoopFreeSmall forcedLoop43 [.pos 0])
#guard !(searchLoopFreeSmall forcedLoop43 [.inv 0])

end ContextCalculus.SRIQN.Proc
