import ContextCalculus.SRIQN.ProjectedDataReduction

namespace ContextCalculus.SRIQN.Proc.DataProjectionTests
open SRIQD.Proc
private def allForms : SRIQD.Ontology (Fin 4) (Fin 1) (Fin 1) (Fin 1) :=
  [.dEx 0 0 [0] [],.dAll 1 0 [(0,false)],.dAtLeast 0 1 0 [0] [],
   .dAtMost 1 0 0 [0] [],.dSub 0 0,.obj (.gci [3] [2])]
private def zeroCard (_ : Finset (Fin 1)) : Option Nat := some 0
private def oneCard (_ : Finset (Fin 1)) : Option Nat := some 1
private def infiniteCard (_ : Finset (Fin 1)) : Option Nat := none
private def projectedBits (card : Finset (Fin 1) → Option Nat) : Bool :=
  (allTypes 4).all fun t =>
    dataSatB allForms card (t ∩ SRIQD.Proc.DataProjection.subjects allForms) == dataSatB allForms card t
#guard SRIQD.Proc.DataProjection.names allForms == [0,1]
#guard (SRIQD.Proc.DataProjection.patterns allForms).length == 4
#guard projectedBits zeroCard
#guard projectedBits oneCard
#guard projectedBits infiniteCard
#guard !dataSatB allForms zeroCard {0}
#guard dataSatB allForms oneCard {0}
#guard !dataSatB allForms oneCard {0,1}
#guard dataSatB allForms oneCard {1,2,3}
#guard (SRIQD.Proc.DataProjection.patterns ([] : SRIQD.Ontology (Fin 132) (Fin 1) (Fin 1) (Fin 1))).length == 1

private def bad : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3),.base (.gci [0,3] [])]
private def good : Ontology (Fin 5) (Fin 1) :=
  [.nom 0,.nom 1,.base (.gci [0] [2]),.base (.exRight 2 (.pos 0) 1),
    .base (.allRight 1 (.inv 0) 3)]
#guard NominalFacts.prepareCached bad == NominalFacts.prepare bad
#guard NominalFacts.prepareCached good == NominalFacts.prepare good
#guard !consistentGeneralNShared bad none
#guard consistentGeneralNShared good none
private def roleClash : Ontology (Fin 6) (Fin 2) :=
  [.nom 0,.nom 1,.base (.exRight 0 (.pos 0) 1),.base (.chain [.pos 0] (.pos 1)),
    .base (.allRight 1 (.inv 1) 2),.base (.gci [0,2] [])]
#guard Clause.base (.gci [] []) ∉ NominalFacts.prepareCached roleClash
#guard Clause.base (.gci [] []) ∈ NominalFacts.prepareRoles roleClash
#guard !consistentGeneralNWithRoles roleClash none
#guard !consistentLoopFreeGeneralNWithRoles roleClash [.pos 0] none
private def roleGood : Ontology (Fin 6) (Fin 2) :=
  [.nom 0,.nom 1,.base (.exRight 0 (.pos 0) 1),.base (.chain [.pos 0] (.pos 1)),
    .base (.allRight 1 (.inv 1) 2)]
#guard Clause.base (.gci [] []) ∉ NominalFacts.prepareRoles roleGood
#guard consistentGeneralNWithRoles roleGood none
end ContextCalculus.SRIQN.Proc.DataProjectionTests
