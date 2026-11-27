import ContextCalculus.SROIQ.AutomatonRankSynthesis
import ContextCalculus.SROIQ.AutomatonRankedTests
import ContextCalculus.SROIQ.RegularLanguageObstacle

/-! Small kernel-evaluated rank-synthesis controls. None evaluates the
exhaustive continuation-state listing or changes production admission. -/

namespace ContextCalculus.SROIQ.Ranked.SynthesisTests

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology)
open AutomatonClosureObstacle

theorem right_accepted : synthesisCheck rightRecursive = true := by decide +kernel
theorem left_accepted : synthesisCheck leftRecursive = true := by decide +kernel
theorem hierarchy_accepted : synthesisCheck Tests.hierarchy = true := by decide +kernel

/-- Recursion pushes only its nonrecursive suffix/prefix, so one slot suffices. -/
theorem right_width : sourceWidth rightRecursive = 1 := by decide +kernel
theorem left_width : sourceWidth leftRecursive = 1 := by decide +kernel
theorem hierarchy_width : sourceWidth Tests.hierarchy = 2 := by decide +kernel

def reflexive : Ontology (Fin 1) (Fin 4) := [.chain [] a]
def transitive : Ontology (Fin 1) (Fin 4) := [.chain [a, a] a]

theorem reflexive_accepted : synthesisCheck reflexive = true := by decide +kernel
theorem transitive_accepted : synthesisCheck transitive = true := by decide +kernel
theorem empty_accepted : synthesisCheck ([] : Ontology (Fin 0) (Fin 0)) = true := by decide +kernel

theorem raw_stack_obstacle_refused : synthesisCheck ontology = false := by decide +kernel
theorem nonregular_language_refused : synthesisCheck RegularLanguageObstacle.ontology = false := by
  decide +kernel

/-- Closure follows from checked synthesis; no state list is evaluated here. -/
theorem right_closed :
    Proc.closedB rightRecursive
      (listing (synthesizedRank rightRecursive) (sourceWidth rightRecursive) a) = true :=
  (synthesized_listing right_accepted a).2

end ContextCalculus.SROIQ.Ranked.SynthesisTests

#print axioms ContextCalculus.SROIQ.Ranked.SynthesisTests.right_accepted
#print axioms ContextCalculus.SROIQ.Ranked.SynthesisTests.hierarchy_accepted
#print axioms ContextCalculus.SROIQ.Ranked.SynthesisTests.nonregular_language_refused
#print axioms ContextCalculus.SROIQ.Ranked.SynthesisTests.right_closed
