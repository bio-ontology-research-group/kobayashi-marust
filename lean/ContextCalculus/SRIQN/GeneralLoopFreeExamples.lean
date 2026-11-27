import ContextCalculus.SRIQN.GeneralLoopFreeProcedure
import ContextCalculus.SRIQN.GeneralProcedureExamples

namespace ContextCalculus.SRIQN.GeneralLoopFreeExamples
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQN.Proc

def forcedLoop : Ontology (Fin 1) (Fin 1) := [.nom 0, .base (.exRight 0 (.pos 0) 0)]

def singleLoop : Interp Unit (Fin 1) (Fin 1) := ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem forcedLoop_shape : IsALCHOIQ forcedLoop := by
  intro body role h
  simp [basePart, forcedLoop] at h

theorem forcedLoop_consistent : ConsistentN forcedLoop := by
  refine ⟨Unit, inferInstance, singleLoop, ?_⟩
  intro cl hc
  simp only [forcedLoop, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨(), fun y => by cases y; simp [singleLoop]⟩
  · exact fun _ _ => ⟨(), trivial, trivial⟩

theorem forcedLoop_not_loopFree : ¬ LoopFreeConsistentN forcedLoop [.pos 0] := by
  rintro ⟨D, hD, I, hI, hfree⟩
  obtain ⟨x, hx⟩ := hI (.nom 0) (by simp [forcedLoop])
  obtain ⟨y, hxy, hy⟩ := hI (.base (.exRight 0 (.pos 0) 0)) (by simp [forcedLoop]) x ((hx x).2 rfl)
  have heq := (hx y).1 hy
  subst y
  exact hfree (.pos 0) (by simp) x hxy

theorem forcedLoop_ordinary_accepts : searchGeneralN forcedLoop = true :=
  (searchGeneralN_iff forcedLoop_shape).2 forcedLoop_consistent

theorem forcedLoop_constrained_refuses : searchLoopFreeGeneralN forcedLoop [.pos 0] = false := by
  cases h : searchLoopFreeGeneralN forcedLoop [.pos 0]
  · rfl
  · exact (forcedLoop_not_loopFree ((searchLoopFreeGeneralN_iff forcedLoop_shape _).1 h)).elim

theorem infiniteChain_loopFree : LoopFreeConsistentN GeneralExamples.infiniteChain [.pos 0] := by
  refine ⟨Nat, inferInstance, GeneralExamples.natChain, GeneralExamples.natChain_models, ?_⟩
  intro R hR x hx
  simp only [List.mem_singleton] at hR
  subst R
  change x = x + 1 at hx
  omega

theorem infiniteChain_constrained_accepts :
    searchLoopFreeGeneralN GeneralExamples.infiniteChain [.pos 0] = true :=
  (searchLoopFreeGeneralN_iff GeneralExamples.infiniteChain_shape _).2 infiniteChain_loopFree

end ContextCalculus.SRIQN.GeneralLoopFreeExamples

#print axioms ContextCalculus.SRIQN.GeneralLoopFreeExamples.forcedLoop_constrained_refuses
#print axioms ContextCalculus.SRIQN.GeneralLoopFreeExamples.infiniteChain_constrained_accepts
