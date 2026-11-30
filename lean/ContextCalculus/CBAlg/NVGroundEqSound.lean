import ContextCalculus.CBAlg.GroundEqSound
import ContextCalculus.CBAlg.NVGroundEqY

/-!
# Non-vacuity of `GroundEqSound`

The state of `NVGroundEqY` (`A ⊑ ∃r.B`, `B ⊑ ∃r⁻.⊤`, `Functional(r⁻)`, ABox
`A(o)`; KM's ground units `A(o)`, `r(o, f₀(o))`, `B(f₀(o))`) is sound: the
ABox unit by `aboxK_valid`, the other two by `hypResK_valid` at `o`
(`kY_valid`).  **`nv_km_eq_consistent`**: `km_eq_consistent_iff` applies and
reads consistency off the state.
-/

namespace ContextCalculus.CBAlg.GroundEqSound.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqForest.NV
  NonVacuity.EqGlobalNV NonVacuity GroundEqModel.NVY GroundEqSound

/-- The ABox `A(o)`. -/
def aY0 : List (GA EF (Fin 2) (Fin 1) (Fin 1)) := [.c 0 (.i 0)]

theorem kY_valid : ∀ c ∈ KSY, ValidK yO aY0 c := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := KSY_mem.1 hc
  have hA : ValidK yO aY0 ⟨∅, {.a (.c 0 (.i 0))}⟩ := aboxK_valid (by simp [aY0])
  simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hA
  · refine validK_of_sub (hypResK_valid gtr3 (oc := ⟨[.cx 0], [.out 0 (.f 0)], [], []⟩)
      (by simp [yO]) 0 (fun _ => .i 0) (fun _ => ⟨∅, {.a (.c 0 (.i 0))}⟩)
      (fun a ha => by simp at ha; subst ha; exact hA)) ?_ ?_
    · simp [hypResK]
    · intro z hz; simp [hypResK, instG, f0] at hz ⊢; exact hz
  · refine validK_of_sub (hypResK_valid gtr3 (oc := ⟨[.cx 0], [.cn 1 (.f 0)], [], []⟩)
      (by simp [yO]) 0 (fun _ => .i 0) (fun _ => ⟨∅, {.a (.c 0 (.i 0))}⟩)
      (fun a ha => by simp at ha; subst ha; exact hA)) ?_ ?_
    · simp [hypResK]
    · intro z hz; simp [hypResK, instG, f0] at hz ⊢; exact hz

/-- **The readout applies to the state with a successor merged into its
predecessor individual**: the ontology and the ABox are consistent. -/
theorem nv_km_eq_consistent : ConsistentK yO aY0 ∧ (ConsistentK yO aY0 ↔ PClause.bot ∉ KSY) := by
  have h := km_eq_consistent_iff (Ctx := Bool) (st := stY) (fr := efr) (lrC := fun _ => ylr)
    (gsucc := gsuccY) gY_ord glow3 kY_closed kY_hyp (fun _ => kY_shape) kY_local kY_forest
    yS_shapeF yS_closed yO_guarded yO_ineq kY_valid (fun a ha => by
      simp only [aY0, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact ⟨trivial, ⟨∅, {.a (.c 0 (.i 0))}⟩, KSY_mem.2 ⟨_, by simp [xsY], rfl⟩, by simp, by simp⟩)
  exact ⟨h.2 kY_shape.nobot, h⟩

end ContextCalculus.CBAlg.GroundEqSound.NV
