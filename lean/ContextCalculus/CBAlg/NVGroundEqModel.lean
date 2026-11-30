import ContextCalculus.CBAlg.GroundEqModel
import ContextCalculus.CBAlg.NVGroundEqForest

/-!
# Non-vacuity of `GroundEqModel`

The state of `NVGroundEqForest` (`⊤ ⊑ ∃r` twice with the two successors
equal, one individual with `A(o)`; KM's ground units `r(o, f₀(o))`,
`r(o, f₁(o))`, `f₁(o) ≈ f₀(o)`, `A(o)`; successor context `true` of `est`) is
also closed under Hyper at the individual (`kS3_hyp`) and local
(`kS3_local`), so **`nv_km_eq_model`**: `km_eq_model` gives a model of the
ontology in which `A(o)` and `r(o, o)`-free facts hold.
-/

namespace ContextCalculus.CBAlg.GroundEqModel.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqForest.NV NonVacuity.EqGlobalNV NonVacuity

theorem kS3_hyp : KHypClosed gtr3 glr3 eO KS3 := by
  intro o oc hoc σ prem _ _
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  simp only [eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl
  · refine ⟨⟨∅, {.a (.r 0 (.i 0) f0)}⟩, KS3_mem.2 ⟨_, by simp [xs3], rfl⟩, by simp, ?_⟩
    intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
    simp [hypResK, instG, f0]
  · refine ⟨⟨∅, {.a (.r 0 (.i 0) f1)}⟩, KS3_mem.2 ⟨_, by simp [xs3], rfl⟩, by simp, ?_⟩
    intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
    simp [hypResK, instG, f1]
  · refine ⟨⟨∅, {.e f1 f0}⟩, KS3_mem.2 ⟨_, by simp [xs3], rfl⟩, by simp, ?_⟩
    intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
    simp [hypResK, instTG, oriK, EqFlat.ori, gtr3, f0, f1]

theorem kS3_local : KLocal KS3 := by
  intro c hc x hx
  obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
  simp only [Finset.empty_union, Finset.mem_singleton] at hx
  simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h <;> rw [h] at hx <;> cases hx <;> simp [LocalAtom, f0, f1]

/-- **The joined model exists for the merged-successor state**, and `A(o)`
holds in it. -/
theorem nv_km_eq_model : ∃ (D : Type) (I : Interp EF (Fin 1) (Fin 1) D) (ind : Fin 1 → D),
    ModelE I eO ∧ holdsG I ind (.c 0 (.i 0)) := by
  obtain ⟨D, I, ind, hM, hF⟩ := km_eq_model (O := eO) gS3_ord glow3 kS3_closed kS3_hyp kS3_shape
    kS3_local kS3_forest est_shapeF est_closed eO_guarded eO_ineq
  exact ⟨D, I, ind, hM, hF _ trivial ⟨⟨∅, {.a (.c 0 (.i 0))}⟩, KS3_mem.2 ⟨_, by simp [xs3], rfl⟩,
    by simp, by simp⟩⟩

end ContextCalculus.CBAlg.GroundEqModel.NV
