import ContextCalculus.CBAlg.GroundEqRole
import ContextCalculus.CBAlg.NVGroundEqRun

/-!
# Non-vacuity of `GroundEqRole`

KM's run on `eO` of `NonVacuity` (`⊤ ⊑ ∃r` twice, the two successors equal)
with the ABox `A(o)`, `r(o, o)` (a role fact between individuals, outside
`km_eq_run_conc_consistent_iff`): `kR`, `kR_wf`.  `eO`'s only head equation
is `f₁(x) ≈ f₀(x)` (`eO_heqSk`), so the run never merges two individuals
(`skEq_runK`), and **`nv_noind`**: the hypothesis of
`km_eq_run_noind_consistent_iff` holds on KM's saturated ground state.
**`nv_km_eq_run_role`**: the readout applies, and with a one-point model of
`eO`, `A(o)`, `r(o, o)` the saturated ground state has no empty clause.
-/

namespace ContextCalculus.CBAlg.GroundEqRole.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound GroundEqForest.NV
  NonVacuity.EqGlobalNV NonVacuity GroundEqRun GroundEqRun.NV GroundEqRole

def kR : KSetup EF (Fin 1) (Fin 1) (Fin 1) Bool :=
  ⟨eP, [.c 0 (.i 0), .r 0 (.i 0) (.i 0)], gtr3, glr3, fun _ _ _ _ => true⟩

theorem kR_wf : kR.WF := by
  refine ⟨eP_wf, fun _ _ _ _ => by simp [kR, eP], gtr3_inj, glow3, fun a ha => ?_,
    fun _ _ _ _ => by simp [kR, eP, ecore]⟩
  simp only [kR, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> trivial

/-- The ABox has a role fact, so the concept-assertion theorem does not
apply. -/
theorem nv_not_conc : ¬ ∀ a ∈ kR.A, ∃ B o, a = .c B (.i o) := by
  intro h
  obtain ⟨B, o, h⟩ := h (.r 0 (.i 0) (.i 0)) (by simp [kR])
  cases h

theorem eO_heqSk : HeqSk kR.P.O := by
  intro oc hoc p hp
  simp only [kR, eP, eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl <;> simp at hp
  subst hp; exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-- **The hypothesis of `km_eq_run_noind_consistent_iff` holds.** -/
theorem nv_noind : NoIndK (ksat kR).1 := noind_of_skEq (skEq_runK kR_wf eO_heqSk _)

/-- **KM's run with a role fact**: the readout applies without `KLocal`, and
the saturated ground state has no empty clause. -/
theorem nv_km_eq_run_role : (ConsistentK eO kR.A ↔ PClause.bot ∉ (ksat kR).1) ∧
    PClause.bot ∉ (ksat kR).1 := by
  have h := km_eq_run_noind_consistent_iff kR_wf gS3_ord eP_compat (fun _ => elr_ord) eO_ineq nv_noind
  refine ⟨h, h.1 ?_⟩
  refine ⟨Unit, ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ => ()⟩, fun _ => (), ?_, ?_⟩
  · intro oc hoc d e _
    simp only [kR, eP, eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl
    · exact Or.inl ⟨_, List.mem_singleton_self _, trivial⟩
    · exact Or.inl ⟨_, List.mem_singleton_self _, trivial⟩
    · exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, rfl⟩)
  · intro a ha
    simp only [kR, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> trivial

end ContextCalculus.CBAlg.GroundEqRole.NV
