import ContextCalculus.CBAlg.GroundEqRunN
import ContextCalculus.CBAlg.NVGroundEqEntail

/-!
# Non-vacuity of `GroundEqRunN.km_eq_run_entails_iffN`

The run `qK` of `NVGroundEqEntail` (one individual): `SymMono` and
`OwnerMajor` hold trivially (no two individuals to compare), so
**`nv_km_eq_run_entailsN`**: `km_eq_run_entails_iffN` applies and the
saturated ground state has the empty clause.  (`km_eq_run_consistent_iffN`
is witnessed with role assertions and a merge through
`GroundEqRoute.NVM.nv_eq_run_m`.)
-/

namespace ContextCalculus.CBAlg.GroundEqRunN.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred GroundEq GroundEqKM GroundEqC
  GroundEqSound GroundEqRun GroundEqForest.NV NonVacuity.EqGlobalNV NonVacuity GroundEqModel.NVY
  GroundEqEntail EqGlobal EqProc GroundEqEntail.NV GroundEqNK GroundEqNOwner

theorem qK_sym : SymMono qK.tr qK.lr := by
  intro u R o o' q q' _ _ h
  rw [Subsingleton.elim o' o] at h
  exact absurd h (lt_irrefl _)

theorem qK_owner : OwnerMajor qK.tr := by
  intro k j o o' h
  rw [Subsingleton.elim o o'] at h
  exact absurd h (lt_irrefl _)

attribute [local irreducible] ksat runK

/-- **The entailment readout without a run hypothesis applies.** -/
theorem nv_km_eq_run_entailsN : PClause.bot ∈ (ksat qK).1 := by
  have h := km_eq_run_entails_iffN (K := qK) (O := qO) (A := [.c 0 (.i 0)]) (B := 0) (N := 1)
    (a := 0) qK_wf gY_ord qK_sym qK_owner (lrC := fun _ => ylr) ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
    (fun _ => ylr_ord) (fun oc hoc p hp => by
      simp only [qK, qP, qO, qCl, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hoc
      rcases hoc with rfl | rfl | rfl | rfl <;> simp at hp)
    rfl rfl (fun oc hoc x hx => by
      simp only [qO, List.mem_cons, List.not_mem_nil, or_false] at hoc
      rcases hoc with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> simp [GroundEqEntail.conOf])
    (fun x hx t he => by
      simp only [List.mem_singleton] at hx; subst hx
      exact absurd (GA.c.inj he).1 (by decide)) (by decide)
  exact h.1 (fun D I ind hM => hM.2 _ (List.mem_singleton_self _))

end ContextCalculus.CBAlg.GroundEqRunN.NV
