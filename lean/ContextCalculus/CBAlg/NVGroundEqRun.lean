import ContextCalculus.CBAlg.GroundEqRun
import ContextCalculus.CBAlg.NVGroundEqModel

/-!
# Non-vacuity of `GroundEqRun`

KM's run on the ontology `eO` of `NonVacuity` (`⊤ ⊑ ∃r` twice, the two
successors equal: the head equation `f₁(x) ≈ f₀(x)` fires in the ground
context) with the ABox `A(o)`: the successor contexts are run by `eP`
(`EqProc`'s run of `NonVacuity`), the successor of every `(o, k)` is `eP`'s
context `true`, KM's ground order is `glr3` over `gtr3`.  The setup is
well formed (`kE_wf`), and **`nv_km_eq_run`**: `km_eq_run_conc_consistent_iff`
applies, and since the joined model of `nv_km_eq_model` is a model of `eO`
with `A(o)`, KM's saturated ground state has no empty clause.
-/

namespace ContextCalculus.CBAlg.GroundEqRun.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound GroundEqForest.NV
  NonVacuity.EqGlobalNV NonVacuity GroundEqRun

def kE : KSetup EF (Fin 1) (Fin 1) (Fin 1) Bool := ⟨eP, [.c 0 (.i 0)], gtr3, glr3, fun _ _ _ _ => true⟩

theorem gtr3_inj : Function.Injective gtr3 := by
  intro a b h
  rcases a with a | ⟨k, o⟩ <;> rcases b with b | ⟨k', o'⟩ <;> simp only [gtr3] at h
  · exact congrArg GT.i (Subsingleton.elim a b)
  · omega
  · omega
  · have hk : k = k' := Fin.ext (by omega)
    rw [hk, Subsingleton.elim o o']

theorem kE_wf : kE.WF := by
  refine ⟨eP_wf, fun _ _ _ _ => by simp [kE, eP], gtr3_inj, glow3, fun a ha => ?_,
    fun _ _ _ _ => by simp [kE, eP, ecore]⟩
  simp only [kE, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; trivial

/-- **KM's run with equality on `eO` and `A(o)`**: the end-to-end readout
applies, and the saturated ground state has no empty clause. -/
theorem nv_km_eq_run : (ConsistentK eO kE.A ↔ PClause.bot ∉ (ksat kE).1) ∧
    PClause.bot ∉ (ksat kE).1 := by
  have h := km_eq_run_conc_consistent_iff kE_wf (fun a ha => by
      simp only [kE, List.mem_cons, List.not_mem_nil, or_false] at ha
      exact ⟨0, 0, ha⟩) gS3_ord eP_compat (fun _ => elr_ord) eO_ineq
  refine ⟨h, h.1 ?_⟩
  obtain ⟨D, I, ind, hM, hA⟩ := GroundEqModel.NV.nv_km_eq_model
  refine ⟨D, I, ind, hM, fun a ha => ?_⟩
  simp only [kE, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; exact hA

end ContextCalculus.CBAlg.GroundEqRun.NV
