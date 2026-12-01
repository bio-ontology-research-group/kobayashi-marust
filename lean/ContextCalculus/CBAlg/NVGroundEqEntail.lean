import ContextCalculus.CBAlg.GroundEqEntail
import ContextCalculus.CBAlg.NVGroundEqY
import ContextCalculus.CBAlg.NVGroundEqRun

/-!
# Non-vacuity of `GroundEqEntail`

Concepts `A = 0`, `N = 1`.  `O` is `eO` over two concepts (`⊤ ⊑ ∃r` twice,
the two successors equal), the ABox `A(o)`, the query `A(o)`.  The run `qK`
on `O` with `A(x) ∧ N(x) → ⊥` and `A(o)`, `N(o)` (successor contexts run with
the rank `ylr`, every successor sent to the context `true`) is well formed
(`qK_wf`), and **`nv_km_eq_run_entails`**: `km_eq_run_entails_iff` applies,
and since `A(o)` is entailed, the saturated ground state has the empty
clause.
-/

namespace ContextCalculus.CBAlg.GroundEqEntail.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred GroundEq GroundEqKM GroundEqC
  GroundEqSound GroundEqRun GroundEqForest.NV NonVacuity.EqGlobalNV NonVacuity GroundEqModel.NVY
  GroundEqEntail EqGlobal EqProc

def qO : List (OClauseE EF (Fin 2) (Fin 1)) :=
  [⟨[], [.out 0 (.f 0)], [], []⟩, ⟨[], [.out 0 (.f 1)], [], []⟩, ⟨[], [], [(.f 1, .f 0)], []⟩]

def qP : SetupE EF (Fin 2) (Fin 1) Bool :=
  ⟨qO ++ [qCl 0 1], efr, fun _ c a => PMax ylr c a, fun _ c l => IsMax ylr c l, fun _ => ∅,
    fun v => v = false, fun _ _ _ _ => true⟩

def qK : KSetup EF (Fin 2) (Fin 1) (Fin 1) Bool :=
  ⟨qP, [.c 0 (.i 0)] ++ [.c 1 (.i 0)], gtr3, glrY, fun _ _ _ _ => true⟩

theorem qP_wf : qP.WF := by
  refine ⟨fun oc hoc => ?_, Fin.val_injective, fun _ _ _ h => h.1, fun _ _ _ h => h.1,
    fun v a ha => by simp [qP] at ha, fun v _ a ha => by simp [qP] at ha,
    fun _ _ _ _ => by simp [qP], fun _ _ _ _ => by simp [qP]⟩
  simp only [qP, qO, qCl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [OA.term?, OA.hasF]

theorem qK_wf : qK.WF := by
  refine ⟨qP_wf, fun _ _ _ _ => by simp [qK, qP], GroundEqRun.NV.gtr3_inj, glow3,
    fun a ha => ?_, fun _ _ _ _ => by simp [qK, qP]⟩
  simp only [qK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl <;> trivial

attribute [local irreducible] ksat runK

/-- **The entailment readout applies**: `A(o)` follows from `A(o)`, so KM's
saturated ground state for the extended input has the empty clause. -/
theorem nv_km_eq_run_entails : PClause.bot ∈ (ksat qK).1 := by
  have h := km_eq_run_entails_iff (K := qK) (O := qO) (A := [.c 0 (.i 0)]) (B := 0) (N := 1)
    (a := 0) qK_wf (fun x hx => by
      simp only [qK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, 0, rfl⟩
      · exact ⟨1, 0, rfl⟩) gY_ord (lrC := fun _ => ylr) ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
    (fun _ => ylr_ord) (fun oc hoc p hp => by
      simp only [qK, qP, qO, qCl, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hoc
      rcases hoc with rfl | rfl | rfl | rfl <;> simp at hp)
    rfl rfl (fun oc hoc x hx => by
      simp only [qO, List.mem_cons, List.not_mem_nil, or_false] at hoc
      rcases hoc with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> simp [conOf])
    (fun x hx t he => by
      simp only [List.mem_singleton] at hx; subst hx
      exact absurd (GA.c.inj he).1 (by decide)) (by decide)
  exact h.1 (fun D I ind hM => hM.2 _ (List.mem_singleton_self _))

end ContextCalculus.CBAlg.GroundEqEntail.NV
