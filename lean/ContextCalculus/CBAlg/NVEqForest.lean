import ContextCalculus.CBAlg.EqForest
import ContextCalculus.CBAlg.NonVacuity

/-!
# Non-vacuity of `EqForest`

The context structure `est` of `NonVacuity` (`⊤ ⊑ ∃r`, twice, the two
successors equal) has no context without a predecessor in the sense of
`ShapeF` (`est_shapeF`).  Its context `true`, started with the interface
`r(y, x)`, `A(y)` (what a ground parent `o` with `A(o)` and the edge
`r(o, f(o))` gives), meets `start_facts`' hypotheses (`j0_int`, `j0_hyp`), so
`tree_facts` gives the facts at every node below it (**`nv_tree_facts`**),
and the start node's local model has `r(y, x)` (**`nv_start_iface`**).
-/

namespace ContextCalculus.CBAlg.NonVacuity.EqGlobalNV

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg EqGlobal

/-- The interface values from a ground parent: `r(y, x)` and `A(y)`. -/
def J0 : PS (Fin 1) (Fin 1) → EqGlobal.LT EF → Prop := fun q t =>
  (q = .i 0 ∧ t = some .y) ∨ (q = .c 0 ∧ t = some .y)

theorem est_shapeF : ShapeF est efr (fun _ => elr) := by
  have h := est_shape
  refine ⟨h.frInj, h.ord, fun v c hc q' t ht => ?_, fun v a ha => ?_, h.eqF, h.noSelf⟩
  · rcases eS_neg hc ht with ⟨-, h'⟩ | ⟨-, h'⟩ <;> simp only [EqPred.MA.p.injEq] at h' <;>
      obtain ⟨rfl, rfl⟩ := h' <;> trivial
  · cases v
    · simp only [est, ecore, Finset.mem_singleton] at ha
      subst ha
      exact ⟨trivial, fun q' t he => by
        simp only [EqPred.MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [SelfP]⟩
    · simp [est, ecore] at ha

theorem j0_int : ∀ c ∈ est.S true, (∀ a ∈ c.neg ∪ c.pos, EqPred.lev (trk efr) a < 2) →
    c.sat (EqPred.val id J0) := by
  intro c hc hlev
  simp only [est, eS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have := hlev (.p (.o 0) (some (.f 0))) (by simp [eU]); simp [EqPred.lev, trk, efr] at this
  · have := hlev (.p (.o 0) (some (.f 1))) (by simp [eU]); simp [EqPred.lev, trk, efr] at this
  · have := hlev (.e (some (.f 1)) (some (.f 0))) (by simp [eE]); simp [EqPred.lev, trk, efr] at this
  · intro h; exact ⟨.p (.i 0) (some .y), by simp [eH], h _ (by simp [eH])⟩
  · intro h; exact ⟨.p (.c 0) (some .y), by simp [eHy], h _ (by simp [eHy])⟩

theorem j0_hyp : ∀ q' t, trk efr t < 2 → ¬ SelfP q' t → J0 q' t →
    EqPred.Subsumed (hypC (.p q' t)) (est.S true) := by
  intro q' t _ _ h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨eH, by simp [est, eS], by simp [eH, hypC], by simp [eH, hypC]⟩
  · exact ⟨eHy, by simp [est, eS], by simp [eHy, hypC], by simp [eHy, hypC]⟩

/-- **The facts hold at every node below the start node.** -/
theorem nv_tree_facts : ∀ w v' nf J,
    nodeFrom est efr (fun _ => elr) (true, localM est efr (fun _ => elr) true 2 J0) w =
      some (v', nf, J) →
    FactsF est efr (fun _ => elr) (true, localM est efr (fun _ => elr) true 2 J0) w v' nf J :=
  tree_facts (O := eO) est_closed est_shapeF j0_int j0_hyp

/-- The start node's local model has the interface atom `r(y, x)`. -/
theorem nv_start_iface : (localM est efr (fun _ => elr) true 2 J0).2 (.i 0) (some .y) := by
  have hex : ∃ nf J, LocalOK est efr (fun _ => elr) true 2 J0 nf J :=
    EqPred.pred_model elr_ord (fun c hc a b hab => (est_shapeF.eqF true c hc a b hab).2.2)
      (fun c hc q' t ht => by
        have := est_shapeF.bodyI true c hc q' t ht
        rcases t with _ | _ | j
        · show 1 < 2; omega
        · show 0 < 2; omega
        · exact this.elim) (est_closed.eq true) j0_int
  obtain ⟨-, -, -, hj, -⟩ := localM_spec est efr (fun _ => elr) hex
  exact (hj (.i 0) (some .y) (by show 0 < 2; omega)).2 (Or.inl ⟨rfl, rfl⟩)

end ContextCalculus.CBAlg.NonVacuity.EqGlobalNV
