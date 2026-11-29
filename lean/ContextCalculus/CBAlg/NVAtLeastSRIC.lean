import ContextCalculus.CBAlg.AtLeastSRIC
import ContextCalculus.CBAlg.NVAtLeastSRI

/-!
# Non-vacuity of `AtLeastSRIC`

The SRIQ probe `t1` of `FrontSRIQ.NV` (`A ⊑ ∃t.∃t.C`, `Trans(t)`, `t ⊑ r`,
`∃r.C ⊑ D`, KM's `__trans__` and `__ria__` families) with the at-least
restriction `D ⊑ ≥ 2 s.C` of `AtLeastSRI.NV`, and the ABox with two complex
class assertions `(∃t.C)(b)`, `(¬D)(a)` and the role assertion `t(a, b)`
(probe `s37_probes/k1`).  The ontology is inconsistent only through the
transitivity of `t`: `a` reaches the `C`-element `f` of `b` in two `t`
steps, so `a ∈ ∃r.C ⊑ D`.

* `nv_not_atomic`: the ABox is outside `AtomicAB`, so `AtLeastSRI` does not
  apply.
* `k_trAdm`, `k_enc`, `k_ab`: the hypotheses of the run theorems that
  change with the asserted concepts' definers.
* `k_incons`: the source is inconsistent.
* `nv_atlSC_bot`: the engine's ground run on `dropNe (kmSGA …)` holds the
  empty clause (from `km_atlSC_abox_run_consistent`).
* `nv_atlSC_entails`: the subsumption theorem instantiates on the same
  instance (every `A ⊑ B` is reported, the ontology being inconsistent).
-/

namespace ContextCalculus.CBAlg.AtLeastSRIC.NV

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

attribute [local irreducible] Ground.gsaturate Ground.grun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround AtLeastSRI FrontSRIQ.NV
  AtLeastSRI.NV

/-- `t(a, b)`, `(∃t.C)(b)`, `(¬D)(a)`. -/
def kAb : ABox N3 N3 (Fin 2) :=
  ⟨[(.ex (.name 0) (.atom 1), 1), (.not (.atom 2), 0)], [(.name 0, 0, 1)]⟩

theorem nv_not_atomic : ¬ AtomicAB sRs kAb := by
  intro h
  obtain ⟨A, hA⟩ := h.1 (.ex (.name 0) (.atom 1), 1) (by simp [kAb])
  cases hA

theorem k_ab : ABoxOK sRs kAb :=
  ⟨by intro p hp; simp [kAb] at hp; rcases hp with rfl | rfl <;> simp [nnf, ConOK, RoleOK],
    by intro p hp; simp [kAb] at hp; subst hp; simp [RoleOK]⟩

theorem k_trAdm : ∀ oc ∈ trGA sIntro sO sRs aX kAb, TrAdm sEncs sRb sRs oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact a_trAdm oc h
  · simp only [kAb, List.flatMap_cons, List.flatMap_nil, List.append_nil, nnf, Bool.not_true, defs,
      List.mem_cons, List.not_mem_nil, or_false, List.nil_append, List.cons_append] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩)
      | (refine Or.inl (fun a ha R hR => ?_)
         simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
         try (rcases ha with rfl | rfl <;> simp [roleOf, cx'] at hR))

theorem k_enc : ∀ e ∈ sEncs, EncOK (trGA sIntro sO sRs aX kAb) sRb e ∧ EncAdm sRb e :=
  fun e he => ⟨encOK_mono (fun _ hc => List.mem_append_left _ hc) (a_enc e he).1, (a_enc e he).2⟩

/-- **The source is inconsistent** (through `Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`). -/
theorem k_incons : ¬ SGConsistentA sO aX sRb kAb [] := by
  rintro ⟨D, I, ind, ⟨⟨⟨hD, -⟩, hR⟩, hcas, hras, -⟩⟩
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e :=
    hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  have hb := hcas (.ex (.name 0) (.atom 1), 1) (by simp [kAb])
  have ha := hcas (.not (.atom 2), 0) (by simp [kAb])
  have hab := hras (.name 0, 0, 1) (by simp [kAb])
  obtain ⟨f, hf, hC⟩ := hb
  have htt : I.role 0 (ind 0) f :=
    hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) (ind 0) (ind 1) f hab hf
  exact ha (h2 _ ⟨f, h3 _ _ htt, hC⟩)

/-- **The engine's ground run on KM's clauses with the asserted concepts'
definers holds the empty clause.** -/
theorem nv_atlSC_bot :
    PClause.bot ∈ (kmGRun (dropNe (kmSGA sIntro sO sRs aX kAb (mkS sEncs))) (trAS (MK := ℕ × ℕ) kAb)
      (namesEX N3 N3) (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true)
      (fun _ _ => False)).1 := by
  by_contra hb
  exact k_incons ((km_atlSC_abox_run_consistent rfl rfl a_atl s_cov s_neg a_cg a_ng k_trAdm k_enc
    s_mirror s_subT s_inv k_ab (fun _ h => h) (fun _ _ _ h _ => h)).2 hb)

/-- **The subsumption theorem instantiates on the same instance.** -/
theorem nv_atlSC_entails :
    let R := kmGRun (dropNe (kmSGA sIntro sO sRs aX kAb (mkS sEncs))) (trAS (MK := ℕ × ℕ) kAb)
      (namesEX N3 N3) (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true) (fun _ _ => False)
    PClause.bot ∈ R.1 ∨ PClause.bot ∈ R.2 (.inl (some (pull _ (.inl (.inl 0))))) ∨
      unitC (.cx (pull _ (.inl (.inl 1)))) ∈ R.2 (.inl (some (pull _ (.inl (.inl 0))))) :=
  (km_atlSC_abox_run_entails rfl rfl a_atl s_cov s_neg a_cg a_ng k_trAdm k_enc s_mirror s_subT
    s_inv k_ab (fun _ h => h) (fun _ _ _ h _ => h) 0 1).1
    (fun D I ind hI => absurd ⟨D, I, ind, hI⟩ k_incons)

end ContextCalculus.CBAlg.AtLeastSRIC.NV
