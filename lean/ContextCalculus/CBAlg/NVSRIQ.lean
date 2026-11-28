import ContextCalculus.CBAlg.FrontQG

/-!
# Non-vacuity of the SRIQ end-to-end theorem

Probe `t1` with inverses and a functional role: classes `A C D` = `0 1 2`,
roles `t r s` = `0 1 2`; `A ⊑ ∃t.∃t.C`, `∃r.C ⊑ D`, `t ⊑ r`, `t⁻ ⊑ r⁻`,
`Trans(t)` (and its mirror `Trans(t⁻)`), `Functional(s)`; every role has
its inverse bridges.  The two consumers over `t` get `__trans__` families,
the consumer over `r` a `__ria__` family with **KM's automaton**
(`kmAut` over the representative configuration; the fail-closed flag is
unset, checked by `decide +kernel`).  Every hypothesis of
`km_sriq_enc_entails_iff` holds, and `A ⊑ D` holds in the source, so the
theorem says that one run of the engine's instance derives it.
-/

namespace ContextCalculus.CBAlg.FrontSRIQ.NV

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ EqGlobal
  EqRust EqProc

abbrev N3 := Fin 3

def E2 : Concept N3 N3 := .ex (.name 0) (.atom 1)
def E1 : Concept N3 N3 := .ex (.name 0) E2
def E3 : Concept N3 N3 := .ex (.name 1) (.atom 1)

def sO : List (Axiom N3 N3) :=
  [.sub (.atom 0) (.ex (.name 0) (.ex (.name 0) (.atom 1))), .sub (.ex (.name 1) (.atom 1)) (.atom 2),
    .rsub (.name 0) (.name 1), .rsub (.inv 0) (.inv 1)]

def sX : List (CAx N3 N3) := [.func 2]
def sRs : List N3 := [0, 1, 2]
def sIntro : Concept N3 N3 → Bool := fun _ => true

def sRb : RBox (RSym N3) :=
  ⟨[(.inl 0, .inl 1), (.inr 0, .inr 1)], [(.inl 0, .inl 0, .inl 0), (.inr 0, .inr 0, .inr 0)]⟩

def sNs : RSym N3 → Bool := fun ρ => decide (ρ = .inl 0 ∨ ρ = .inl 1 ∨ ρ = .inr 0 ∨ ρ = .inr 1)

def sAut : Aut (RSym N3) := kmAut (repCfg sRb sNs id) 7 (id (.inl 1))

def sEncs : List (Enc N3 N3) :=
  [.trans [] [qn E2] [qn E1] (.inl 0), .trans [] [.inl 1] [qn E2] (.inl 0),
    .ria [] [.inl 1] [qn E3] (.inl 1) sAut]

theorem sRep_ok : RepOK sRb sNs id :=
  ⟨fun _ => .refl, fun _ => .refl, fun _ => rfl, by decide, by decide⟩

theorem sNc : nc (repCfg sRb sNs id) 7 [] (id (.inl 1)) = true := by decide +kernel

theorem sRb_words : ∀ R w, Gen sRb R w →
    (R = .inl 0 → ∀ U ∈ w, U = .inl 0) ∧ (R = .inr 0 → ∀ U ∈ w, U = .inr 0) := by
  intro R w h
  induction h with
  | base R => exact ⟨fun h U hU => by simp_all, fun h U hU => by simp_all⟩
  | @sub S R w hp _ _ =>
    simp only [sRb, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | @chain r s R w₁ w₂ hp _ _ ih₁ ih₂ =>
    simp only [sRb, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨fun _ U hU => ?_, fun h => absurd h (by decide)⟩
      rcases List.mem_append.1 hU with hU | hU
      · exact ih₁.1 rfl U hU
      · exact ih₂.1 rfl U hU
    · refine ⟨fun h => absurd h (by decide), fun _ U hU => ?_⟩
      rcases List.mem_append.1 hU with hU | hU
      · exact ih₁.2 rfl U hU
      · exact ih₂.2 rfl U hU

theorem letW_t : LetW sRb (.inl 0) [.inl 0] := fun w hw U hU =>
  ⟨.inl 0, List.mem_singleton_self _, by rw [(sRb_words _ w hw).1 rfl U hU]; exact .refl⟩

theorem subR_noin {Rb : RBox (RSym N3)} {a b : RSym N3} (hb : ∀ p ∈ Rb.sub, p.2 ≠ b)
    (h : SubR Rb a b) : a = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
  · exact h.symm
  · exact absurd rfl (hb _ hc)

theorem s_simple : Simple sRb (.inl 2) :=
  simple_of _ (fun c hc hs => by
    have := subR_noin (by decide) hs
    simp only [sRb, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases this)

theorem all_rs (V : RSym N3) : ∃ r ∈ sRs, V = .inl r ∨ V = .inr r := by
  rcases V with r | r <;> exact ⟨r, by fin_cases r <;> decide, by simp⟩

theorem s_trAdm : ∀ oc ∈ Front.tr sIntro sO sRs, TrAdm sEncs sRb sRs oc := by
  intro oc hoc
  simp only [Front.tr, sO, sRs, List.flatMap_cons, List.flatMap_nil, List.append_nil, axClauses,
    nnf, defs, bridges, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, List.nil_append, List.cons_append] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inl ⟨_, List.mem_cons_self .., rfl⟩)
    | exact Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩)
    | exact Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨.inl 0, .inl 1, by simp [sRb], rfl⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨.inr 0, .inr 1, by simp [sRb], rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, rfl, fun _ _ V _ => all_rs V⟩))
    | (refine Or.inl (fun a ha R hR => ?_)
       simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at ha
       subst ha; simp [roleOf, cx'] at hR)

theorem s_tr_mem {oc : OClause (FSym N3 N3) (CSym N3 N3) (RSym N3)}
    (h : oc ∈ Front.tr sIntro sO sRs) : oc ∈ Front.tr sIntro sO sRs := h

theorem s_enc : ∀ e ∈ sEncs, EncOK sIntro sO sRs sRb e ∧ EncAdm sRb e := by
  intro e he
  simp only [sEncs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨⟨?_, by simp [sRb]⟩, letW_t⟩
    simp [Front.tr, sO, axClauses, defs, nnf, consumer, onX, onZ, ratom, cx', E1, E2]
  · refine ⟨⟨?_, by simp [sRb]⟩, letW_t⟩
    simp [Front.tr, sO, axClauses, defs, nnf, consumer, onX, onZ, ratom, cx', E2, qn]
  · have h := enc_ria_km (CN := N3) sRep_ok sNc [] [.inl 1] [qn E3]
    refine ⟨⟨?_, h.2⟩, h.1⟩
    simp [Front.tr, sO, axClauses, defs, nnf, consumer, onX, onZ, ratom, cx', E3, qn]

theorem s_mirror : Mirror ivS sRb := by
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · simp only [sRb, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [sRb, ivS]
  · simp only [sRb, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [sRb, ivS]

theorem s_subT : ∀ p ∈ sRb.sub,
    (inclC p.1 p.2 : OClause (FSym N3 N3) (CSym N3 N3) (RSym N3)) ∈ Front.tr sIntro sO sRs := by
  intro p hp
  simp only [sRb, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [Front.tr, sO, axClauses, inclC, ratom]

theorem s_card : CardSimple sRb sX := by
  intro ax hax
  simp only [sX, List.mem_singleton] at hax; subst hax
  exact s_simple

theorem s_inv : InvBridged sRb sRs := fun r _ => by fin_cases r <;> decide

theorem s_cov : Covers sO sRs := by
  intro ax hax
  simp only [sO, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl <;> simp [nnf, ConOK, RoleOK, sRs]

theorem s_neg : NegCover sIntro sO := by
  intro ax hax
  simp only [sO, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl <;> simp [nnf, Front.NegOK]

/-- `A ⊑ D` holds in the source: `A ⊑ ∃t.∃t.C`, `t ∘ t ⊑ t`, `t ⊑ r`,
`∃r.C ⊑ D`. -/
theorem s_entails : SEntails sO sX sRb 0 2 := by
  intro D I hI d hA
  obtain ⟨⟨hD, -⟩, hR⟩ := hI
  have h1 : ∀ d, gext I (.atom 0) d → gext I (.ex (.name 0) (.ex (.name 0) (.atom 1))) d :=
    hD (.sub (.atom 0) (.ex (.name 0) (.ex (.name 0) (.atom 1)))) (by simp [sO])
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e := hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  obtain ⟨e, he, f, hf, hC⟩ := h1 d hA
  have htt : I.role 0 d f := hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) d e f he hf
  exact h2 d ⟨f, h3 d f htt, hC⟩

attribute [local irreducible] saturateE runE

/-- Injective ids for a finite type. -/
noncomputable def fid (α : Type) [Fintype α] : α → ℕ := fun x => (Fintype.equivFin α x).val

theorem fid_inj (α : Type) [Fintype α] : Function.Injective (fid α) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

/-- **Non-vacuity of `km_sriq_enc_entails_iff`**: on this instance the
saturated query context of `A` holds the empty clause or `→ D(x)`, and the
theorem's hypotheses are met. -/
theorem nv_sriq_entails :
    PClause.bot ∈ saturateE (rustSetupE (finLE (kmS sIntro sO sRs sX (mkS sEncs))
        (symsS sIntro sO sRs sX (mkS sEncs))) (fid _) (fid _))
        (.inl (some (sname sIntro sO sRs sX (mkS sEncs) 0))) ∨
      unitG (.p (.c (sname sIntro sO sRs sX (mkS sEncs) 2)) none) ∈
        saturateE (rustSetupE (finLE (kmS sIntro sO sRs sX (mkS sEncs))
          (symsS sIntro sO sRs sX (mkS sEncs))) (fid _) (fid _))
          (.inl (some (sname sIntro sO sRs sX (mkS sEncs) 0))) :=
  (km_sriq_enc_entails_iff (fid_inj _) (fid_inj _) s_cov s_neg s_trAdm s_enc s_mirror s_subT s_card
    s_inv 0 2).2 s_entails

end ContextCalculus.CBAlg.FrontSRIQ.NV

/-! ## Non-vacuity of the general number restrictions (`FrontQG`)

Classes `A B C` = `0 1 2`, one role `s`: `A ⊑ ≥ 2 s⁻.(B ⊓ C)` and
`A ⊑ ≤ 1 s⁻.B` (an inverse role and a complex filler); `A` is
unsatisfiable, so one engine run puts the empty clause into the query
context of `A`. -/

namespace ContextCalculus.CBAlg.FrontQG.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontSRIQ EqRust EqProc
  FrontSRIQ.NV

def gX : List (CAxG (Fin 3) (Fin 1)) :=
  [.atLeast 2 (.atom 0) (.inv 0) (.and (.atom 1) (.atom 2)), .atMost 1 (.atom 0) (.inv 0) (.atom 1)]

def gIntro : Concept (Fin 3) (Fin 1) → Bool := fun _ => true

theorem g_unsat : GUnsat ([] : List (Axiom (Fin 3) (Fin 1))) gX 0 := by
  intro D I hI d hA
  have h1 : GHolds I (.atLeast 2 (.atom 0) (.inv 0) (.and (.atom 1) (.atom 2))) := hI.2 _ (by simp [gX])
  have h2 : GHolds I (.atMost 1 (.atom 0) (.inv 0) (.atom 1)) := hI.2 _ (by simp [gX])
  obtain ⟨s, hinj, hs⟩ := h1 d hA
  exact h2 d hA ⟨s, hinj, fun i => ⟨(hs i).1, (hs i).2.1⟩⟩

theorem g_cov : ∀ ax ∈ gX, CovG [0] ax := by
  intro ax hax
  simp only [gX, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl <;> simp [CovG, ConOK, RoleOK]

theorem g_neg : ∀ ax ∈ gX, NegG gIntro ax := by
  intro ax hax
  simp only [gX, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl <;> simp [NegG, Front.NegOK]

attribute [local irreducible] saturateE runE

/-- **Non-vacuity of `km_qg_rust_unsat_iff`.** -/
theorem nv_qg_unsat :
    PClause.bot ∈ saturateE (rustSetupE (finLE (trQG gIntro [] [0] gX) (symsG gIntro [] [0] gX))
      (fid _) (fid _)) (.inl (some (gname gIntro [] [0] gX 0))) :=
  (km_qg_rust_unsat_iff (fid_inj _) (fid_inj _) (by intro ax h; cases h) (by intro ax h; cases h)
    g_cov g_neg 0).2 g_unsat

end ContextCalculus.CBAlg.FrontQG.NV
