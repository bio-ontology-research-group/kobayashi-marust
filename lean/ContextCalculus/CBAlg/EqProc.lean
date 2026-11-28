import ContextCalculus.CBAlg.EqGlobal

/-!
# The CB saturation procedure with equality

The procedure of `Procedure.lean`, over the clauses with equality of
`EqGlobal` (`GC`: predicate atoms over local terms and equations between
them).  One round adds every clause derivable in one step by Core, Hyper with
an ontology clause with equality heads (head equations oriented by the term
order, trivial ones handled as the engine does: a clause with a head `t ≈ t`
is a tautology and is not derived, a head `t ≉ t` is dropped), Eq into an
equation, an inequation or a predicate atom, Factor, Succ, the
predecessor-label offer, and Pred.

Proved:

* `saturateE_fixed`: the saturated state (after (contexts) × (clauses)
  rounds) is a fixed point;
* `closedE_of_fixed`: a fixed point is closed (`EqGlobal.ClosedE`);
* `validE_run`: every derived clause is valid for the core of its context
  (soundness of every rule, equality read as identity);
* `shapeE_run`: the shape conditions `EqGlobal.ShapeE` hold for every root
  context without the empty clause;
* `kmE_entails_iff`, `kmE_unsat_iff`, `kmE_consistent_iff`: the published
  answers of the saturated state are exact for every ontology with equality
  that is guarded and meets `IneqOK`.
-/

namespace ContextCalculus.CBAlg.EqProc

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred
  ContextCalculus.CBAlg.EqGlobal

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

instance MA.instFintype {Tm P : Type} [Fintype Tm] [Fintype P] : Fintype (MA Tm P) :=
  Fintype.ofEquiv ((Tm × Tm) ⊕ (P × Tm))
    { toFun := fun x => match x with
        | .inl (s, t) => .e s t
        | .inr (q, t) => .p q t
      invFun := fun x => match x with
        | .e s t => .inl (s, t)
        | .p q t => .inr (q, t)
      left_inv := fun x => by rcases x with ⟨s, t⟩ | ⟨q, t⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Parameters of a run with equality. -/
structure SetupE (F Con Rol Ctx : Type) where
  O : List (OClauseE F Con Rol)
  /-- Ranks of the function symbols (the engine's term ids). -/
  fr : F → ℕ
  lr : Ctx → Bool × GA F Con Rol → ℕ
  core : Ctx → Finset (GA F Con Rol)
  isRoot : Ctx → Prop
  /-- `strat u i facts triggers`, both sets in successor coordinates. -/
  strat : Ctx → F → Finset (GA F Con Rol) → Finset (GA F Con Rol) → Ctx

/-- Conditions on the setup. -/
structure SetupE.WF (P : SetupE F Con Rol Ctx) : Prop where
  guarded : ∀ oc ∈ P.O, GuardedE oc
  frInj : Function.Injective P.fr
  ord : ∀ v, OrdOK (trk P.fr) (P.lr v)
  coreI : ∀ v, ∀ a ∈ P.core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t
  rootCoreNoY : ∀ v, P.isRoot v → ∀ a ∈ P.core v, ¬ MentionsY a
  stratCore : ∀ u i K T, P.core (P.strat u i K T) ⊆ K
  stratNotRoot : ∀ u i K T, ¬ P.isRoot (P.strat u i K T)

/-- One step of the equality rules in one context (engine.rs
`eq_from_equation`, `eq_from_pred`, `factor_with_evidence`, and Ineq for a
trivial inequation produced by Eq). -/
def EqStep (tr : EqGlobal.LT F → ℕ) (lr : Bool × GA F Con Rol → ℕ) (S : Finset (GC F Con Rol))
    (c : GC F Con Rol) : Prop :=
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t u, IsMax lr c₀ (true, .e s t) ∧ IsMax lr c₁ (true, .e s u) ∧
    u ≠ t ∧ c = supP tr c₀ c₁ s t u) ∨
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t u, IsMax lr c₀ (true, .e s t) ∧ IsMax lr c₁ (false, .e s u) ∧
    c = supN tr c₀ c₁ s t u) ∨
  (∃ c₁ ∈ S, ∃ s t t', IsMax lr c₁ (true, .e s t) ∧ MA.e s t' ∈ c₁.pos ∧ t' ≠ t ∧
    c = fact tr c₁ s t t') ∨
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t q, IsMax lr c₀ (true, .e s t) ∧ IsMax lr c₁ (true, .p q s) ∧
    c = supR c₀ c₁ s t q)

variable [Fintype F] [Fintype Con] [Fintype Rol]

section Defs

variable (P : SetupE F Con Rol Ctx)

local notation "St" => Ctx → Finset (GC F Con Rol)

open Classical in
/-- Fact triggers over `f_i(x)` of `u`, in successor coordinates. -/
noncomputable def factsE (S : St) (u : Ctx) (i : F) : Finset (GA F Con Rol) :=
  Finset.univ.filter fun a => ∃ q, a = downA (.p q (some (.f i))) ∧
    unitG (.p q (some (.f i))) ∈ S u

open Classical in
/-- All triggers over `f_i(x)` of `u`, in successor coordinates. -/
noncomputable def trigE (S : St) (u : Ctx) (i : F) : Finset (GA F Con Rol) :=
  Finset.univ.filter fun a => ∃ q, a = downA (.p q (some (.f i))) ∧
    ∃ c ∈ S u, PMax (P.lr u) c (.p q (some (.f i)))

open Classical in
noncomputable def succE (S : St) (u : Ctx) (i : F) : Option Ctx :=
  if (trigE P S u i).Nonempty then some (P.strat u i (factsE S u i) (trigE P S u i)) else none

/-- The context structure of a state. -/
noncomputable def stateE (S : St) : CS F Con Rol Ctx := ⟨S, succE P S, P.core⟩

/-- One-step derivability. -/
def StepE (S : St) (v : Ctx) (c : GC F Con Rol) : Prop :=
  (∃ a ∈ P.core v, c = unitG a) ∨
  (∃ oc ∈ P.O, ∃ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
    (∀ a ∈ bodyA σ oc, prem a ∈ S v ∧ PMax (P.lr v) (prem a) a) ∧
    (∀ p ∈ oc.heq, ¬ Triv σ p) ∧ c = hyperG P.fr σ oc prem) ∨
  EqStep (trk P.fr) (P.lr v) (S v) c ∨
  (∃ u, ∃ c' ∈ S u, ∃ (i : F), ∃ q, PMax (P.lr u) c' (.p q (some (.f i))) ∧
    succE P S u i = some v ∧ c = hypC (downA (.p q (some (.f i))))) ∨
  (∃ u, ∃ c' ∈ S u, ∃ B, PMax (P.lr u) c' (.p (.c B) none) ∧
    ∃ i, succE P S u i = some v ∧ c = hypC (.p (.c B) (some .y))) ∨
  (∃ (i : F) (w : Ctx), succE P S v i = some w ∧ ∃ c' ∈ S w, (∀ a ∈ c'.neg ∪ c'.pos, IsI a) ∧
    ∃ prem : GA F Con Rol → GC F Con Rol,
    (∀ a ∈ c'.neg ∪ P.core w, prem a ∈ S v ∧ PMax (P.lr v) (prem a) (upA i a)) ∧
    c = predG i c' (P.core w) prem)

open Classical in
noncomputable def roundE (S : St) : St := fun v => S v ∪ Finset.univ.filter (StepE P S v)

noncomputable def runE (n : ℕ) : St := (roundE P)^[n] (fun _ => ∅)

variable [Fintype Ctx]

/-- The saturated state: (contexts) × (clauses) rounds. -/
noncomputable def saturateE : St :=
  runE P (Fintype.card Ctx * Fintype.card (GC F Con Rol))

end Defs

variable {P : SetupE F Con Rol Ctx}

theorem roundE_sub (S : Ctx → Finset (GC F Con Rol)) (v : Ctx) : S v ⊆ roundE P S v :=
  Finset.subset_union_left

/-- **Termination.** -/
theorem saturateE_fixed [Fintype Ctx] : roundE P (saturateE P) = saturateE P :=
  iterate_fixed (roundE P) roundE_sub

theorem stepE_mem {S : Ctx → Finset (GC F Con Rol)} (hfix : roundE P S = S)
    {v : Ctx} {c : GC F Con Rol} (h : StepE P S v c) : c ∈ S v := by
  classical
  have : c ∈ roundE P S v := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

theorem subsE_self {c : GC F Con Rol} {S : Finset (GC F Con Rol)} (h : c ∈ S) :
    EqPred.Subsumed c S := ⟨c, h, subset_rfl, subset_rfl⟩

theorem upA_downA (i : F) (q : PS Con Rol) :
    upA i (downA (.p q (some (.f i)))) = (.p q (some (.f i)) : GA F Con Rol) := by
  cases q <;> rfl

theorem succE_some {S : Ctx → Finset (GC F Con Rol)} {u v : Ctx} {i : F}
    (h : succE P S u i = some v) : v = P.strat u i (factsE S u i) (trigE P S u i) := by
  unfold succE at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- **A fixed point is closed under the rules.** -/
theorem closedE_of_fixed (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hfix : roundE P S = S) :
    ClosedE P.O (stateE P S) P.fr P.lr := by
  classical
  refine ⟨?_, ?_, fun v => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    exact subsE_self (stepE_mem hfix (Or.inl ⟨a, ha, rfl⟩))
  · intro v oc hoc σ prem hprem _ htr
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inl ⟨oc, hoc, σ, prem, hprem, htr, rfl⟩)))
  · intro c₀ h₀ c h s t u hM₀ hM hne
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inl ⟨c₀, h₀, c, h, s, t, u, hM₀, hM, hne, rfl⟩)))))
  · intro c₀ h₀ c h s t u hM₀ hM
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inl ⟨c₀, h₀, c, h, s, t, u, hM₀, hM, rfl⟩))))))
  · intro c h s t t' hM ht' hne
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inr (Or.inl ⟨c, h, s, t, t', hM, ht', hne, rfl⟩)))))))
  · intro c₀ h₀ c h s t q hM₀ hM
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inr (Or.inr ⟨c₀, h₀, c, h, s, t, q, hM₀, hM, rfl⟩)))))))
  · intro u c hc i q hmax
    have hmem : downA (.p q (some (.f i))) ∈ trigE P S u i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, q, rfl, c, hc, hmax⟩
    have hs : succE P S u i = some (P.strat u i (factsE S u i) (trigE P S u i)) := by
      unfold succE; rw [if_pos ⟨_, hmem⟩]
    exact ⟨_, hs, subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, c, hc, i, q, hmax, hs, rfl⟩)))))⟩
  · intro u c hc B hmax i v hs
    exact subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, c, hc, B, hmax, i, hs, rfl⟩))))))
  · intro u i v hs c hc hI prem hprem _
    exact subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, v, hs, c, hc, hI, prem, hprem, rfl⟩))))))
  · intro u i v hs a ha
    have hv := succE_some hs
    subst hv
    have := hwf.stratCore u i _ _ ha
    obtain ⟨q, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    show EqPred.Subsumed (unitG (upA i (downA (.p q (some (.f i)))))) (S u)
    rw [upA_downA]
    exact subsE_self hunit

/-! ## Soundness -/

section Sound

variable {O : List (OClauseE F Con Rol)}

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem holdsG_ori {D : Type} (I : Interp F Con Rol D) (tr : EqGlobal.LT F → ℕ) (p d : D)
    (a b : EqGlobal.LT F) :
    holdsG I p d (.e (EqFlat.ori tr a b).1 (EqFlat.ori tr a b).2) ↔
      evG I p d a = evG I p d b := by
  unfold EqFlat.ori
  split_ifs
  · exact Iff.rfl
  · exact eq_comm

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem holdsG_p_congr {D : Type} (I : Interp F Con Rol D) {p d : D} {s t : EqGlobal.LT F}
    (h : evG I p d s = evG I p d t) (q : PS Con Rol) :
    holdsG I p d (.p q s) → holdsG I p d (.p q t) := by
  cases q <;> simp [holdsG, h]

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem evalO_inst {D : Type} (I : Interp F Con Rol D) (p d : D) (σ : ℕ → NT F) (t : OT F) :
    evalO I d (fun j => evG I p d (some (σ j))) t = evG I p d (some (instT σ t)) := by
  cases t <;> rfl

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem holdsO_instA {D : Type} (I : Interp F Con Rol D) (p d : D) (σ : ℕ → NT F)
    (a : OA F Con Rol) :
    holdsO I d (fun j => evG I p d (some (σ j))) a ↔ holdsG I p d (instA σ a) := by
  cases a with
  | cx B => exact Iff.rfl
  | cn B t => simp only [holdsO, instA, holdsG, evalO_inst]
  | out R t => simp only [holdsO, instA, holdsG, evalO_inst]
  | inn R t => simp only [holdsO, instA, holdsG, evalO_inst]

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem unitG_valid {K : Finset (GA F Con Rol)} {a : GA F Con Rol} (ha : a ∈ K) :
    ValidG O K (unitG a) := fun _ _ _ _ _ hK _ => ⟨a, by simp [unitG], hK a ha⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem hypC_valid (K : Finset (GA F Con Rol)) (a : GA F Con Rol) : ValidG O K (hypC a) :=
  fun _ _ _ _ _ _ hn => ⟨a, by simp [hypC], hn a (by simp [hypC])⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] in
/-- Hyper with equality heads is sound. -/
theorem hyperG_valid (fr : F → ℕ) {K : Finset (GA F Con Rol)} {oc : OClauseE F Con Rol}
    (hoc : oc ∈ O) (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol)
    (hprem : ∀ a ∈ bodyA σ oc, ValidG O K (prem a)) : ValidG O K (hyperG fr σ oc prem) := by
  classical
  intro D I hm p d hK hneg
  by_cases hex : ∃ a ∈ bodyA σ oc, ∃ x ∈ (prem a).pos, x ≠ a ∧ holdsG I p d x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)), hxt⟩
  push Not at hex
  have hb : ∀ a ∈ bodyA σ oc, holdsG I p d a := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha D I hm p d hK (fun b hb =>
      hneg b (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, hb⟩)))
    by_cases hxa : x = a
    · rw [← hxa]; exact hxt
    · exact absurd hxt (hex a ha x hx hxa)
  let e : ℕ → D := fun j => evG I p d (some (σ j))
  rcases hm oc hoc d e (fun a ha => (holdsO_instA I p d σ a).2
      (hb _ (by simp only [bodyA, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩))) with
    ⟨a, ha, hat⟩ | ⟨q, hq, hqt⟩ | ⟨q, hq, hqt⟩
  · exact ⟨instA σ a, Finset.mem_union_left _ (Finset.mem_union_right _
      (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩)),
      (holdsO_instA I p d σ a).1 hat⟩
  · refine ⟨instQ fr σ q, Finset.mem_union_right _
      (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨q, hq, rfl⟩), ?_⟩
    show holdsG I p d (.e _ _)
    rw [holdsG_ori, ← evalO_inst, ← evalO_inst]
    exact hqt
  · exfalso
    have htr : ¬ Triv σ q := by
      intro h
      apply hqt
      simp only [e, evalO_inst]
      unfold Triv at h
      rw [h]
    have := hneg (instQ fr σ q) (Finset.mem_union_right _ (by
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨q, ⟨hq, htr⟩, rfl⟩))
    change holdsG I p d (.e _ _) at this
    rw [holdsG_ori, ← evalO_inst, ← evalO_inst] at this
    exact hqt this

variable (tr : EqGlobal.LT F → ℕ)

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem supP_valid {K : Finset (GA F Con Rol)} {c₀ c₁ : GC F Con Rol} {s t u : EqGlobal.LT F}
    (h₀ : ValidG O K c₀) (h₁ : ValidG O K c₁) (hs₀ : MA.e s t ∈ c₀.pos) (hs₁ : MA.e s u ∈ c₁.pos) :
    ValidG O K (supP tr c₀ c₁ s t u) := by
  classical
  intro D I hm p d hK hneg
  obtain ⟨x, hx, hxt⟩ := h₀ D I hm p d hK (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    obtain ⟨y, hy, hyt⟩ := h₁ D I hm p d hK (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hye : y = .e s u
    · subst hye
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      rw [holdsG_ori]
      exact hxt.symm.trans hyt
    · exact ⟨y, Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨hye, hy⟩)), hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem supN_valid {K : Finset (GA F Con Rol)} {c₀ c₁ : GC F Con Rol} {s t u : EqGlobal.LT F}
    (h₀ : ValidG O K c₀) (h₁ : ValidG O K c₁) (hs₀ : MA.e s t ∈ c₀.pos) :
    ValidG O K (supN tr c₀ c₁ s t u) := by
  classical
  intro D I hm p d hK hneg
  obtain ⟨x, hx, hxt⟩ := h₀ D I hm p d hK (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    have hst : evG I p d s = evG I p d t := hxt
    obtain ⟨y, hy, hyt⟩ := h₁ D I hm p d hK (by
      intro b hb
      by_cases hbe : b = .e s u
      · subst hbe
        show evG I p d s = evG I p d u
        by_cases hut : u = t
        · subst hut; exact hst
        · have := hneg _ (Finset.mem_union_right _ (by
            rw [if_neg hut]; exact Finset.mem_insert_self _ _))
          rw [holdsG_ori] at this
          exact hst.trans this
      · apply hneg
        refine Finset.mem_union_right _ ?_
        split_ifs
        · exact Finset.mem_erase.2 ⟨hbe, hb⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbe, hb⟩))
    exact ⟨y, Finset.mem_union_right _ hy, hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem fact_valid {K : Finset (GA F Con Rol)} {c : GC F Con Rol} {s t t' : EqGlobal.LT F}
    (h : ValidG O K c) (ht' : MA.e s t' ∈ c.pos) (hne : t' ≠ t) :
    ValidG O K (fact tr c s t t') := by
  classical
  intro D I hm p d hK hneg
  have htt : evG I p d t = evG I p d t' := by
    have := hneg _ (Finset.mem_insert_self _ _)
    rwa [holdsG_ori] at this
  obtain ⟨x, hx, hxt⟩ := h D I hm p d hK (fun b hb => hneg b (Finset.mem_insert_of_mem hb))
  by_cases hxe : x = .e s t
  · subst hxe
    refine ⟨.e s t', Finset.mem_erase.2 ⟨fun h => hne (MA.e.inj h).2, ht'⟩, ?_⟩
    show evG I p d s = evG I p d t'
    exact (show evG I p d s = evG I p d t from hxt).trans htt
  · exact ⟨x, Finset.mem_erase.2 ⟨hxe, hx⟩, hxt⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] in
theorem supR_valid {K : Finset (GA F Con Rol)} {c₀ c₁ : GC F Con Rol} {s t : EqGlobal.LT F}
    {q : PS Con Rol} (h₀ : ValidG O K c₀) (h₁ : ValidG O K c₁) (hs₀ : MA.e s t ∈ c₀.pos) :
    ValidG O K (supR c₀ c₁ s t q) := by
  classical
  intro D I hm p d hK hneg
  obtain ⟨x, hx, hxt⟩ := h₀ D I hm p d hK (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    obtain ⟨y, hy, hyt⟩ := h₁ D I hm p d hK (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hye : y = .p q s
    · subst hye
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        holdsG_p_congr I hxt q hyt⟩
    · exact ⟨y, Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨hye, hy⟩)), hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

/-- Atoms that are not `R(x,x)`. -/
def NotSelf (a : GA F Con Rol) : Prop := ∀ q' t, a = .p q' t → ¬ SelfP q' t

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] in
theorem holdsG_upA {D : Type} (I : Interp F Con Rol D) (p d : D) (i : F) {a : GA F Con Rol}
    (ha : IsI a) (hs : NotSelf a) :
    holdsG I p d (upA i a) ↔ holdsG I d (I.fn i d) a := by
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact absurd ha (by simp [IsI])
  · rcases t with _ | _ | j
    · cases q with
      | c B => exact Iff.rfl
      | o R => exact absurd (by simp [SelfP]) (hs _ _ rfl)
      | i R => exact absurd (by simp [SelfP]) (hs _ _ rfl)
    · cases q <;> exact Iff.rfl
    · exact absurd ha (by simp [IsI])

omit [Fintype F] [Fintype Con] [Fintype Rol] in
/-- Pred is sound. -/
theorem predG_valid {Ku Kw : Finset (GA F Con Rol)} (i : F) {c : GC F Con Rol}
    (prem : GA F Con Rol → GC F Con Rol) (hc : ValidG O Kw c)
    (hI : ∀ a ∈ c.neg ∪ c.pos, IsI a ∧ NotSelf a) (hKw : ∀ a ∈ Kw, IsI a ∧ NotSelf a)
    (hprem : ∀ a ∈ c.neg ∪ Kw, ValidG O Ku (prem a)) : ValidG O Ku (predG i c Kw prem) := by
  classical
  intro D I hm p d hK hneg
  by_cases hex : ∃ a ∈ c.neg ∪ Kw, ∃ x ∈ (prem a).pos, x ≠ upA i a ∧ holdsG I p d x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha,
      Finset.mem_erase.2 ⟨hxa, hx⟩⟩), hxt⟩
  push Not at hex
  have hup : ∀ a ∈ c.neg ∪ Kw, holdsG I p d (upA i a) := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha D I hm p d hK (fun b hb =>
      hneg b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
    by_cases hxa : x = upA i a
    · rw [← hxa]; exact hxt
    · exact absurd hxt (hex a ha x hx hxa)
  obtain ⟨y, hy, hyt⟩ := hc D I hm d (I.fn i d)
    (fun a ha => (holdsG_upA I p d i (hKw a ha).1 (hKw a ha).2).1
      (hup a (Finset.mem_union_right _ ha)))
    (fun a ha => (holdsG_upA I p d i (hI a (Finset.mem_union_left _ ha)).1
      (hI a (Finset.mem_union_left _ ha)).2).1 (hup a (Finset.mem_union_left _ ha)))
  exact ⟨upA i y, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),
    (holdsG_upA I p d i (hI y (Finset.mem_union_right _ hy)).1
      (hI y (Finset.mem_union_right _ hy)).2).2 hyt⟩

end Sound

end ContextCalculus.CBAlg.EqProc
