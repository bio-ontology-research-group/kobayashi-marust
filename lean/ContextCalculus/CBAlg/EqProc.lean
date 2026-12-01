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
* `closedE_of_fixed`: a fixed point is closed (`EqGlobal.ClosedE`) for every
  literal rank compatible with the engine's maximality (`Compat`: premises
  are chosen by any partial order, e.g. the engine's, and the rank is a linear
  extension of it), so one run is closed for many ranks at once;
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
  /-- The engine's maximality of a head atom in a clause (Hyper, Succ, Pred
  premises); any partial order, e.g. calc.rs `lteq` with concepts over `x`
  incomparable. -/
  mx : Ctx → GC F Con Rol → GA F Con Rol → Prop
  /-- Maximality of a literal (Eq and Factor premises). -/
  mxl : Ctx → GC F Con Rol → Bool × GA F Con Rol → Prop
  core : Ctx → Finset (GA F Con Rol)
  isRoot : Ctx → Prop
  /-- `strat u i facts triggers`, both sets in successor coordinates. -/
  strat : Ctx → F → Finset (GA F Con Rol) → Finset (GA F Con Rol) → Ctx

/-- Conditions on the setup. -/
structure SetupE.WF (P : SetupE F Con Rol Ctx) : Prop where
  guarded : ∀ oc ∈ P.O, GuardedE oc
  frInj : Function.Injective P.fr
  mxMem : ∀ v c a, P.mx v c a → a ∈ c.pos
  mxlMem : ∀ v c l, P.mxl v c l → l ∈ mlits c
  coreI : ∀ v, ∀ a ∈ P.core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t
  rootCoreNoY : ∀ v, P.isRoot v → ∀ a ∈ P.core v, ¬ MentionsY a
  stratCore : ∀ u i K T, P.core (P.strat u i K T) ⊆ K
  stratNotRoot : ∀ u i K T, ¬ P.isRoot (P.strat u i K T)

/-- One step of the equality rules in one context (engine.rs
`eq_from_equation`, `eq_from_pred`, `factor_with_evidence`, and Ineq for a
trivial inequation produced by Eq). -/
def EqStep (tr : EqGlobal.LT F → ℕ) (m : GC F Con Rol → Bool × GA F Con Rol → Prop)
    (S : Finset (GC F Con Rol))
    (c : GC F Con Rol) : Prop :=
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t u, m c₀ (true, .e s t) ∧ m c₁ (true, .e s u) ∧
    u ≠ t ∧ c = supP tr c₀ c₁ s t u) ∨
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t u, m c₀ (true, .e s t) ∧ m c₁ (false, .e s u) ∧
    c = supN tr c₀ c₁ s t u) ∨
  (∃ c₁ ∈ S, ∃ s t t', m c₁ (true, .e s t) ∧ MA.e s t' ∈ c₁.pos ∧ t' ≠ t ∧
    c = fact tr c₁ s t t') ∨
  (∃ c₀ ∈ S, ∃ c₁ ∈ S, ∃ s t q, m c₀ (true, .e s t) ∧ m c₁ (true, .p q s) ∧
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
    ∃ c ∈ S u, P.mx u c (.p q (some (.f i)))

open Classical in
noncomputable def succE (S : St) (u : Ctx) (i : F) : Option Ctx :=
  if (trigE P S u i).Nonempty then some (P.strat u i (factsE S u i) (trigE P S u i)) else none

/-- The context structure of a state. -/
noncomputable def stateE (S : St) : CS F Con Rol Ctx := ⟨S, succE P S, P.core⟩

/-- One-step derivability. -/
def StepE (S : St) (v : Ctx) (c : GC F Con Rol) : Prop :=
  (∃ a ∈ P.core v, c = unitG a) ∨
  (∃ oc ∈ P.O, ∃ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
    (∀ a ∈ bodyA σ oc, prem a ∈ S v ∧ P.mx v (prem a) a) ∧
    (∀ p ∈ oc.heq, ¬ Triv σ p) ∧ c = hyperG P.fr σ oc prem) ∨
  EqStep (trk P.fr) (P.mxl v) (S v) c ∨
  (∃ u, ∃ c' ∈ S u, ∃ (i : F), ∃ q, P.mx u c' (.p q (some (.f i))) ∧
    succE P S u i = some v ∧ c = hypC (downA (.p q (some (.f i))))) ∨
  (∃ u, ∃ c' ∈ S u, ∃ B, P.mx u c' (.p (.c B) none) ∧
    ∃ i, succE P S u i = some v ∧ c = hypC (.p (.c B) (some .y))) ∨
  (∃ (i : F) (w : Ctx), succE P S v i = some w ∧ ∃ c' ∈ S w, (∀ a ∈ c'.neg ∪ c'.pos, IsI a) ∧
    ∃ prem : GA F Con Rol → GC F Con Rol,
    (∀ a ∈ c'.neg ∪ P.core w, prem a ∈ S v ∧ P.mx v (prem a) (upA i a)) ∧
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

/-- A literal rank is compatible with the engine's maximality: every
rank-maximal premise is maximal for the engine (the rank is a linear
extension of the engine's order). -/
structure Compat (P : SetupE F Con Rol Ctx) (lr : Ctx → Bool × GA F Con Rol → ℕ) : Prop where
  mx : ∀ v c a, PMax (lr v) c a → P.mx v c a
  mxl : ∀ v c l, IsMax (lr v) c l → P.mxl v c l

/-- **A fixed point is closed under the rules**, for every rank compatible
with the engine's maximality. -/
theorem closedE_of_fixed (hwf : P.WF) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    {S : Ctx → Finset (GC F Con Rol)} (hfix : roundE P S = S) :
    ClosedE P.O (stateE P S) P.fr lr := by
  classical
  refine ⟨?_, ?_, fun v => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    exact subsE_self (stepE_mem hfix (Or.inl ⟨a, ha, rfl⟩))
  · intro v oc hoc σ prem hprem _ htr
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inl ⟨oc, hoc, σ, prem,
      fun a ha => ⟨(hprem a ha).1, hc.mx _ _ _ (hprem a ha).2⟩, htr, rfl⟩)))
  · intro c₀ h₀ c h s t u hM₀ hM hne
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inl ⟨c₀, h₀, c, h, s, t, u, hc.mxl _ _ _ hM₀, hc.mxl _ _ _ hM, hne, rfl⟩)))))
  · intro c₀ h₀ c h s t u hM₀ hM
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inl ⟨c₀, h₀, c, h, s, t, u, hc.mxl _ _ _ hM₀, hc.mxl _ _ _ hM, rfl⟩))))))
  · intro c h s t t' hM ht' hne
    exact subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inr (Or.inl ⟨c, h, s, t, t', hc.mxl _ _ _ hM, ht', hne, rfl⟩)))))))
  · intro c₀ h₀ c h s t q hM₀ hM
    exact Or.inl (subsE_self (stepE_mem hfix (Or.inr (Or.inr (Or.inl
      (Or.inr (Or.inr (Or.inr ⟨c₀, h₀, c, h, s, t, q, hc.mxl _ _ _ hM₀, hc.mxl _ _ _ hM, rfl⟩))))))))
  · intro u c hc' i q hmax
    have hmax' := hc.mx _ _ _ hmax
    have hmem : downA (.p q (some (.f i))) ∈ trigE P S u i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, q, rfl, c, hc', hmax'⟩
    have hs : succE P S u i = some (P.strat u i (factsE S u i) (trigE P S u i)) := by
      unfold succE; rw [if_pos ⟨_, hmem⟩]
    exact ⟨_, hs, Or.inl (subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, c, hc', i, q, hmax', hs, rfl⟩))))))⟩
  · intro u c hc' B hmax i v hs
    exact subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, c, hc', B, hc.mx _ _ _ hmax, i, hs, rfl⟩))))))
  · intro u i v hs c hc' hI prem hprem _
    exact subsE_self (stepE_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, v, hs, c, hc', hI, prem,
        fun a ha => ⟨(hprem a ha).1, hc.mx _ _ _ (hprem a ha).2⟩, rfl⟩))))))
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

/-! ## Shape invariants -/

section Shape

variable (P)

/-- Shape of an atom in context `v`. -/
def AtOK (v : Ctx) (a : GA F Con Rol) : Prop :=
  (P.isRoot v → ¬ MentionsY a) ∧
  (∀ s t, a = .e s t → s ≠ none ∧ t ≠ none ∧ trk P.fr t < trk P.fr s) ∧ NotSelf a

/-- Body predicate atoms are interface atoms, and roots have none. -/
def NegOK (v : Ctx) (a : GA F Con Rol) : Prop := ∀ q' t, a = .p q' t → IsI a ∧ ¬ P.isRoot v

def CSh (v : Ctx) (c : GC F Con Rol) : Prop :=
  (∀ a ∈ c.neg, AtOK P v a ∧ NegOK P v a) ∧ ∀ a ∈ c.pos, AtOK P v a

def ShInv (S : Ctx → Finset (GC F Con Rol)) : Prop := ∀ v, ∀ c ∈ S v, CSh P v c

variable {P}

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem negOK_e {v : Ctx} (s t : EqGlobal.LT F) : NegOK P v (.e s t) := fun _ _ h => by cases h

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem atOK_ori (hinj : Function.Injective P.fr) {v : Ctx} {a b : EqGlobal.LT F}
    (ha : a ≠ none) (hb : b ≠ none) (hab : a ≠ b)
    (hy : P.isRoot v → a ≠ some .y ∧ b ≠ some .y) :
    AtOK P v (.e (EqFlat.ori (trk P.fr) a b).1 (EqFlat.ori (trk P.fr) a b).2) := by
  have hne : trk P.fr a ≠ trk P.fr b := fun h => hab (trk_inj hinj h)
  refine ⟨fun hr hm => ?_, fun s t h => ?_, fun q' t h => by cases h⟩
  · obtain ⟨h1, h2⟩ := hy hr
    unfold EqFlat.ori at hm
    split_ifs at hm <;> simp only [MentionsY] at hm <;> tauto
  · simp only [MA.e.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold EqFlat.ori
    split_ifs with hlt
    · exact ⟨ha, hb, hlt⟩
    · exact ⟨hb, ha, show trk P.fr a < trk P.fr b by omega⟩

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem atOK_e {v : Ctx} {s t : EqGlobal.LT F} (h : AtOK P v (.e s t)) :
    s ≠ none ∧ t ≠ none ∧ t ≠ s ∧ (P.isRoot v → s ≠ some .y ∧ t ≠ some .y) := by
  obtain ⟨h1, h2, h3⟩ := h.2.1 s t rfl
  refine ⟨h1, h2, fun h => by rw [h] at h3; omega, fun hr => ?_⟩
  have := h.1 hr
  simp only [MentionsY, not_or] at this
  exact this

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem atOK_upA {v : Ctx} (i : F) {a : GA F Con Rol} (ha : IsI a) (hs : NotSelf a) :
    AtOK P v (upA i a) := by
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact absurd ha (by simp [IsI])
  · rcases t with _ | _ | j
    · cases q with
      | c B => exact ⟨fun _ h => by simp [upA, MentionsY] at h, fun _ _ h => by simp [upA] at h,
          fun _ _ h => by simp only [upA, MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SelfP]⟩
      | o R => exact absurd (by simp [SelfP]) (hs _ _ rfl)
      | i R => exact absurd (by simp [SelfP]) (hs _ _ rfl)
    · cases q <;> refine ⟨fun _ h => by simp [upA, MentionsY] at h, fun _ _ h => by simp [upA] at h,
          fun _ _ h => ?_⟩ <;>
        simp only [upA, MA.p.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [SelfP]
    · exact absurd ha (by simp [IsI])

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem atOK_hyp {v : Ctx} (hr : ¬ P.isRoot v) {a : GA F Con Rol} (ha : IsI a) (hs : NotSelf a) :
    CSh P v (hypC a) := by
  have hat : AtOK P v a := ⟨fun h => absurd h hr, fun s t h => by subst h; simp [IsI] at ha, hs⟩
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · simp only [hypC, Finset.mem_singleton] at hb; subst hb
    exact ⟨hat, fun _ _ _ => ⟨ha, hr⟩⟩
  · simp only [hypC, Finset.mem_singleton] at hb; subst hb; exact hat

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem downA_ok (i : F) (q : PS Con Rol) :
    IsI (downA (.p q (some (.f i))) : GA F Con Rol) ∧ NotSelf (downA (.p q (some (.f i))) : GA F Con Rol) := by
  cases q <;> refine ⟨by simp [downA, IsI], fun _ _ h => ?_⟩ <;>
    simp only [downA, MA.p.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [SelfP]

theorem succE_notRoot (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} {u v : Ctx} {i : F}
    (h : succE P S u i = some v) : ¬ P.isRoot v := by
  rw [succE_some h]; exact hwf.stratNotRoot _ _ _ _

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem guard_noY {σ : ℕ → NT F} {g : OA F Con Rol} {j : ℕ} (hg : g.guards j)
    (hy : ¬ MentionsY (instA σ g : GA F Con Rol)) : σ j ≠ .y := by
  cases g with
  | cx B => exact absurd hg (by simp [OA.guards])
  | cn B t => exact absurd hg (by simp [OA.guards])
  | out R t =>
    cases t with
    | z k =>
      simp only [OA.guards] at hg; subst hg
      intro h; exact hy (by simp [instA, instT, MentionsY, h])
    | f _ => exact absurd hg (by simp [OA.guards])
  | inn R t =>
    cases t with
    | z k =>
      simp only [OA.guards] at hg; subst hg
      intro h; exact hy (by simp [instA, instT, MentionsY, h])
    | f _ => exact absurd hg (by simp [OA.guards])

omit [Fintype F] [Fintype Con] [Fintype Rol] [DecidableEq Con] [DecidableEq Rol] in
theorem instT_ne_y {σ : ℕ → NT F} {t : OT F} (h : ∀ j, t = .z j → σ j ≠ .y) : instT σ t ≠ .y := by
  cases t with
  | z j => exact h j rfl
  | f i => simp [instT]

/-- Shape of every one-step consequence. -/
theorem csh_step (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hS : ShInv P S) {v : Ctx}
    {c : GC F Con Rol} (h : StepE P S v c) : CSh P v c := by
  classical
  rcases h with ⟨a, ha, rfl⟩ | ⟨oc, hoc, σ, prem, hprem, htr, rfl⟩ | h | ⟨u, c', hc', i, q, hmax, hs, rfl⟩ |
    ⟨u, c', hc', B, hmax, i, hs, rfl⟩ | ⟨i, w, hs, c', hc', hI, prem, hprem, rfl⟩
  · -- Core
    refine ⟨fun b hb => by simp [unitG] at hb, fun b hb => ?_⟩
    simp only [unitG, Finset.mem_singleton] at hb; subst hb
    obtain ⟨hI, hns⟩ := hwf.coreI v b ha
    exact ⟨fun hr => hwf.rootCoreNoY v hr b ha, fun s t h => by subst h; simp [IsI] at hI, hns⟩
  · -- Hyper
    obtain ⟨-, hguard, hguardE⟩ := hwf.guarded oc hoc
    have hbodyOK : ∀ a ∈ bodyA σ oc, AtOK P v a := fun a ha =>
      (hS v _ (hprem a ha).1).2 a (hwf.mxMem _ _ _ (hprem a ha).2)
    have hσ : P.isRoot v → ∀ j, (∃ g ∈ oc.body, g.guards j) → σ j ≠ .y := by
      rintro hr j ⟨g, hg, hgj⟩
      refine guard_noY hgj ((hbodyOK _ ?_).1 hr)
      simp only [bodyA, List.mem_toFinset, List.mem_map]; exact ⟨g, hg, rfl⟩
    have hQ : ∀ p ∈ oc.heq ++ oc.hne, ¬ Triv σ p → AtOK P v (instQ P.fr σ p) := by
      intro p hp hnt
      refine atOK_ori hwf.frInj (by simp) (by simp) (fun h => hnt (Option.some.inj h)) ?_
      intro hr
      refine ⟨fun h => instT_ne_y (fun j hj => hσ hr j (hguardE p hp j (Or.inl hj)))
          (Option.some.inj h), fun h => instT_ne_y (fun j hj => hσ hr j (hguardE p hp j (Or.inr hj)))
          (Option.some.inj h)⟩
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_union.1 hb with h | h
      · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
        exact (hS v _ (hprem a ha).1).1 b hba
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
        obtain ⟨p, ⟨hp, hnt⟩, rfl⟩ := h
        exact ⟨hQ p (List.mem_append_right _ hp) hnt, negOK_e _ _⟩
    · rcases Finset.mem_union.1 hb with h | h
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
          exact (hS v _ (hprem a ha).1).2 b (Finset.mem_of_mem_erase hba)
        · simp only [List.mem_toFinset, List.mem_map] at h
          obtain ⟨a, ha, rfl⟩ := h
          rw [instA_eq]
          refine ⟨fun hr hm => ?_, fun _ _ h => by simp at h, fun _ _ h => ?_⟩
          · simp only [MentionsY] at hm
            cases a with
            | cx B => simp [tOf] at hm
            | cn B t =>
              exact instT_ne_y (fun j hj => hσ hr j (hguard _ (List.mem_append_right _ ha) j
                (by simp [OA.term?, hj]))) (Option.some.inj hm)
            | out R t =>
              exact instT_ne_y (fun j hj => hσ hr j (hguard _ (List.mem_append_right _ ha) j
                (by simp [OA.term?, hj]))) (Option.some.inj hm)
            | inn R t =>
              exact instT_ne_y (fun j hj => hσ hr j (hguard _ (List.mem_append_right _ ha) j
                (by simp [OA.term?, hj]))) (Option.some.inj hm)
          · simp only [MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact not_self_of σ a
      · simp only [List.mem_toFinset, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        exact hQ p (List.mem_append_left _ hp) (htr p hp)
  · -- equality rules
    rcases h with ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
      ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
      ⟨c₀, h₀, c₁, h₁, s, t, q, hM₀, hM₁, rfl⟩
    · have he₀ := (hS v c₀ h₀).2 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
      have he₁ := (hS v c₁ h₁).2 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₁)).resolve_right (by simp)).2
      obtain ⟨-, ht, -, hty⟩ := atOK_e he₀
      obtain ⟨-, hu, -, huy⟩ := atOK_e he₁
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).1 b h
        · exact (hS v c₁ h₁).1 b h
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).2 b (Finset.mem_of_mem_erase h)
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact atOK_ori hwf.frInj ht hu (Ne.symm hut) (fun hr => ⟨(hty hr).2, (huy hr).2⟩)
          · exact (hS v c₁ h₁).2 b (Finset.mem_of_mem_erase h)
    · have he₀ := (hS v c₀ h₀).2 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
      have he₁ := ((hS v c₁ h₁).1 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₁)).resolve_left (by simp)).2).1
      obtain ⟨-, ht, -, hty⟩ := atOK_e he₀
      obtain ⟨-, hu, -, huy⟩ := atOK_e he₁
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).1 b h
        · split_ifs at h with hut
          · exact (hS v c₁ h₁).1 b (Finset.mem_of_mem_erase h)
          · rcases Finset.mem_insert.1 h with rfl | h
            · exact ⟨atOK_ori hwf.frInj ht hu (Ne.symm hut) (fun hr => ⟨(hty hr).2, (huy hr).2⟩),
                negOK_e _ _⟩
            · exact (hS v c₁ h₁).1 b (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).2 b (Finset.mem_of_mem_erase h)
        · exact (hS v c₁ h₁).2 b h
    · have he := (hS v c₁ h₁).2 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₁)).resolve_right (by simp)).2
      have he' := (hS v c₁ h₁).2 _ ht'
      obtain ⟨-, ht, -, hty⟩ := atOK_e he
      obtain ⟨-, ht2, -, ht2y⟩ := atOK_e he'
      refine ⟨fun b hb => ?_, fun b hb => (hS v c₁ h₁).2 b (Finset.mem_of_mem_erase hb)⟩
      rcases Finset.mem_insert.1 hb with rfl | h
      · exact ⟨atOK_ori hwf.frInj ht ht2 (Ne.symm hne) (fun hr => ⟨(hty hr).2, (ht2y hr).2⟩),
          negOK_e _ _⟩
      · exact (hS v c₁ h₁).1 b h
    · have he₀ := (hS v c₀ h₀).2 _ ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
      obtain ⟨-, ht, -, hty⟩ := atOK_e he₀
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).1 b h
        · exact (hS v c₁ h₁).1 b h
      · rcases Finset.mem_union.1 hb with h | h
        · exact (hS v c₀ h₀).2 b (Finset.mem_of_mem_erase h)
        · rcases Finset.mem_insert.1 h with rfl | h
          · refine ⟨fun hr hm => (hty hr).2 hm, fun _ _ h => by simp at h, fun _ _ h => ?_⟩
            simp only [MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ht
            rw [hn]; exact selfP_some _ _
          · exact (hS v c₁ h₁).2 b (Finset.mem_of_mem_erase h)
  · -- Succ
    exact atOK_hyp (succE_notRoot hwf hs) (downA_ok i q).1 (downA_ok i q).2
  · -- the offer
    exact atOK_hyp (succE_notRoot hwf hs) (by simp [IsI]) (fun _ _ h => by
      simp only [MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SelfP])
  · -- Pred
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 hb
      exact (hS v _ (hprem a ha).1).1 b hba
    · rcases Finset.mem_union.1 hb with h | h
      · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
        exact (hS v _ (hprem a ha).1).2 b (Finset.mem_of_mem_erase hba)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact atOK_upA i (hI a (Finset.mem_union_right _ ha)) ((hS w c' hc').2 a ha).2.2

theorem shInv_run (hwf : P.WF) (n : ℕ) : ShInv P (runE P n) := by
  classical
  induction n with
  | zero => intro v c hc; simp [runE] at hc
  | succ n ih =>
    intro v c hc
    have hc' : c ∈ roundE P (runE P n) v := by
      simpa only [runE, Function.iterate_succ_apply'] using hc
    rcases Finset.mem_union.1 hc' with h | h
    · exact ih v c h
    · exact csh_step hwf ih (Finset.mem_filter.1 h).2

/-- Every derived clause is sound. -/
theorem valid_step (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hS : ShInv P S)
    (hV : ∀ v, ∀ c ∈ S v, ValidG P.O (P.core v) c) {v : Ctx} {c : GC F Con Rol}
    (h : StepE P S v c) : ValidG P.O (P.core v) c := by
  classical
  rcases h with ⟨a, ha, rfl⟩ | ⟨oc, hoc, σ, prem, hprem, htr, rfl⟩ | h | ⟨u, c', hc', i, q, hmax, hs, rfl⟩ |
    ⟨u, c', hc', B, hmax, i, hs, rfl⟩ | ⟨i, w, hs, c', hc', hI, prem, hprem, rfl⟩
  · exact unitG_valid ha
  · exact hyperG_valid P.fr hoc σ prem (fun a ha => hV v _ (hprem a ha).1)
  · rcases h with ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
      ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
      ⟨c₀, h₀, c₁, h₁, s, t, q, hM₀, hM₁, rfl⟩
    · exact supP_valid _ (hV v c₀ h₀) (hV v c₁ h₁)
        ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
        ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₁)).resolve_right (by simp)).2
    · exact supN_valid _ (hV v c₀ h₀) (hV v c₁ h₁)
        ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
    · exact fact_valid _ (hV v c₁ h₁) ht' hne
    · exact supR_valid (hV v c₀ h₀) (hV v c₁ h₁)
        ((EqPred.mem_mlits.1 (hwf.mxlMem _ _ _ hM₀)).resolve_right (by simp)).2
  · exact hypC_valid _ _
  · exact hypC_valid _ _
  · refine predG_valid i prem (hV w c' hc') (fun a ha => ⟨hI a ha, ?_⟩)
      (fun a ha => hwf.coreI w a ha) (fun a ha => hV v _ (hprem a ha).1)
    rcases Finset.mem_union.1 ha with h | h
    · exact ((hS w c' hc').1 a h).1.2.2
    · exact ((hS w c' hc').2 a h).2.2

theorem validE_run (hwf : P.WF) (n : ℕ) : ∀ v, ∀ c ∈ runE P n v, ValidG P.O (P.core v) c := by
  classical
  induction n with
  | zero => intro v c hc; simp [runE] at hc
  | succ n ih =>
    intro v c hc
    have hc' : c ∈ roundE P (runE P n) v := by
      simpa only [runE, Function.iterate_succ_apply'] using hc
    rcases Finset.mem_union.1 hc' with h | h
    · exact ih v c h
    · exact valid_step hwf (shInv_run hwf n) ih (Finset.mem_filter.1 h).2

/-- The shape conditions of the completeness proof hold at every root
without the empty clause. -/
theorem shapeE_of (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hS : ShInv P S) {q : Ctx}
    (hq : P.isRoot q) (hbot : PClause.bot ∉ S q) {lr : Ctx → Bool × GA F Con Rol → ℕ}
    (hord : ∀ v, OrdOK (trk P.fr) (lr v)) : ShapeE (stateE P S) P.fr lr q := by
  refine ⟨hwf.frInj, hord, fun u i h => ?_, hbot, fun c hc q' t hm => ?_, fun c hc a ha => ?_,
    fun v _ c hc q' t hm => ?_, fun v _ a ha => hwf.coreI v a ha, fun v c hc s t hm => ?_,
    fun v c hc q' t hm => ?_⟩
  · exact succE_notRoot hwf h hq
  · exact (((hS q c hc).1 _ hm).2 q' t rfl).2 hq
  · rcases Finset.mem_union.1 ha with h | h
    · exact ((hS q c hc).1 a h).1.1 hq
    · exact ((hS q c hc).2 a h).1 hq
  · exact (((hS v c hc).1 _ hm).2 q' t rfl).1
  · rcases Finset.mem_union.1 hm with h | h
    · exact ((hS v c hc).1 _ h).1.2.1 s t rfl
    · exact ((hS v c hc).2 _ h).2.1 s t rfl
  · rcases Finset.mem_union.1 hm with h | h
    · exact ((hS v c hc).1 _ h).1.2.2 q' t rfl
    · exact ((hS v c hc).2 _ h).2.2 q' t rfl

end Shape

/-! ## Exact answers of the saturated state -/

section Exact

variable [Fintype Ctx]

/-- Consistency with equality. -/
def ConsistentE (O : List (OClauseE F Con Rol)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D), ModelE I O ∧ Nonempty D

/-- **Unsatisfiability with equality, end to end at the procedure level.**
For a guarded ontology with equality that meets `IneqOK`, `A` is
unsatisfiable iff the saturated query context of `A` holds the empty
clause. -/
theorem kmE_unsat_iff (hwf : P.WF) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    (hord : ∀ v, OrdOK (trk P.fr) (lr v)) (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q) {A : Con}
    (hcore : P.core q = {.p (.c A) none}) :
    UnsatE P.O A ↔ PClause.bot ∈ saturateE P q :=
  unsatE_iff (st := stateE P (saturateE P)) (closedE_of_fixed hwf hc saturateE_fixed)
    (fun hb => shapeE_of hwf (shInv_run hwf _) hq hb hord) hwf.guarded hineq hcore
    (validE_run hwf _ q)

/-- **Subsumption with equality, end to end at the procedure level.** For a
concept `B` whose atom `B(x)` lies below every other concept atom over `x`
in the root's order: `A ⊑ B` iff the saturated query context of `A` holds
the empty clause or the unit `→ B(x)`. -/
theorem kmE_entails_iff (hwf : P.WF) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    (hord : ∀ v, OrdOK (trk P.fr) (lr v)) (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q)
    {A B : Con} (hcore : P.core q = {.p (.c A) none})
    (hB : ∀ C, C ≠ B → lr q (true, .p (.c B) none) < lr q (true, .p (.c C) none)) :
    EntailsE P.O A B ↔
      PClause.bot ∈ saturateE P q ∨ unitG (.p (.c B) none) ∈ saturateE P q := by
  by_cases hb : PClause.bot ∈ saturateE P q
  · refine iff_of_true (fun D I hm d hA => ?_) (Or.inl hb)
    exact absurd hA ((kmE_unsat_iff hwf hc hord hineq hq hcore).2 hb D I hm d)
  have hS := shInv_run hwf (P := P) (Fintype.card Ctx * Fintype.card (GC F Con Rol))
  have hsh := shapeE_of hwf hS hq hb hord
  rw [entailsE_iff (st := stateE P (saturateE P)) (closedE_of_fixed hwf hc saturateE_fixed) hsh
    hwf.guarded hineq hcore (validE_run hwf _ q)]
  · simp only [hb, false_or]; rfl
  · intro c hc a ha hne
    have hat := (hS q c hc).2 a ha
    simp only [rk]
    rcases a with ⟨s, t⟩ | ⟨q', t⟩
    · obtain ⟨hs, -, -, hsy⟩ := atOK_e hat
      have hlt : trk P.fr none < trk P.fr s := by
        rcases s with _ | _ | j
        · exact absurd rfl hs
        · exact absurd rfl (hsy hq).1
        · simp [trk]
      exact (hord q).pe true true s t (.c B) none hlt
    · rcases t with _ | _ | j
      · cases q' with
        | c C => exact hB C (fun h => hne (by rw [h]))
        | o R => exact absurd (by simp [SelfP]) (hat.2.2 _ _ rfl)
        | i R => exact absurd (by simp [SelfP]) (hat.2.2 _ _ rfl)
      · exact absurd (by simp [MentionsY]) (hat.1 hq)
      · exact (hord q).pp true true (.c B) q' none (some (.f j)) (by simp [trk])

/-- **Consistency with equality, end to end at the procedure level** (the
`⊤` context: a root with empty core). -/
theorem kmE_consistent_iff (hwf : P.WF) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    (hord : ∀ v, OrdOK (trk P.fr) (lr v)) (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q)
    (hcore : P.core q = ∅) :
    ConsistentE P.O ↔ PClause.bot ∉ saturateE P q := by
  constructor
  · rintro ⟨D, I, hm, ⟨d⟩⟩ hb
    obtain ⟨x, hx, -⟩ := validE_run hwf _ q _ hb D I hm d d (by simp [hcore])
      (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx
  · intro hb
    obtain ⟨D, I, d, hm, -, -⟩ := completenessE (st := stateE P (saturateE P))
      (closedE_of_fixed hwf hc saturateE_fixed) (shapeE_of hwf (shInv_run hwf _) hq hb hord)
      hwf.guarded hineq
    exact ⟨D, I, hm, ⟨d⟩⟩

end Exact

end ContextCalculus.CBAlg.EqProc
