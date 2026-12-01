import ContextCalculus.CBAlg.EqGlobal

/-!
# Completeness with equality without the predecessor-label offer

The engine offers the labels `B(y) → B(y)` (r-Succ) only when some ontology
clause has a backward role atom `R(s,x)` (engine.rs `clause_enables_rsucc`).
`EqGlobal.completenessE` asks for r-Succ closure (`ClosedE.rsucc`).  This file
removes that field for ontologies without backward role atoms, when no
context clause holds `R(x,y)` in its head (`NoOutY`; checked per run).

Proof by reduction, not by a second model construction: add the hypotheses
`B(y) → B(y)` for every concept `B` to every non-root context (`addHyp`).
The enlarged structure is closed with r-Succ (`closedE_addHyp`) and has the
same shape (`shapeE_addHyp`), and its root is unchanged, so
`completenessE` applied to it gives the readout for the original structure
(`completenessE0`).  Why the added clauses need nothing: a hypothesis
`B(y) → B(y)` can only be a Hyper premise for a body atom `B(z_j)` with
`σ(z_j) = y`; the guard of `z_j` is a forward atom `R(x,z_j)` (no backward
atoms), whose premise would need `R(x,y)` in a head, which no clause has; the
Eq rules cannot rewrite `y` (the smallest term); Pred with a hypothesis is
subsumed by its premise for `B(y)`.
-/

namespace ContextCalculus.CBAlg.EqGlobal

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Closure with equality without r-Succ. -/
structure ClosedE0 (O : List (OClauseE F Con Rol)) (st : CS F Con Rol Ctx) (fr : F → ℕ)
    (lr : Ctx → Bool × GA F Con Rol → ℕ) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, EqPred.Subsumed (unitG a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
    (∀ a ∈ bodyA σ oc, prem a ∈ st.S v ∧ PMax (lr v) (prem a) a) →
    Set.InjOn prem ↑(bodyA σ oc) → (∀ p ∈ oc.heq, ¬ Triv σ p) →
    EqPred.Subsumed (hyperG fr σ oc prem) (st.S v)
  eq : ∀ v, EqPred.Closed (trk fr) (lr v) (st.S v)
  succ : ∀ u, ∀ c ∈ st.S u, ∀ i q, PMax (lr u) c (.p q (some (.f i))) →
    ∃ v, st.succ u i = some v ∧ (EqPred.Subsumed (hypC (downA (.p q (some (.f i))))) (st.S v) ∨
      ∃ d ∈ st.S v, CoversE (st.S u) (lr v) i c (.p q (some (.f i))) d)
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, IsI a) →
    ∀ prem : GA F Con Rol → GC F Con Rol,
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ PMax (lr u) (prem a) (upA i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) → EqPred.Subsumed (predG i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v,
    EqPred.Subsumed (unitG (upA i a)) (st.S u)

theorem ClosedE.toE0 {O : List (OClauseE F Con Rol)} {st : CS F Con Rol Ctx} {fr : F → ℕ}
    {lr : Ctx → Bool × GA F Con Rol → ℕ} (h : ClosedE O st fr lr) : ClosedE0 O st fr lr :=
  ⟨h.core, h.hyper, h.eq, h.succ, h.pred, h.coreFact⟩

/-- No ontology clause has a backward role atom. -/
def NoInnE (O : List (OClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ a ∈ oc.body, ∀ R t, a ≠ .inn R t

/-- No context clause holds `R(x,y)` in its head. -/
def NoOutY (st : CS F Con Rol Ctx) : Prop :=
  ∀ v, ∀ c ∈ st.S v, ∀ R, MA.p (.o R) (some .y) ∉ c.pos

section AddHyp

variable [Fintype Con]

/-- The hypotheses `B(y) → B(y)`. -/
def hyps (Con : Type) [Fintype Con] (F Rol : Type) [DecidableEq F] [DecidableEq Con]
    [DecidableEq Rol] : Finset (GC F Con Rol) :=
  Finset.univ.image (fun B : Con => hypC (.p (.c B) (some .y)))

open Classical in
/-- Every non-root context with every hypothesis `B(y) → B(y)` added. -/
noncomputable def addHyp (st : CS F Con Rol Ctx) (q : Ctx) : CS F Con Rol Ctx where
  S v := if v = q then st.S v else st.S v ∪ hyps Con F Rol
  succ := st.succ
  core := st.core

variable {st : CS F Con Rol Ctx} {q : Ctx}

theorem addHyp_root : (addHyp st q).S q = st.S q := by
  classical
  simp [addHyp]

theorem mem_addHyp {v : Ctx} {c : GC F Con Rol} :
    c ∈ (addHyp st q).S v ↔ c ∈ st.S v ∨ (v ≠ q ∧ ∃ B : Con, c = hypC (.p (.c B) (some .y))) := by
  classical
  unfold addHyp
  by_cases h : v = q
  · simp [h]
  · simp only [h, if_false, Finset.mem_union, hyps, Finset.mem_image, Finset.mem_univ, true_and,
      ne_eq, not_false_eq_true]
    constructor
    · rintro (h1 | ⟨B, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨B, rfl⟩
    · rintro (h1 | ⟨B, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨B, rfl⟩

theorem sub_addHyp {v : Ctx} {c : GC F Con Rol} (h : EqPred.Subsumed c (st.S v)) :
    EqPred.Subsumed c ((addHyp st q).S v) := by
  obtain ⟨d, hd, h1, h2⟩ := h
  exact ⟨d, mem_addHyp.2 (Or.inl hd), h1, h2⟩

theorem sub_self {S : Finset (GC F Con Rol)} {c : GC F Con Rol} (h : c ∈ S) :
    EqPred.Subsumed c S := ⟨c, h, subset_rfl, subset_rfl⟩

theorem hypC_pos {a b : GA F Con Rol} (h : b ∈ (hypC a).pos) : b = a := by
  simpa [hypC] using h

theorem hypC_neg {a b : GA F Con Rol} (h : b ∈ (hypC a).neg) : b = a := by
  simpa [hypC] using h

theorem hypC_mlits {a : GA F Con Rol} {l : Bool × GA F Con Rol} (h : l ∈ mlits (hypC a)) :
    l.2 = a := by
  rcases mem_mlits.1 h with ⟨-, h⟩ | ⟨-, h⟩
  · exact hypC_pos h
  · exact hypC_neg h

theorem coversE_mono {Su Su' : Finset (GC F Con Rol)} (hsub : Su ⊆ Su') {lrv : Bool × GA F Con Rol → ℕ}
    {i : F} {c : GC F Con Rol} {a : GA F Con Rol} {d : GC F Con Rol} (h : CoversE Su lrv i c a d) :
    CoversE Su' lrv i c a d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun b hb => ?_, h3⟩
  obtain ⟨hI, e, he, he1, he2⟩ := h2 b hb
  exact ⟨hI, e, hsub he, he1, he2⟩

theorem st_sub_addHyp (v : Ctx) : st.S v ⊆ (addHyp st q).S v := fun _ h => mem_addHyp.2 (Or.inl h)

variable {O : List (OClauseE F Con Rol)} {fr : F → ℕ} {lr : Ctx → Bool × GA F Con Rol → ℕ}

/-- A body atom `B(y)` of an instance comes with a body atom `R(x,y)`. -/
theorem guard_of_cnY {oc : OClauseE F Con Rol} (hg : GuardedE oc) (hni : ∀ a ∈ oc.body, ∀ R t, a ≠ .inn R t)
    {σ : ℕ → NT F} {B : Con} (h : MA.p (.c B) (some .y) ∈ bodyA σ oc) :
    ∃ R, MA.p (.o R) (some .y) ∈ bodyA (Con := Con) σ oc := by
  simp only [bodyA, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hbe⟩ := h
  rcases b with B' | ⟨B', t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · simp [instA] at hbe
  · simp only [instA, MA.p.injEq, PS.c.injEq, Option.some.injEq] at hbe
    obtain ⟨rfl, ht⟩ := hbe
    rcases t with j | i
    · have hσ : σ j = .y := ht
      obtain ⟨g, hgb, hgj⟩ := hg.2.1 _ (List.mem_append_left _ hb) j rfl
      rcases g with _ | _ | ⟨R, t'⟩ | ⟨R, t'⟩
      · exact hgj.elim
      · exact hgj.elim
      · rcases t' with k | k
        · have hk : k = j := hgj
          subst hk
          refine ⟨R, ?_⟩
          simp only [bodyA, List.mem_toFinset, List.mem_map]
          exact ⟨_, hgb, by simp [instA, instT, hσ]⟩
        · exact hgj.elim
      · exact absurd rfl (hni _ hgb R t')
    · simp [instT] at ht
  · simp [instA] at hbe
  · simp [instA] at hbe

/-- **The enlarged structure is closed with r-Succ.** -/
theorem closedE_addHyp (hcl : ClosedE0 O st fr lr) (hsh : ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hni : NoInnE O) (hno : NoOutY st) :
    ClosedE O (addHyp st q) fr lr := by
  classical
  have hyp_of : ∀ {v c}, c ∈ (addHyp st q).S v → c ∉ st.S v →
      v ≠ q ∧ ∃ B : Con, c = hypC (.p (.c B) (some .y)) := by
    intro v c h1 h2
    rcases mem_addHyp.1 h1 with h | h
    · exact absurd h h2
    · exact h
  refine ⟨fun v a ha => sub_addHyp (hcl.core v a ha), ?_, ?_, ?_, ?_, ?_,
    fun u i v hs a ha => sub_addHyp (hcl.coreFact u i v hs a ha)⟩
  · -- Hyper
    intro v oc hoc σ prem hp hinj hnt
    by_cases hall : ∀ a ∈ bodyA σ oc, prem a ∈ st.S v
    · exact sub_addHyp (hcl.hyper v oc hoc σ prem (fun a ha => ⟨hall a ha, (hp a ha).2⟩) hinj hnt)
    · exfalso
      push Not at hall
      obtain ⟨a, ha, hna⟩ := hall
      obtain ⟨-, B, hB⟩ := hyp_of (hp a ha).1 hna
      have haB : a = .p (.c B) (some .y) := by
        have := (hp a ha).2.1
        rw [hB] at this
        exact hypC_pos this
      rw [haB] at ha
      obtain ⟨R, hR⟩ := guard_of_cnY (hg oc hoc) (hni oc hoc) ha
      obtain ⟨hm, hpm⟩ := hp _ hR
      rcases mem_addHyp.1 hm with h | ⟨-, B', hB'⟩
      · exact hno v _ h R hpm.1
      · rw [hB'] at hpm
        have := hypC_pos hpm.1
        simp at this
  · -- Eq
    intro v
    have hc := hcl.eq v
    have notHypE : ∀ {c s t b}, c ∈ (addHyp st q).S v → IsMax (lr v) c (b, MA.e s t) → c ∈ st.S v := by
      intro c s t b hc hm
      by_contra hn
      obtain ⟨-, B, rfl⟩ := hyp_of hc hn
      have := hypC_mlits hm.1
      simp at this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c₀ hc₀ c hc' s t u h1 h2 hne
      exact sub_addHyp (hc.supP c₀ (notHypE hc₀ h1) c (notHypE hc' h2) s t u h1 h2 hne)
    · intro c₀ hc₀ c hc' s t u h1 h2
      exact sub_addHyp (hc.supN c₀ (notHypE hc₀ h1) c (notHypE hc' h2) s t u h1 h2)
    · intro c hc' s t t' h1 h2 h3
      exact sub_addHyp (hc.fact c (notHypE hc' h1) s t t' h1 h2 h3)
    · intro c₀ hc₀ c hc' s t q' h1 h2
      have hc₀' := notHypE hc₀ h1
      by_cases hcs : c ∈ st.S v
      · rcases hc.supR c₀ hc₀' c hcs s t q' h1 h2 with h | h
        · exact Or.inl (sub_addHyp h)
        · exact Or.inr (sub_addHyp h)
      · exfalso
        obtain ⟨-, B, rfl⟩ := hyp_of hc' hcs
        have hs : MA.p q' s = MA.p (.c B) (some .y) := hypC_mlits h2.1
        simp only [MA.p.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        have hmem : MA.e (some .y) t ∈ c₀.neg ∪ c₀.pos := by
          rcases mem_mlits.1 h1.1 with ⟨-, h⟩ | ⟨h, -⟩
          · exact Finset.mem_union_right _ h
          · cases h
        have := (hsh.eqF v c₀ hc₀' _ _ hmem).2.2
        simp [trk] at this
  · -- Succ
    intro u c hc i q' hm
    by_cases hcs : c ∈ st.S u
    · obtain ⟨v, hv, h⟩ := hcl.succ u c hcs i q' hm
      refine ⟨v, hv, ?_⟩
      rcases h with h | ⟨d, hd, hcov⟩
      · exact Or.inl (sub_addHyp h)
      · exact Or.inr ⟨d, st_sub_addHyp v hd, coversE_mono (st_sub_addHyp u) hcov⟩
    · exfalso
      obtain ⟨-, B, rfl⟩ := hyp_of hc hcs
      have := hypC_pos hm.1
      simp at this
  · -- r-Succ
    intro u c hc B hm i v hs
    have hvq : v ≠ q := fun h => hsh.notTarget u i (h ▸ hs)
    exact sub_self (mem_addHyp.2 (Or.inr ⟨hvq, B, rfl⟩))
  · -- Pred
    intro u i v hs c hc hI prem hp hinj
    have hvq : v ≠ q := fun h => hsh.notTarget u i (h ▸ hs)
    by_cases hcs : c ∈ st.S v
    · have hns : ∀ a ∈ c.neg ∪ (addHyp st q).core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t := by
        intro a ha
        rcases Finset.mem_union.1 ha with h | h
        · refine ⟨hI a (Finset.mem_union_left _ h), fun q' t he => ?_⟩
          subst he
          exact hsh.noSelf v c hcs q' t (Finset.mem_union_left _ h)
        · exact hsh.coreI v hvq a h
      have hpu : ∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u := by
        intro a ha
        by_contra hn
        obtain ⟨-, B, hB⟩ := hyp_of (hp a ha).1 hn
        have := (hp a ha).2.1
        rw [hB] at this
        have hup := hypC_pos this
        obtain ⟨q'', t'', he, ht, -⟩ := upA_cases i (hns a ha).1 (hns a ha).2
        rw [he] at hup
        simp only [MA.p.injEq] at hup
        obtain ⟨-, rfl⟩ := hup
        rcases ht with h | h <;> cases h
      exact sub_addHyp (hcl.pred u i v hs c hcs hI prem
        (fun a ha => ⟨hpu a ha, (hp a ha).2⟩) hinj)
    · obtain ⟨-, B, rfl⟩ := hyp_of hc hcs
      have hBn : MA.p (.c B) (some .y) ∈ (hypC (F := F) (Rol := Rol) (.p (.c B) (some .y))).neg ∪
          (addHyp st q).core v := Finset.mem_union_left _ (by simp [hypC])
      obtain ⟨hpm, hpmax⟩ := hp _ hBn
      refine ⟨prem (.p (.c B) (some .y)), hpm, fun b hb => ?_, fun b hb => ?_⟩
      · exact Finset.mem_biUnion.2 ⟨_, hBn, hb⟩
      · by_cases hbe : b = upA i (.p (.c B) (some .y))
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨.p (.c B) (some .y), by simp [hypC], ?_⟩)
          exact hbe.symm
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, hBn, Finset.mem_erase.2 ⟨hbe, hb⟩⟩)

/-- **The enlarged structure has the same shape.** -/
theorem shapeE_addHyp (hsh : ShapeE st fr lr q) : ShapeE (addHyp st q) fr lr q := by
  classical
  have cases' : ∀ {v c}, c ∈ (addHyp st q).S v →
      c ∈ st.S v ∨ (v ≠ q ∧ ∃ B : Con, c = hypC (.p (.c B) (some .y))) := mem_addHyp.1
  refine ⟨hsh.frInj, hsh.ord, hsh.notTarget, ?_, ?_, ?_, ?_, hsh.coreI, ?_, ?_⟩
  · rw [addHyp_root]; exact hsh.noBot
  · intro c hc; rw [addHyp_root] at hc; exact hsh.rootBody c hc
  · intro c hc; rw [addHyp_root] at hc; exact hsh.rootNoY c hc
  · intro v hv c hc q' t ht
    rcases cases' hc with h | ⟨-, B, rfl⟩
    · exact hsh.bodyI v hv c h q' t ht
    · rw [hypC_neg ht]; trivial
  · intro v c hc s t ht
    rcases cases' hc with h | ⟨-, B, rfl⟩
    · exact hsh.eqF v c h s t ht
    · exfalso
      rcases Finset.mem_union.1 ht with h | h
      · have := hypC_neg h; simp at this
      · have := hypC_pos h; simp at this
  · intro v c hc q' t ht
    rcases cases' hc with h | ⟨-, B, rfl⟩
    · exact hsh.noSelf v c h q' t ht
    · have : MA.p q' t = MA.p (.c B) (some .y) := by
        rcases Finset.mem_union.1 ht with h | h
        · exact hypC_neg h
        · exact hypC_pos h
      simp only [MA.p.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      simp [SelfP]

/-- **Completeness with equality without the label offer**, for ontologies
without backward role atoms and structures whose clauses never hold
`R(x,y)` in the head. -/
theorem completenessE0 [Fintype F] (hcl : ClosedE0 O st fr lr) (hsh : ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O) (hni : NoInnE O) (hno : NoOutY st) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), ModelE I O ∧
      (∀ A, MA.p (.c A) none ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B) none →
          rk (lr q) (.p (.c B) none) < rk (lr q) a) →
        unitG (.p (.c B) none) ∉ st.S q → ¬ I.conc B d := by
  obtain ⟨D, I, d, hm, hcore, hread⟩ :=
    completenessE (closedE_addHyp hcl hsh hg hni hno) (shapeE_addHyp hsh) hg hineq
  refine ⟨D, I, d, hm, hcore, fun B hmin hunit => hread B ?_ ?_⟩
  · rw [addHyp_root]; exact hmin
  · rw [addHyp_root]; exact hunit

end AddHyp

end ContextCalculus.CBAlg.EqGlobal
