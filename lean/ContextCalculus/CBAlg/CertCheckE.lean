import ContextCalculus.CBAlg.EqRustT
import ContextCalculus.CBAlg.EqNoOffer
import ContextCalculus.CBAlg.CertCheck

/-!
# An executable checker for one run state with equality (docs/CB-RUST-REFINEMENT.md)

The equality analogue of `CertCheck`.  The data is KM's terminal snapshot
decoded into the ground clauses of `EqGlobal` (atoms `MA (LT F) (PS Con Rol)`:
equations between local terms, predicate atoms over one term) and ontology
clauses with equality heads (`OClauseE`: functional roles, `≤ n R.C`,
`≥ n R.C`).  `checkE` is a Boolean function.  It checks every rule of
`EqGlobal.ClosedE` (Hyper with equality heads, Eq into equations,
inequations and predicate atoms, Factor, Succ, r-Succ, Pred, core facts)
for every premise that is maximal in the *engine's* order `EqRust.engLt`
(calc.rs `lteq`), and the shape `ShapeE`.  Since every literal maximal for
the rank `rlr B` is maximal for `engLt` (`rlr_ext`), acceptance gives
`ClosedE` and `ShapeE` for `rlr B` and every `B` at once (`checkE_sound`),
and `completenessE` gives the readouts `checkE_entails`, `checkE_unsat`,
`checkE_consistent`.  Runs with r-Succ off (no backward role atom in the
ontology) pass without r-Succ closure when no context clause holds `R(x,y)`
in its head (`noOfferB`; `EqNoOffer.completenessE0`).  The data is a witness: nothing about how it was
produced is assumed.
-/

set_option linter.unusedSectionVars false

namespace ContextCalculus.CBAlg.CheckE

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.EqPred
  ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqRust ContextCalculus.CBAlg.EqRustT ContextCalculus.CBAlg.EqProc

open ContextCalculus.CBAlg.Check (allFns allFns_complete zOf guardsB guardsB_iff mem_of_lookup)

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-! ## The engine's order, decided -/

section Order

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

instance lex3_dec (a b : ℕ × ℕ × ℕ) : Decidable (EqRust.lex3 a b) := by
  unfold EqRust.lex3; infer_instance

instance ppLtT_dec (q q' : PS Con Rol) (u : EqGlobal.LT F) : Decidable (ppLtT fr rid ct q q' u) := by
  cases q <;> cases q' <;> simp only [ppLtT] <;> infer_instance

instance sameLtT_dec (l l' : Bool × GA F Con Rol) : Decidable (sameLtT fr rid ct l l') := by
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩ <;> rcases l' with ⟨b', ⟨s', t'⟩ | ⟨q', u'⟩⟩ <;>
    simp only [sameLtT] <;> infer_instance

instance engLtT_dec (l l' : Bool × GA F Con Rol) : Decidable (engLtT fr rid ct l l') := by
  unfold engLtT; infer_instance

end Order

/-! ## The data -/

/-- A clause as two lists (body with inequations, head with equations). -/
abbrev ECl (F Con Rol : Type) := List (GA F Con Rol) × List (GA F Con Rol)

def toMC (l : ECl F Con Rol) : GC F Con Rol := ⟨l.1.toFinset, l.2.toFinset⟩

structure ECtxD (F Con Rol : Type) where
  S : List (ECl F Con Rol)
  core : List (GA F Con Rol)
  succ : List (F × ℕ)
  root : Bool

structure SnapE (F Con Rol : Type) where
  O : List (OClauseE F Con Rol)
  ctxs : Array (ECtxD F Con Rol)

namespace SnapE

variable (s : SnapE F Con Rol)

abbrev Ctx := Fin s.ctxs.size

def ctx (v : s.Ctx) : ECtxD F Con Rol := s.ctxs[v]

def target (t : ℕ) : Option s.Ctx := if h : t < s.ctxs.size then some ⟨t, h⟩ else none

def st : CS F Con Rol s.Ctx where
  S v := ((s.ctx v).S.map toMC).toFinset
  succ v i := ((s.ctx v).succ.lookup i).bind s.target
  core v := (s.ctx v).core.toFinset

def edges (c : ECtxD F Con Rol) : List (F × s.Ctx) :=
  c.succ.filterMap (fun p => (s.target p.2).map (fun v => (p.1, v)))

theorem edge_of_succ {u : s.Ctx} {i : F} {v : s.Ctx} (h : s.st.succ u i = some v) :
    (i, v) ∈ s.edges (s.ctx u) := by
  simp only [st, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hv⟩ := h
  exact List.mem_filterMap.2 ⟨(i, t), mem_of_lookup ht, by simp [hv]⟩

theorem mem_st_S {u : s.Ctx} {c : GC F Con Rol} (h : c ∈ s.st.S u) :
    ∃ l ∈ (s.ctx u).S, toMC l = c := List.mem_map.1 (List.mem_toFinset.1 h)

end SnapE

/-! ## Maximality and subsumption -/

section Max

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

/-- Engine maximality of a head atom (`EMx`) on a list clause. -/
def emxB (l : ECl F Con Rol) (a : GA F Con Rol) : Bool :=
  l.2.contains a && l.2.all (fun b => !decide (engLtT fr rid ct (true, a) (true, b))) &&
    l.1.all (fun b => match b with
      | .e s t => !decide (engLtT fr rid ct (true, a) (false, .e s t))
      | .p _ _ => true)

/-- Engine maximality of a literal (`EMxl`) on a list clause. -/
def emxlB (l : ECl F Con Rol) (x : Bool × GA F Con Rol) : Bool :=
  (if x.1 then l.2.contains x.2 else l.1.contains x.2) &&
    l.2.all (fun b => !decide (engLtT fr rid ct x (true, b))) &&
    l.1.all (fun b => match b with
      | .e s t => !decide (engLtT fr rid ct x (false, .e s t))
      | .p _ _ => true)

variable [Fintype F] [Fintype Con] [Fintype Rol]

theorem emxB_of_pmax (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) {l : ECl F Con Rol}
    {a : GA F Con Rol} (h : PMax (rlrT fr rid ct B) (toMC l) a) : emxB fr rid ct l a = true := by
  obtain ⟨ha, hpos, hneg⟩ := h
  simp only [emxB, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine ⟨⟨List.mem_toFinset.1 ha, fun b hb hlt => ?_⟩, fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba; exact engLtT_irrefl hfr hirr htr _ hlt
    · exact absurd (hpos b (List.mem_toFinset.2 hb) hba) (not_lt.2 (le_of_lt (rlrT_ext hfr hirr htr hB hlt)))
  · rcases b with ⟨s, t⟩ | ⟨q, u⟩
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hlt
      exact absurd (hneg s t (List.mem_toFinset.2 hb)) (not_lt.2 (le_of_lt (rlrT_ext hfr hirr htr hB hlt)))
    · rfl

theorem emxlB_of_ismax (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) {l : ECl F Con Rol}
    {x : Bool × GA F Con Rol} (h : EqPred.IsMax (rlrT fr rid ct B) (toMC l) x) :
    emxlB fr rid ct l x = true := by
  obtain ⟨hx, hle⟩ := h
  have hlt : ∀ l', l' ∈ mlits (toMC l) → ¬ engLtT fr rid ct x l' := fun l' hl' h =>
    absurd (hle l' hl') (not_le.2 (rlrT_ext hfr hirr htr hB h))
  simp only [emxlB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨?_, fun b hb => hlt _ (mem_mlits.2 (Or.inl ⟨rfl, List.mem_toFinset.2 hb⟩))⟩, fun b hb => ?_⟩
  · rcases mem_mlits.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, toMC] at h2 ⊢; exact h2
    · simp [h1, toMC] at h2 ⊢; exact h2
  · rcases b with ⟨s, t⟩ | ⟨q, u⟩
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hlt _ (mem_mlits.2 (Or.inr ⟨rfl, List.mem_toFinset.2 hb⟩))
    · rfl

end Max

def subB (c : GC F Con Rol) (S : List (ECl F Con Rol)) : Bool :=
  S.any (fun d => d.1.all (fun a => decide (a ∈ c.neg)) && d.2.all (fun a => decide (a ∈ c.pos)))

theorem subB_sound {c : GC F Con Rol} {S : List (ECl F Con Rol)}
    (h : subB c S = true) : EqPred.Subsumed c (S.map toMC).toFinset := by
  simp only [subB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hn, hp⟩ := h
  refine ⟨toMC d, List.mem_toFinset.2 (List.mem_map_of_mem hd), ?_, ?_⟩
  · intro a ha; exact hn a (List.mem_toFinset.1 ha)
  · intro a ha; exact hp a (List.mem_toFinset.1 ha)

def injBE {α β : Type} [DecidableEq α] [DecidableEq β] (ib : List α) (prem : α → β) : Bool :=
  ib.all (fun a => ib.all (fun b => !decide (prem a = prem b) || decide (a = b)))

theorem injBE_of {α β : Type} [DecidableEq α] [DecidableEq β] {ib : List α} {prem prem' : α → β}
    {X : Set α} (hib : ∀ a, a ∈ ib → a ∈ X) (heq : ∀ a ∈ ib, prem' a = prem a)
    (hinj : Set.InjOn prem X) : injBE ib prem' = true := by
  unfold injBE
  refine List.all_eq_true.2 (fun a ha => List.all_eq_true.2 (fun b hbm => ?_))
  by_cases he : prem' a = prem' b
  · rw [heq a ha, heq b hbm] at he
    simp [hinj (hib a ha) (hib b hbm) he]
  · simp [he]

/-! ## Hyper with equality heads -/

section Hyper

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

def ntOfG : GA F Con Rol → Option (NT F)
  | .p _ (some n) => some n
  | _ => none

def termsOfE (S : List (ECl F Con Rol)) : List (NT F) :=
  (S.flatMap (fun l => l.2.filterMap ntOfG)).dedup

def zT : OT F → Option ℕ
  | .z j => some j
  | .f _ => none

/-- Every ontology term of a clause. -/
def otsOf (oc : OClauseE F Con Rol) : List (OT F) :=
  (oc.body ++ oc.head).filterMap OA.term? ++ (oc.heq ++ oc.hne).flatMap (fun p => [p.1, p.2])

def varsOfE (oc : OClauseE F Con Rol) : List ℕ := ((otsOf oc).filterMap zT).dedup

/-- Symbol of an atom: predicate and whether the term is `x`. -/
def lsymE : GA F Con Rol → Option (PS Con Rol × Bool)
  | .p q t => some (q, t.isNone)
  | .e _ _ => none

def osymE : OA F Con Rol → PS Con Rol × Bool
  | .cx B => (.c B, true)
  | .cn B _ => (.c B, false)
  | .out R _ => (.o R, false)
  | .inn R _ => (.i R, false)

theorem lsymE_inst (σ : ℕ → NT F) (a : OA F Con Rol) : lsymE (instA σ a) = some (osymE a) := by
  cases a <;> rfl

def maxSymsE (S : List (ECl F Con Rol)) : List (PS Con Rol × Bool) :=
  S.flatMap (fun l => (l.2.filter (emxB fr rid ct l)).filterMap lsymE)

def candsE (S : List (ECl F Con Rol)) (a : GA F Con Rol) : List (GC F Con Rol) :=
  (S.filter (fun l => emxB fr rid ct l a)).map toMC

/-- Hyper closure of one context for one ontology clause. -/
def hyperOKE (ms : List (PS Con Rol × Bool)) (S : List (ECl F Con Rol)) (oc : OClauseE F Con Rol) :
    Bool :=
  oc.body.any (fun b => !(ms.contains (osymE b))) ||
  (allFns NT.y (fun _ => termsOfE S) (varsOfE oc)).all (fun σ =>
    oc.heq.any (fun p => decide (Triv σ p)) ||
    let ib := (oc.body.map (instA σ)).dedup
    (allFns PClause.bot (candsE fr rid ct S) ib).all (fun prem =>
      !(injBE ib prem) || subB (hyperG fr σ oc prem) S))

theorem instT_congr {σ σ' : ℕ → NT F} {t : OT F} (h : ∀ j, t = .z j → σ' j = σ j) :
    instT σ' t = instT σ t := by
  cases t with
  | z j => exact h j rfl
  | f i => rfl

theorem instA_congr {σ σ' : ℕ → NT F} {a : OA F Con Rol}
    (h : ∀ t, a.term? = some t → instT σ' t = instT σ t) : instA σ' a = instA σ a := by
  cases a with
  | cx B => rfl
  | cn B t => simp only [instA, h t rfl]
  | out R t => simp only [instA, h t rfl]
  | inn R t => simp only [instA, h t rfl]

theorem hyperG_congr {σ σ' : ℕ → NT F} {oc : OClauseE F Con Rol}
    (h : ∀ j ∈ varsOfE oc, σ' j = σ j) (prem : GA F Con Rol → GC F Con Rol) :
    bodyA σ' oc = bodyA σ oc ∧ hyperG fr σ' oc prem = hyperG fr σ oc prem ∧
      (∀ p ∈ oc.heq, Triv σ' p ↔ Triv σ p) := by
  have hT : ∀ t ∈ otsOf oc, instT σ' t = instT σ t := by
    intro t ht
    apply instT_congr
    intro j hj
    subst hj
    exact h j (List.mem_dedup.2 (List.mem_filterMap.2 ⟨_, ht, rfl⟩))
  have hA : ∀ a ∈ oc.body ++ oc.head, instA σ' a = instA σ a := fun a ha =>
    instA_congr (fun t ht => hT t (List.mem_append_left _ (List.mem_filterMap.2 ⟨a, ha, ht⟩)))
  have hP : ∀ p ∈ oc.heq ++ oc.hne, instT σ' p.1 = instT σ p.1 ∧ instT σ' p.2 = instT σ p.2 :=
    fun p hp => ⟨hT _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
      hT _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩
  have hQ : ∀ p ∈ oc.heq ++ oc.hne, instQ (Con := Con) (Rol := Rol) fr σ' p = instQ fr σ p := by
    intro p hp; simp only [instQ, (hP p hp).1, (hP p hp).2]
  have hTr : ∀ p ∈ oc.heq ++ oc.hne, Triv σ' p ↔ Triv σ p := by
    intro p hp; simp only [Triv, (hP p hp).1, (hP p hp).2]
  have hB : bodyA σ' oc = bodyA σ oc := by
    simp only [bodyA, List.map_congr_left (fun a ha => hA a (List.mem_append_left _ ha))]
  refine ⟨hB, ?_, fun p hp => hTr p (List.mem_append_left _ hp)⟩
  have h1 : oc.hne.filter (fun p => ¬ Triv σ' p) = oc.hne.filter (fun p => ¬ Triv σ p) :=
    List.filter_congr (fun p hp => by
      simp only [hTr p (List.mem_append_right _ hp)])
  have h2 : (oc.hne.filter (fun p => ¬ Triv σ p)).map (instQ (Con := Con) (Rol := Rol) fr σ') =
      (oc.hne.filter (fun p => ¬ Triv σ p)).map (instQ fr σ) :=
    List.map_congr_left (fun p hp => hQ p (List.mem_append_right _ (List.mem_filter.1 hp).1))
  have h3 : oc.head.map (instA σ') = oc.head.map (instA (Con := Con) (Rol := Rol) σ) :=
    List.map_congr_left (fun a ha => hA a (List.mem_append_right _ ha))
  have h4 : oc.heq.map (instQ (Con := Con) (Rol := Rol) fr σ') = oc.heq.map (instQ fr σ) :=
    List.map_congr_left (fun p hp => hQ p (List.mem_append_left _ hp))
  simp only [hyperG, hB, h1, h2, h3, h4]

theorem hyperOKE_sound {ms : List (PS Con Rol × Bool)} {S : List (ECl F Con Rol)}
    {oc : OClauseE F Con Rol} (hg : GuardedE oc)
    (hms : ∀ x ∈ maxSymsE fr rid ct S, x ∈ ms) (h : hyperOKE fr rid ct ms S oc = true)
    (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol)
    (hp : ∀ a ∈ bodyA σ oc, ∃ l ∈ S, toMC l = prem a ∧ emxB fr rid ct l a = true)
    (hinj : Set.InjOn prem ↑(bodyA σ oc)) (hnt : ∀ p ∈ oc.heq, ¬ Triv σ p) :
    EqPred.Subsumed (hyperG fr σ oc prem) (S.map toMC).toFinset := by
  have hb : ∀ b ∈ oc.body, instA σ b ∈ bodyA σ oc := fun b hb =>
    List.mem_toFinset.2 (List.mem_map_of_mem hb)
  have hin : ∀ {l : ECl F Con Rol} {a}, emxB fr rid ct l a = true → a ∈ l.2 := fun hm =>
    List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hm).1).1
  unfold hyperOKE at h
  rcases Bool.or_eq_true_iff.1 h with hq | hall
  · exfalso
    obtain ⟨b, hbm, hsym⟩ := List.any_eq_true.1 hq
    obtain ⟨l, hl, -, hmax⟩ := hp _ (hb b hbm)
    have : osymE b ∈ ms := by
      apply hms
      exact List.mem_flatMap.2 ⟨l, hl, List.mem_filterMap.2 ⟨instA σ b,
        List.mem_filter.2 ⟨hin hmax, hmax⟩, lsymE_inst σ b⟩⟩
    simp at hsym
    exact hsym this
  · -- the substitution's values on the clause's variables are terms of `S`
    have hguard : ∀ j, (∃ g ∈ oc.body, g.guards j) → σ j ∈ termsOfE S := by
      rintro j ⟨g, hgm, hgj⟩
      obtain ⟨l, hl, -, hmax⟩ := hp _ (hb g hgm)
      have hnt : ntOfG (instA σ g) = some (σ j) := by
        cases g with
        | cx B => exact absurd hgj (by simp [OA.guards])
        | cn B t => exact absurd hgj (by simp [OA.guards])
        | out R t => cases t with
          | z k => simp [OA.guards] at hgj; subst hgj; rfl
          | f i => exact absurd hgj (by simp [OA.guards])
        | inn R t => cases t with
          | z k => simp [OA.guards] at hgj; subst hgj; rfl
          | f i => exact absurd hgj (by simp [OA.guards])
      exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨l, hl, List.mem_filterMap.2 ⟨_, hin hmax, hnt⟩⟩)
    have hT : ∀ j ∈ varsOfE oc, σ j ∈ termsOfE S := by
      intro j hj
      obtain ⟨t, ht, hzt⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hj)
      have htz : t = .z j := by cases t <;> simp [zT] at hzt; rw [hzt]
      subst htz
      apply hguard
      rcases List.mem_append.1 ht with ha | hq
      · obtain ⟨a, ha, hat⟩ := List.mem_filterMap.1 ha
        exact hg.2.1 a ha j hat
      · obtain ⟨p, hp', hpt⟩ := List.mem_flatMap.1 hq
        refine hg.2.2 p hp' j ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
        rcases hpt with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
    obtain ⟨σ', hσ', hσeq⟩ := allFns_complete NT.y (fun _ => termsOfE S) (varsOfE oc) σ hT
    obtain ⟨hB, hH, hTr⟩ := hyperG_congr fr hσeq prem
    let ib := (oc.body.map (instA σ')).dedup
    have hib : ∀ a, a ∈ ib ↔ a ∈ bodyA σ oc := by
      intro a; rw [← hB]; simp only [ib, List.mem_dedup, bodyA, List.mem_toFinset]
    have hc : ∀ a ∈ ib, prem a ∈ candsE fr rid ct S a := by
      intro a ha
      obtain ⟨l, hl, hle, hmax⟩ := hp a ((hib a).1 ha)
      exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, hmax⟩, hle⟩
    obtain ⟨prem', hprem', hpeq⟩ := allFns_complete PClause.bot (candsE fr rid ct S) ib prem hc
    have h1 := (List.all_eq_true.1 hall) σ' hσ'
    have hntB : oc.heq.any (fun p => decide (Triv σ' p)) = false := by
      simp only [List.any_eq_false, decide_eq_true_eq]
      intro p hp' htr
      exact hnt p hp' ((hTr p hp').1 htr)
    rw [hntB, Bool.false_or] at h1
    have h2 := (List.all_eq_true.1 h1) prem' hprem'
    rw [injBE_of (fun a ha => (hib a).1 ha) hpeq hinj] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    have hres : hyperG fr σ' oc prem' = hyperG fr σ oc prem := by
      rw [← hH]
      unfold hyperG
      rw [hB]
      have e1 : (bodyA σ oc).biUnion (fun a => (prem' a).neg) = (bodyA σ oc).biUnion (fun a => (prem a).neg) :=
        Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hib a).2 ha)])
      have e2 : (bodyA σ oc).biUnion (fun a => (prem' a).pos.erase a) =
          (bodyA σ oc).biUnion (fun a => (prem a).pos.erase a) :=
        Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hib a).2 ha)])
      rw [e1, e2]
    rw [← hres]
    exact subB_sound h2

end Hyper

/-! ## Eq, Factor -/

section EqRules

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

/-- Eq and Factor closure of one context's clause list. -/
def eqOK (S : List (ECl F Con Rol)) : Bool :=
  S.all (fun l0 => l0.2.all (fun a0 => match a0 with
    | .e s t => !(emxlB fr rid ct l0 (true, .e s t)) ||
       (l0.2.all (fun a => match a with
          | .e s' t' => !(decide (s' = s) && decide (t' ≠ t)) ||
              subB (EqPred.fact (trk fr) (toMC l0) s t t') S
          | .p _ _ => true) &&
        S.all (fun l =>
          l.2.all (fun a => match a with
            | .e s' u => !(decide (s' = s) && decide (u ≠ t) && emxlB fr rid ct l (true, .e s u)) ||
                subB (EqPred.supP (trk fr) (toMC l0) (toMC l) s t u) S
            | .p q s' => !(decide (s' = s) && emxlB fr rid ct l (true, .p q s)) ||
                subB (EqPred.supR (toMC l0) (toMC l) s t q) S) &&
          l.1.all (fun a => match a with
            | .e s' u => !(decide (s' = s) && emxlB fr rid ct l (false, .e s u)) ||
                subB (EqPred.supN (trk fr) (toMC l0) (toMC l) s t u) S
            | .p _ _ => true)))
    | .p _ _ => true))

variable [Fintype F] [Fintype Con] [Fintype Rol]

theorem eqOK_sound (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) {S : List (ECl F Con Rol)}
    (h : eqOK fr rid ct S = true) :
    EqPred.Closed (trk fr) (rlrT fr rid ct B) (S.map toMC).toFinset := by
  have hget : ∀ {c₀ : GC F Con Rol}, c₀ ∈ (S.map toMC).toFinset → ∀ {s t},
      EqPred.IsMax (rlrT fr rid ct B) c₀ (true, .e s t) → ∃ l0 ∈ S, toMC l0 = c₀ ∧
      (l0.2.all (fun a => match a with
          | .e s' t' => !(decide (s' = s) && decide (t' ≠ t)) ||
              subB (EqPred.fact (trk fr) (toMC l0) s t t') S
          | .p _ _ => true) &&
        S.all (fun l =>
          l.2.all (fun a => match a with
            | .e s' u => !(decide (s' = s) && decide (u ≠ t) && emxlB fr rid ct l (true, .e s u)) ||
                subB (EqPred.supP (trk fr) (toMC l0) (toMC l) s t u) S
            | .p q s' => !(decide (s' = s) && emxlB fr rid ct l (true, .p q s)) ||
                subB (EqPred.supR (toMC l0) (toMC l) s t q) S) &&
          l.1.all (fun a => match a with
            | .e s' u => !(decide (s' = s) && emxlB fr rid ct l (false, .e s u)) ||
                subB (EqPred.supN (trk fr) (toMC l0) (toMC l) s t u) S
            | .p _ _ => true))) = true := by
    intro c₀ hc₀ s t hmax
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc₀)
    refine ⟨l0, hl0, rfl, ?_⟩
    have hmem : MA.e s t ∈ l0.2 := by
      rcases mem_mlits.1 hmax.1 with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact List.mem_toFinset.1 h2
      · exact absurd h1 (by simp)
    have h1 := (List.all_eq_true.1 ((List.all_eq_true.1 h) l0 hl0)) _ hmem
    simp only [emxlB_of_ismax fr rid ct hfr hirr htr B hB hmax, Bool.not_true, Bool.false_or] at h1
    exact h1
  have hmemS : ∀ {c : GC F Con Rol}, c ∈ (S.map toMC).toFinset → ∃ l ∈ S, toMC l = c := fun hc =>
    List.mem_map.1 (List.mem_toFinset.1 hc)
  have posOf : ∀ {l : ECl F Con Rol} {a}, (true, a) ∈ mlits (toMC l) → a ∈ l.2 := fun h => by
    rcases mem_mlits.1 h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact List.mem_toFinset.1 h2
    · exact absurd h1 (by simp)
  have negOf : ∀ {l : ECl F Con Rol} {a}, (false, a) ∈ mlits (toMC l) → a ∈ l.1 := fun h => by
    rcases mem_mlits.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 (by simp)
    · exact List.mem_toFinset.1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ hc₀ c hc s t u hm₀ hm hut
    obtain ⟨l0, -, rfl, hall⟩ := hget hc₀ hm₀
    obtain ⟨l, hl, rfl⟩ := hmemS hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    have := (hall.2 l hl).1 _ (posOf hm.1)
    simp only [emxlB_of_ismax fr rid ct hfr hirr htr B hB hm, hut, ne_eq, not_false_eq_true, decide_true,
      Bool.and_true, Bool.not_true, Bool.false_or] at this
    exact subB_sound this
  · intro c₀ hc₀ c hc s t u hm₀ hm
    obtain ⟨l0, -, rfl, hall⟩ := hget hc₀ hm₀
    obtain ⟨l, hl, rfl⟩ := hmemS hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    have := (hall.2 l hl).2 _ (negOf hm.1)
    simp only [emxlB_of_ismax fr rid ct hfr hirr htr B hB hm, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or] at this
    exact subB_sound this
  · intro c hc s t t' hm ht' hne
    obtain ⟨l0, -, rfl, hall⟩ := hget hc hm
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    have := hall.1 _ (List.mem_toFinset.1 ht')
    simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or] at this
    exact subB_sound this
  · intro c₀ hc₀ c hc s t q hm₀ hm
    obtain ⟨l0, -, rfl, hall⟩ := hget hc₀ hm₀
    obtain ⟨l, hl, rfl⟩ := hmemS hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    have := (hall.2 l hl).1 _ (posOf hm.1)
    simp only [emxlB_of_ismax fr rid ct hfr hirr htr B hB hm, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or] at this
    exact Or.inl (subB_sound this)

end EqRules

/-! ## Pred -/

section PredCheck

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

def isIB : GA F Con Rol → Bool
  | .p _ none => true
  | .p _ (some .y) => true
  | _ => false

theorem isIB_iff (a : GA F Con Rol) : isIB a = true ↔ IsI a := by
  rcases a with ⟨s, t⟩ | ⟨q, _ | _ | j⟩ <;> simp [isIB, IsI]

def predOKE (Su : List (ECl F Con Rol)) (i : F) (Sv : List (ECl F Con Rol))
    (corev : List (GA F Con Rol)) : Bool :=
  Sv.all (fun l => !((l.1 ++ l.2).all isIB) ||
    let nb := (l.1 ++ corev).dedup
    (allFns PClause.bot (fun a => candsE fr rid ct Su (upA i a)) nb).all (fun prem =>
      !(injBE nb prem) || subB (predG i (toMC l) corev.toFinset prem) Su))

theorem predOKE_sound {Su Sv : List (ECl F Con Rol)} {i : F} {corev : List (GA F Con Rol)}
    (h : predOKE fr rid ct Su i Sv corev = true) :
    ∀ c ∈ (Sv.map toMC).toFinset, (∀ a ∈ c.neg ∪ c.pos, IsI a) →
    ∀ prem : GA F Con Rol → GC F Con Rol,
    (∀ a ∈ c.neg ∪ corev.toFinset, ∃ m ∈ Su, toMC m = prem a ∧ emxB fr rid ct m (upA i a) = true) →
    Set.InjOn prem ↑(c.neg ∪ corev.toFinset) →
    EqPred.Subsumed (predG i c corev.toFinset prem) (Su.map toMC).toFinset := by
  intro c hc hI prem hp hinj
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  have h1 := (List.all_eq_true.1 h) l hl
  have hV : (l.1 ++ l.2).all isIB = true := by
    refine List.all_eq_true.2 (fun a ha => (isIB_iff a).2 (hI a ?_))
    rcases List.mem_append.1 ha with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.2 h)
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 h)
  rw [hV] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  let nb := (l.1 ++ corev).dedup
  have hnb : ∀ a, a ∈ nb ↔ a ∈ (toMC l).neg ∪ corev.toFinset := by
    intro a; simp [nb, toMC]
  have hc' : ∀ a ∈ nb, prem a ∈ candsE fr rid ct Su (upA i a) := by
    intro a ha
    obtain ⟨m, hm, hme, hmax⟩ := hp a ((hnb a).1 ha)
    exact List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, hmax⟩, hme⟩
  obtain ⟨prem', hprem', hpeq⟩ := allFns_complete PClause.bot
    (fun a => candsE fr rid ct Su (upA i a)) nb prem hc'
  have h2 := (List.all_eq_true.1 h1) prem' hprem'
  rw [injBE_of (fun a ha => (hnb a).1 ha) hpeq hinj] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have hres : predG i (toMC l) corev.toFinset prem' = predG i (toMC l) corev.toFinset prem := by
    unfold predG
    congr 1
    · exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hnb a).2 ha)])
    · congr 1
      exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hnb a).2 ha)])
  rw [← hres]
  exact subB_sound h2

end PredCheck

/-! ## Covering clauses for Succ -/

section Cover

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

/-- `d` (a successor clause) covers the Succ obligation of the head atom `a`
of `l` along `f_i`, with parent clauses `Su` (`EqGlobal.CoversE`). -/
def coverB (Su : List (ECl F Con Rol)) (i : F) (l : ECl F Con Rol) (a : GA F Con Rol)
    (d : ECl F Con Rol) : Bool :=
  d.2.contains (downA a) &&
  d.1.all (fun b => isIB b && Su.any (fun e => e.1.all (fun x => l.1.contains x) &&
    e.2.all (fun x => decide (x = upA i b) || (decide (x ≠ a) && l.2.contains x)))) &&
  d.2.all (fun b => decide (b = downA a) || (isIB b && decide (upA i b ≠ a) && l.2.contains (upA i b) &&
    decide (engLtT fr rid ct (true, b) (true, downA a))))

variable [Fintype F] [Fintype Con] [Fintype Rol]

theorem coverB_sound (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) {Su : List (ECl F Con Rol)}
    {i : F} {l : ECl F Con Rol} {a : GA F Con Rol} {d : ECl F Con Rol}
    (h : coverB fr rid ct Su i l a d = true) :
    CoversE (Su.map toMC).toFinset (rlrT fr rid ct B) i (toMC l) a (toMC d) := by
  simp only [coverB, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hda, hdn⟩, hdp⟩ := h
  refine ⟨List.mem_toFinset.2 hda, fun b hb => ?_, fun b hb hne => ?_⟩
  · obtain ⟨hI, e, he, hen, hep⟩ := hdn b (List.mem_toFinset.1 hb)
    refine ⟨(isIB_iff b).1 hI, toMC e, List.mem_toFinset.2 (List.mem_map_of_mem he), ?_, ?_⟩
    · intro x hx; exact List.mem_toFinset.2 (hen x (List.mem_toFinset.1 hx))
    · intro x hx
      obtain ⟨hxb, hxe⟩ := Finset.mem_erase.1 hx
      rcases hep x (List.mem_toFinset.1 hxe) with h1 | ⟨h1, h2⟩
      · exact absurd h1 hxb
      · exact Finset.mem_erase.2 ⟨h1, List.mem_toFinset.2 h2⟩
  · rcases hdp b (List.mem_toFinset.1 hb) with h1 | ⟨⟨⟨hI, hua⟩, hup⟩, hlt⟩
    · exact absurd h1 hne
    · exact ⟨(isIB_iff b).1 hI, Finset.mem_erase.2 ⟨hua, List.mem_toFinset.2 hup⟩,
        rlrT_ext hfr hirr htr hB hlt⟩

end Cover

/-! ## Ontology side conditions -/

def guardedEB (oc : OClauseE F Con Rol) : Bool :=
  oc.body.all (fun a => !a.hasF) &&
    (oc.body ++ oc.head).all (fun a => match zOf a with
      | none => true
      | some j => oc.body.any (guardsB j)) &&
    (oc.heq ++ oc.hne).all (fun p => [p.1, p.2].all (fun t => match t with
      | .z j => oc.body.any (guardsB j)
      | .f _ => true))

theorem guardedEB_sound {oc : OClauseE F Con Rol} (h : guardedEB oc = true) : GuardedE oc := by
  simp only [guardedEB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun a ha j hj => ?_, fun p hp j hj => ?_⟩
  · have h2 := h2 a ha
    have hz : zOf a = some j := by simp [zOf, hj]
    rw [hz] at h2
    obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 h2
    exact ⟨g, hg, (guardsB_iff j g).1 hgj⟩
  · have h3 := h3 p hp
    have : (OT.z j : OT F) ∈ [p.1, p.2] := by rcases hj with hj | hj <;> simp [hj]
    have h4 := h3 _ this
    obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 h4
    exact ⟨g, hg, (guardsB_iff j g).1 hgj⟩

def createsB (O : List (OClauseE F Con Rol)) (oc : OClauseE F Con Rol) : OT F → Bool
  | .z _ => true
  | .f i => O.any (fun oc' => oc'.body.all (fun a => oc.body.contains a) && oc'.heq.isEmpty &&
      oc'.hne.isEmpty && match oc'.head with
        | [a] => decide (a.term? = some (.f i))
        | _ => false)

theorem createsB_sound {O : List (OClauseE F Con Rol)} {oc : OClauseE F Con Rol} {t : OT F}
    (h : createsB O oc t = true) : Creates O oc t := by
  cases t with
  | z j => trivial
  | f i =>
    simp only [createsB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem, List.isEmpty_iff] at h
    obtain ⟨oc', ho, ⟨⟨hb, he⟩, hn⟩, hh⟩ := h
    refine ⟨oc', ho, hb, he, hn, ?_⟩
    match hm : oc'.head, hh with
    | [a], hh => exact ⟨a, rfl, of_decide_eq_true (by simpa [hm] using hh)⟩

def ineqOKB (O : List (OClauseE F Con Rol)) : Bool :=
  O.all (fun oc => oc.hne.all (fun p => createsB O oc p.1 && createsB O oc p.2))

theorem ineqOKB_sound {O : List (OClauseE F Con Rol)} (h : ineqOKB O = true) : IneqOK O := by
  intro oc hoc p hp
  have := (List.all_eq_true.1 ((List.all_eq_true.1 h) oc hoc)) p hp
  simp only [Bool.and_eq_true] at this
  exact ⟨createsB_sound this.1, createsB_sound this.2⟩

/-! ## The whole check -/

def selfB : GA F Con Rol → Bool
  | .p (.o _) none => true
  | .p (.i _) none => true
  | _ => false

theorem selfB_false {q : PS Con Rol} {t : EqGlobal.LT F} (h : selfB (.p q t : GA F Con Rol) = false) :
    ¬ SelfP q t := by
  rcases q with B | R | R <;> rcases t with _ | t <;> simp_all [selfB, SelfP]

def mentionsYB : GA F Con Rol → Bool
  | .e s t => s == some .y || t == some .y
  | .p _ t => t == some .y

theorem mentionsYB_false {a : GA F Con Rol} (h : mentionsYB a = false) : ¬ MentionsY a := by
  rcases a with ⟨s, t⟩ | ⟨q, t⟩ <;> simp_all [mentionsYB, MentionsY]

def eqFB (fr : F → ℕ) : GA F Con Rol → Bool
  | .e s t => s.isSome && t.isSome && decide (trk fr t < trk fr s)
  | .p _ _ => true

def isPB : GA F Con Rol → Bool
  | .p _ _ => true
  | .e _ _ => false

namespace SnapE

variable (s : SnapE F Con Rol) (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

def coreOK (c : ECtxD F Con Rol) : Bool := c.core.all (fun a => subB (unitG a) c.S)

def coreFactOK (c : ECtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => (s.ctx e.2).core.all (fun a => subB (unitG (upA e.1 a)) c.S))

def hyperAll (c : ECtxD F Con Rol) : Bool :=
  let ms := maxSymsE fr rid ct c.S
  s.O.all (fun oc => hyperOKE fr rid ct ms c.S oc)

def predAll (c : ECtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => predOKE fr rid ct c.S e.1 (s.ctx e.2).S (s.ctx e.2).core)

def succAll (u : s.Ctx) : Bool :=
  (s.ctx u).S.all (fun l => l.2.all (fun a => match a with
    | .p q (some (.f i)) => !(emxB fr rid ct l (.p q (some (.f i)))) ||
        match s.st.succ u i with
        | none => false
        | some v => subB (hypC (downA (.p q (some (.f i))))) (s.ctx v).S ||
            (s.ctx v).S.any (coverB fr rid ct (s.ctx u).S i l (.p q (some (.f i))))
    | _ => true))

def rsuccAll (c : ECtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => match a with
    | .p (.c B) none => !(emxB fr rid ct l (.p (.c B) none)) ||
        (s.edges c).all (fun e => subB (hypC (.p (.c B) (some .y))) (s.ctx e.2).S)
    | _ => true))

def shapeOK (c : ECtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => !(s.ctx e.2).root) &&
  c.core.all (fun a => isIB a && !selfB a) &&
  c.S.all (fun l => (l.1 ++ l.2).all (fun a => eqFB fr a && !selfB a)) &&
  (if c.root then c.S.all (fun l => l.1.all (fun a => !isPB a) && (l.1 ++ l.2).all (fun a => !mentionsYB a))
   else c.S.all (fun l => l.1.all (fun a => !isPB a || isIB a)))

/-- The ontology has no backward role atom in a body. -/
def noInnB (O : List (OClauseE F Con Rol)) : Bool :=
  O.all (fun oc => oc.body.all (fun a => match a with
    | .inn _ _ => false
    | _ => true))

/-- No clause of the context holds `R(x,y)` in its head. -/
def noOutYB (c : ECtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => match a with
    | .p (.o _) (some .y) => false
    | _ => true))

/-- Without r-Succ: no backward role atom, no clause head `R(x,y)`. -/
def noOfferB : Bool :=
  noInnB s.O && (List.finRange s.ctxs.size).all (fun u => noOutYB (s.ctx u))

/-- **The checker with equality.** r-Succ closure is asked unless the run
needs none (`noOfferB`). -/
def checkE : Bool :=
  s.O.all guardedEB && ineqOKB s.O &&
  (List.finRange s.ctxs.size).all (fun u =>
    let c := s.ctx u
    coreOK c && s.coreFactOK c && s.hyperAll fr rid ct c && eqOK fr rid ct c.S && s.predAll fr rid ct c &&
      s.succAll fr rid ct u && s.shapeOK fr c) &&
  ((List.finRange s.ctxs.size).all (fun u => s.rsuccAll fr rid ct (s.ctx u)) || s.noOfferB)

structure Facts : Prop where
  guarded : ∀ oc ∈ s.O, GuardedE oc
  ineq : IneqOK s.O
  core : ∀ u, coreOK (s.ctx u) = true
  coreFact : ∀ u, s.coreFactOK (s.ctx u) = true
  hyper : ∀ u, s.hyperAll fr rid ct (s.ctx u) = true
  eq : ∀ u, eqOK fr rid ct (s.ctx u).S = true
  pred : ∀ u, s.predAll fr rid ct (s.ctx u) = true
  succ : ∀ u, s.succAll fr rid ct u = true
  rsucc : (∀ u, s.rsuccAll fr rid ct (s.ctx u) = true) ∨ s.noOfferB = true
  shape : ∀ u, s.shapeOK fr (s.ctx u) = true

theorem facts_of (h : s.checkE fr rid ct = true) : s.Facts fr rid ct := by
  simp only [checkE, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hi⟩, hall⟩, hr⟩ := h
  have hu := fun u => hall u (List.mem_finRange u)
  simp only [Bool.and_eq_true] at hu
  exact ⟨fun oc hoc => guardedEB_sound (hg oc hoc), ineqOKB_sound hi, fun u => (hu u).1.1.1.1.1.1,
    fun u => (hu u).1.1.1.1.1.2, fun u => (hu u).1.1.1.1.2, fun u => (hu u).1.1.1.2,
    fun u => (hu u).1.1.2, fun u => (hu u).1.2,
    hr.imp (fun h u => h u (List.mem_finRange u)) id, fun u => (hu u).2⟩

theorem noInnB_sound {O : List (OClauseE F Con Rol)} (h : noInnB O = true) : NoInnE O := by
  intro oc hoc a ha R t hat
  simp only [noInnB, List.all_eq_true] at h
  have := h oc hoc a ha
  rw [hat] at this
  exact Bool.noConfusion this

theorem noOutY_of (h : s.noOfferB = true) : NoOutY s.st := by
  intro v c hc R hm
  simp only [noOfferB, Bool.and_eq_true, List.all_eq_true] at h
  have hv := h.2 v (List.mem_finRange v)
  obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
  simp only [noOutYB, List.all_eq_true] at hv
  have := hv l hl _ (List.mem_toFinset.1 hm)
  exact Bool.noConfusion this

variable [Fintype F] [Fintype Con] [Fintype Rol]

/-- **Closure without r-Succ**: an accepted snapshot is closed for the rank
`rlr B`, for every `B`. -/
theorem closedE0_of (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) :
    ClosedE0 s.O s.st fr (fun _ => rlrT fr rid ct B) := by
  have hf := s.facts_of fr rid ct h
  have pm : ∀ {u : s.Ctx} {c : GC F Con Rol}, c ∈ s.st.S u → ∀ {a}, PMax (rlrT fr rid ct B) c a →
      ∃ l ∈ (s.ctx u).S, toMC l = c ∧ emxB fr rid ct l a = true := by
    intro u c hc a hm
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    exact ⟨l, hl, rfl, emxB_of_pmax fr rid ct hfr hirr htr B hB hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    have := hf.core v
    simp only [coreOK, List.all_eq_true] at this
    exact subB_sound (this a (List.mem_toFinset.1 ha))
  · intro v oc hoc σ prem hp hinj hnt
    have := hf.hyper v
    simp only [hyperAll, List.all_eq_true] at this
    exact hyperOKE_sound fr rid ct (hf.guarded oc hoc) (fun x hx => hx) (this oc hoc) σ prem
      (fun a ha => pm (hp a ha).1 (hp a ha).2) hinj hnt
  · intro v
    exact eqOK_sound fr rid ct hfr hirr htr B hB (hf.eq v)
  · intro u c hc i q hm
    obtain ⟨l, hl, rfl, hmx⟩ := pm hc hm
    have := hf.succ u
    simp only [succAll, List.all_eq_true] at this
    have h1 := this l hl _ (List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hmx).1).1)
    simp only [hmx, Bool.not_true, Bool.false_or] at h1
    rcases hv : s.st.succ u i with _ | v
    · rw [hv] at h1; exact absurd h1 (by simp)
    · rw [hv] at h1
      refine ⟨v, rfl, ?_⟩
      rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
      · exact Or.inl (subB_sound h2)
      · obtain ⟨d, hd, hcov⟩ := List.any_eq_true.1 h2
        exact Or.inr ⟨toMC d, List.mem_toFinset.2 (List.mem_map_of_mem hd),
          coverB_sound fr rid ct hfr hirr htr B hB hcov⟩
  · intro u i v hs c hc hI prem hp hinj
    have := hf.pred u
    simp only [predAll, List.all_eq_true] at this
    exact predOKE_sound fr rid ct (this (i, v) (s.edge_of_succ hs)) c hc hI prem
      (fun a ha => pm (hp a ha).1 (hp a ha).2) hinj
  · intro u i v hs a ha
    have := hf.coreFact u
    simp only [coreFactOK, List.all_eq_true] at this
    exact subB_sound (this (i, v) (s.edge_of_succ hs) a (List.mem_toFinset.1 ha))

/-- **Closure with r-Succ**, when every context passed the r-Succ check. -/
theorem closedE_of (h : s.checkE fr rid ct = true) (hr : ∀ u, s.rsuccAll fr rid ct (s.ctx u) = true)
    (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (B : Option Con) (hB : BMin ct B) :
    ClosedE s.O s.st fr (fun _ => rlrT fr rid ct B) := by
  have h0 := s.closedE0_of fr rid ct h hfr hirr htr B hB
  refine ⟨h0.core, h0.hyper, h0.eq, h0.succ, ?_, h0.pred, h0.coreFact⟩
  intro u c hc B' hm i v hs
  obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
  have hmx := emxB_of_pmax fr rid ct hfr hirr htr B hB hm
  have := hr u
  simp only [rsuccAll, List.all_eq_true] at this
  have h1 := this l hl _ (List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hmx).1).1)
  simp only [hmx, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  exact subB_sound (h1 (i, v) (s.edge_of_succ hs))

/-- **Shape**: every root context without the empty clause meets `ShapeE`. -/
theorem shapeE_of (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hrid : Function.Injective rid) (B : Option Con) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) : ShapeE s.st fr (fun _ => rlrT fr rid ct B) q := by
  have hf := s.facts_of fr rid ct h
  have hsh : ∀ u : s.Ctx, ((s.edges (s.ctx u)).all (fun e => !(s.ctx e.2).root) = true) ∧
      (s.ctx u).core.all (fun a => isIB a && !selfB a) = true ∧
      (s.ctx u).S.all (fun l => (l.1 ++ l.2).all (fun a => eqFB fr a && !selfB a)) = true ∧
      (if (s.ctx u).root then (s.ctx u).S.all (fun l => l.1.all (fun a => !isPB a) &&
          (l.1 ++ l.2).all (fun a => !mentionsYB a))
        else (s.ctx u).S.all (fun l => l.1.all (fun a => !isPB a || isIB a))) = true := by
    intro u
    have := hf.shape u
    simp only [shapeOK, Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have memU : ∀ {l : ECl F Con Rol} {a}, a ∈ (toMC l).neg ∪ (toMC l).pos → a ∈ l.1 ++ l.2 := by
    intro l a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact List.mem_append_left _ (List.mem_toFinset.1 h)
    · exact List.mem_append_right _ (List.mem_toFinset.1 h)
  have hat : ∀ v, ∀ c ∈ s.st.S v, ∀ a ∈ c.neg ∪ c.pos, eqFB fr a = true ∧ selfB a = false := by
    intro v c hc a ha
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hsh v).2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this l hl a (memU ha)
  refine ⟨hfr, fun _ => rlrT_ordOK (rid := rid) (ct := ct) hfr hrid B, ?_, hbot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u i hs
    have := (hsh u).1
    simp only [List.all_eq_true, Bool.not_eq_true'] at this
    have h1 := this (i, q) (s.edge_of_succ hs)
    rw [hq] at h1
    exact Bool.noConfusion h1
  · intro c hc q' t hmem
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hsh q).2.2.2
    simp only [hq, if_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    have := (this l hl).1 _ (List.mem_toFinset.1 hmem)
    simp [isPB] at this
  · intro c hc a ha
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hsh q).2.2.2
    simp only [hq, if_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact mentionsYB_false ((this l hl).2 a (memU ha))
  · intro v hv c hc q' t hmem
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hsh v).2.2.2
    by_cases hr : (s.ctx v).root = true
    · simp only [hr, if_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
      have := (this l hl).1 _ (List.mem_toFinset.1 hmem)
      simp [isPB] at this
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, Bool.false_eq_true, if_false, List.all_eq_true] at this
      have := this l hl _ (List.mem_toFinset.1 hmem)
      simp only [isPB, Bool.not_true, Bool.false_or] at this
      exact (isIB_iff _).1 this
  · intro v _ a ha
    have := (hsh v).2.1
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    have h1 := this a (List.mem_toFinset.1 ha)
    refine ⟨(isIB_iff a).1 h1.1, fun q' t hqt => ?_⟩
    subst hqt
    exact selfB_false h1.2
  · intro v c hc s' t hmem
    have := (hat v c hc _ hmem).1
    simp only [eqFB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro v c hc q' t hmem
    exact selfB_false (hat v c hc _ hmem).2

end SnapE

end ContextCalculus.CBAlg.CheckE

/-! ## Readouts of an accepted snapshot with equality -/

namespace ContextCalculus.CBAlg.CheckE.SnapE

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.EqPred
  ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqRust ContextCalculus.CBAlg.EqRustT ContextCalculus.CBAlg.EqProc

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol] (s : SnapE F Con Rol) (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

theorem root_min (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hrid : Function.Injective rid) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) (B : Con) :
    ∀ c ∈ s.st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B) none →
      rk (rlrT fr rid ct (some B)) (.p (.c B) none) < rk (rlrT fr rid ct (some B)) a := by
  have hsh := s.shapeE_of fr rid ct h hfr hrid (some B) hq hbot
  have hord := rlrT_ordOK (rid := rid) (ct := ct) hfr hrid (some B)
  intro c hc a ha hne
  simp only [rk]
  rcases a with ⟨s', t⟩ | ⟨q', t⟩
  · obtain ⟨hs, -, -⟩ := hsh.eqF q c hc s' t (Finset.mem_union_right _ ha)
    have hy := hsh.rootNoY c hc _ (Finset.mem_union_right _ ha)
    have hlt : trk fr none < trk fr s' := by
      rcases s' with _ | _ | j
      · exact absurd rfl hs
      · exact absurd (Or.inl rfl) hy
      · simp [trk]
    exact hord.pe true true s' t (.c B) none hlt
  · rcases t with _ | _ | j
    · cases q' with
      | c C => exact rlrT_least (fr := fr) (rid := rid) (ct := ct) B C (fun h => hne (by rw [h])) true true
      | o R => exact absurd (by simp [SelfP]) (hsh.noSelf q c hc _ _ (Finset.mem_union_right _ ha))
      | i R => exact absurd (by simp [SelfP]) (hsh.noSelf q c hc _ _ (Finset.mem_union_right _ ha))
    · exact absurd (by simp [MentionsY]) (hsh.rootNoY c hc _ (Finset.mem_union_right _ ha))
    · exact hord.pp true true (.c B) q' none (some (.f j)) (by simp [trk])

/-- The model of an accepted snapshot, with or without r-Succ closure. -/
theorem complE_of (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hirr : ∀ A, ct A A = false) (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    (hrid : Function.Injective rid) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) (B : Option Con) (hB : BMin ct B) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), ModelE I s.O ∧
      (∀ A, MA.p (.c A) none ∈ s.st.core q → I.conc A d) ∧
      ∀ B', (∀ c ∈ s.st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B') none →
          rk (rlrT fr rid ct B) (.p (.c B') none) < rk (rlrT fr rid ct B) a) →
        unitG (.p (.c B') none) ∉ s.st.S q → ¬ I.conc B' d := by
  have hf := s.facts_of fr rid ct h
  rcases hf.rsucc with hr | hno
  · exact completenessE (s.closedE_of fr rid ct h hr hfr hirr htr B hB)
      (s.shapeE_of fr rid ct h hfr hrid B hq hbot) hf.guarded hf.ineq
  · have hni : noInnB s.O = true := by
      simp only [noOfferB, Bool.and_eq_true] at hno; exact hno.1
    exact completenessE0 (s.closedE0_of fr rid ct h hfr hirr htr B hB)
      (s.shapeE_of fr rid ct h hfr hrid B hq hbot) hf.guarded hf.ineq (noInnB_sound hni)
      (s.noOutY_of hno)

/-- **No entailed subsumption is missing (with equality).** -/
theorem checkE_entails (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hirr : ∀ A, ct A A = false) (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    (hrid : Function.Injective rid) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : MA.p (.c A) none ∈ (s.ctx q).core) {B : Con} (hB : ∀ A, ct A B = false) (hE : EntailsE s.O A B) :
    PClause.bot ∈ s.st.S q ∨ unitG (.p (.c B) none) ∈ s.st.S q := by
  by_contra hno
  push Not at hno
  obtain ⟨D, I, d, hm, hcore, hread⟩ := s.complE_of fr rid ct h hfr hirr htr hrid hq hno.1 (some B)
    (fun C D hD => by cases hD; exact hB C)
  exact hread B (s.root_min fr rid ct h hfr hrid hq hno.1 B) hno.2
    (hE D I hm d (hcore A (List.mem_toFinset.2 hA)))

/-- **No unsatisfiable class is missing (with equality).** -/
theorem checkE_unsat (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hirr : ∀ A, ct A A = false) (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    (hrid : Function.Injective rid) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : MA.p (.c A) none ∈ (s.ctx q).core) (hU : UnsatE s.O A) :
    PClause.bot ∈ s.st.S q := by
  by_contra hno
  obtain ⟨D, I, d, hm, hcore, -⟩ := s.complE_of fr rid ct h hfr hirr htr hrid hq hno none bmin_none
  exact hU D I hm d (hcore A (List.mem_toFinset.2 hA))

/-- **Consistency (with equality).** -/
theorem checkE_consistent (h : s.checkE fr rid ct = true) (hfr : Function.Injective fr)
    (hirr : ∀ A, ct A A = false) (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    (hrid : Function.Injective rid) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) : ConsistentE s.O := by
  obtain ⟨D, I, d, hm, -, -⟩ := s.complE_of fr rid ct h hfr hirr htr hrid hq hbot none bmin_none
  exact ⟨D, I, hm, ⟨d⟩⟩

end ContextCalculus.CBAlg.CheckE.SnapE

/-! ## The equality-free part of an ontology with equality

For the positive half of a run whose recorded derivations use only
ontology clauses without equality: a model of the ontology with equality is
a model of its equality-free clauses, so what they entail, the whole
ontology entails. -/

namespace ContextCalculus.CBAlg.CheckE

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc

variable {F Con Rol : Type}

/-- The clauses without head equations or inequations, as plain clauses. -/
def eqFree (O : List (OClauseE F Con Rol)) : List (OClause F Con Rol) :=
  O.filterMap (fun oc => if oc.heq.isEmpty && oc.hne.isEmpty then some ⟨oc.body, oc.head⟩ else none)

theorem model_eqFree {O : List (OClauseE F Con Rol)} {D : Type} {I : Interp F Con Rol D}
    (h : ModelE I O) : Model I (eqFree O) := by
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, hsome⟩ := List.mem_filterMap.1 hoc'
  by_cases hq : (oc.heq.isEmpty && oc.hne.isEmpty) = true
  · rw [if_pos hq] at hsome
    cases hsome
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
    rcases h oc hoc d e hb with h1 | ⟨q, hq', -⟩ | ⟨q, hq', -⟩
    · exact h1
    · rw [hq.1] at hq'; simp at hq'
    · rw [hq.2] at hq'; simp at hq'
  · rw [if_neg hq] at hsome; cases hsome

theorem entailsE_of_eqFree {O : List (OClauseE F Con Rol)} {A B : Con}
    (h : Entails (eqFree O) A B) : EntailsE O A B :=
  fun D I hm d hA => h D I (model_eqFree hm) d hA

theorem unsatE_of_eqFree {O : List (OClauseE F Con Rol)} {A : Con}
    (h : Unsat (eqFree O) A) : UnsatE O A :=
  fun D I hm d => h D I (model_eqFree hm) d

theorem not_consistentE_of_eqFree {O : List (OClauseE F Con Rol)}
    (h : ¬ Consistent (eqFree O)) : ¬ ConsistentE O :=
  fun ⟨D, I, hm, hne⟩ => h ⟨D, I, hne, model_eqFree hm⟩

end ContextCalculus.CBAlg.CheckE
