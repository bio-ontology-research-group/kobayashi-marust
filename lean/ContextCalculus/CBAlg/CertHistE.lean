import ContextCalculus.CBAlg.CertCheckE
import ContextCalculus.CBAlg.CertHist

/-!
# The positive half with equality: a checked insertion history

The equality analogue of `CertHist`, for runs whose contexts hold equations
(2678).  Events are decoded into the ground clauses of `EqGlobal` (`GA`:
predicate atoms over one local term and equations; head inequations in the
negative part).  Justifications: the core, a tautology (Succ hypotheses),
Hyper with an ontology clause with equality heads (`hyperG`), Pred
(`predG`), and the equality rules of `EqPred`: Eq into a predicate atom
(`supR`), into an equation (`supP`), into an inequation (`supN`), and Factor
(`fact`).  `evOKE` recomputes the conclusion and asks the recorded clause to
weaken it, also dropping head atoms of `nothing` concepts (`weakNBE`);
`histE_valid`: every event is valid for its context's core (`ValidG`,
equality read as identity), by `EqProc.hyperG_valid`, `predG_valid`,
`supR_valid`, `supP_valid`, `supN_valid`, `fact_valid`.  Readouts
`histE_entails`, `histE_unsat`, `histE_inconsistent`.
-/

set_option linter.unusedSectionVars false

namespace ContextCalculus.CBAlg.CheckE

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.EqPred
  ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc
open ContextCalculus.CBAlg.Check (lookupD subF subF_iff)

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol]

/-- How an event's clause was obtained.  Premises are event indices. -/
inductive JustE (F Con Rol : Type) where
  | core
  | taut
  | hyper (k : ℕ) (σ : List (ℕ × NT F)) (prem : List (GA F Con Rol × ℕ))
  | pred (j : ℕ) (i : F) (prem : List (GA F Con Rol × ℕ))
  /-- Eq of `s ≈ t` (event `j₀`) into the predicate atom `q(s)` of event `j₁`. -/
  | supR (j₀ j₁ : ℕ) (s t : EqGlobal.LT F) (q : PS Con Rol)
  /-- Eq of `s ≈ t` into the equation `s ≈ u` of event `j₁`. -/
  | supP (j₀ j₁ : ℕ) (s t u : EqGlobal.LT F)
  /-- Eq of `s ≈ t` into the inequation `s ≉ u` of event `j₁`. -/
  | supN (j₀ j₁ : ℕ) (s t u : EqGlobal.LT F)
  /-- Factor of event `j` on `s ≈ t` and `s ≈ t'`. -/
  | fact (j : ℕ) (s t t' : EqGlobal.LT F)

structure EvE (F Con Rol : Type) where
  ctx : ℕ
  cl : ECl F Con Rol
  just : JustE F Con Rol

/-- Atoms of `nothing` concepts. -/
def nthAE (nth : Con → Bool) : GA F Con Rol → Bool
  | .p (.c B) _ => nth B
  | _ => false

/-- `nth` marks only concepts with an ontology clause `B(x) → ⊥`. -/
def NthOKE (O : List (OClauseE F Con Rol)) (nth : Con → Bool) : Prop :=
  ∀ B, nth B = true → ∃ oc ∈ O, oc.body = [.cx B] ∧ oc.head = [] ∧ oc.heq = [] ∧ oc.hne = []

def nthOKEB (O : List (OClauseE F Con Rol)) (nth : Con → Bool) : Bool :=
  decide (∀ B : Con, nth B = true →
    O.any (fun oc => decide (oc.body = [.cx B]) && oc.head.isEmpty && oc.heq.isEmpty &&
      oc.hne.isEmpty) = true)

theorem nthOKEB_sound {O : List (OClauseE F Con Rol)} {nth : Con → Bool}
    (h : nthOKEB O nth = true) : NthOKE O nth := by
  intro B hB
  have := (decide_eq_true_iff.1 h) B hB
  obtain ⟨oc, hoc, hb⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hb
  exact ⟨oc, hoc, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

theorem nothing_falseE {O : List (OClauseE F Con Rol)} {nth : Con → Bool} (hn : NthOKE O nth)
    {a : GA F Con Rol} (h : nthAE nth a = true) {D : Type} {I : Interp F Con Rol D}
    (hm : ModelE I O) (p d : D) : ¬ holdsG I p d a := by
  have key : ∀ B, nth B = true → ∀ y, ¬ I.conc B y := by
    intro B hB y hy
    obtain ⟨oc, hoc, hb1, hb2, hb3, hb4⟩ := hn B hB
    rcases hm oc hoc y (fun _ => y) (by rw [hb1]; simpa [holdsO] using hy) with h | h | h
    · rw [hb2] at h; simp at h
    · rw [hb3] at h; simp at h
    · rw [hb4] at h; simp at h
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · simp [nthAE] at h
  · rcases q with B | R | R
    · exact key B h _
    · simp [nthAE] at h
    · simp [nthAE] at h

/-- `c` subsumes `d` once head atoms of `nothing` concepts are dropped. -/
def weakNBE (nth : Con → Bool) (c d : GC F Con Rol) : Bool :=
  subF c.neg d.neg &&
    @decide (∀ a ∈ c.pos, a ∈ d.pos ∨ nthAE nth a = true) Finset.decidableDforallFinset

theorem valid_weakNE {O : List (OClauseE F Con Rol)} {nth : Con → Bool} (hn : NthOKE O nth)
    {K : Finset (GA F Con Rol)} {c d : GC F Con Rol} (hc : ValidG O K c)
    (h : weakNBE nth c d = true) : ValidG O K d := by
  simp only [weakNBE, Bool.and_eq_true, subF_iff] at h
  have h2 := @of_decide_eq_true (∀ a ∈ c.pos, a ∈ d.pos ∨ nthAE nth a = true)
    Finset.decidableDforallFinset h.2
  intro D I hm p x hK hb
  obtain ⟨a, ha, hat⟩ := hc D I hm p x hK (fun b hb' => hb b (h.1 hb'))
  rcases h2 a ha with h1 | h1
  · exact ⟨a, h1, hat⟩
  · exact absurd hat (nothing_falseE hn h1 hm p x)

namespace SnapE

variable (s : SnapE F Con Rol) (fr : F → ℕ) (nth : Con → Bool)

/-- The core of context `v` as a Finset (empty out of range). -/
def coreAt (v : ℕ) : Finset (GA F Con Rol) :=
  match s.ctxs[v]? with
  | some c => c.core.toFinset
  | none => ∅

def coreL (v : ℕ) : List (GA F Con Rol) :=
  match s.ctxs[v]? with
  | some c => c.core
  | none => []

theorem coreAt_eqL (v : ℕ) : s.coreAt v = (s.coreL v).toFinset := by
  unfold coreAt coreL; rcases s.ctxs[v]? with _ | c <;> rfl

/-- Interface atom other than a loop. -/
def ifB (a : GA F Con Rol) : Bool := isIB a && !selfB a

theorem ifB_sound {a : GA F Con Rol} (h : ifB a = true) : IsI a ∧ NotSelf a := by
  simp only [ifB, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨(isIB_iff a).1 h.1, fun q' t he => ?_⟩
  subst he
  exact selfB_false h.2

/-- Check event `k` against the earlier events `evs[0..k)`. -/
def evOKE (evs : Array (EvE F Con Rol)) (k : ℕ) (e : EvE F Con Rol) : Bool :=
  let c := toMC e.cl
  let clOf (j : ℕ) : GC F Con Rol := match evs[j]? with
    | some f => toMC f.cl
    | none => PClause.bot
  let premOK (j : ℕ) (v : ℕ) : Bool := j < k && match evs[j]? with
    | some f => f.ctx == v
    | none => false
  match e.just with
  | .core => e.cl.1.isEmpty && e.cl.2.any (fun a => decide (a ∈ s.coreAt e.ctx))
  | .taut => e.cl.1.any (fun a => e.cl.2.contains a)
  | .hyper ko σl pl =>
    match s.O[ko]? with
    | none => false
    | some oc =>
      let σ := lookupD NT.y σl
      let prem := fun a => clOf (lookupD 0 pl a)
      (oc.body.map (instA σ)).all (fun a => match pl.lookup a with
        | some j => premOK j e.ctx
        | none => false) &&
      weakNBE nth (hyperG fr σ oc prem) c
  | .pred j i pl =>
    decide (j < k) && match evs[j]? with
    | none => false
    | some f =>
      let prem := fun a => clOf (lookupD 0 pl a)
      (f.cl.1 ++ f.cl.2).all ifB && (s.coreL f.ctx).all ifB &&
      (f.cl.1 ++ s.coreL f.ctx).all (fun a => match pl.lookup a with
          | some j' => premOK j' e.ctx
          | none => false) &&
      weakNBE nth (predG i (toMC f.cl) (s.coreAt f.ctx) prem) c
  | .supR j₀ j₁ a b q =>
    premOK j₀ e.ctx && premOK j₁ e.ctx && decide (MA.e a b ∈ (clOf j₀).pos) &&
      weakNBE nth (EqPred.supR (clOf j₀) (clOf j₁) a b q) c
  | .supP j₀ j₁ a b u =>
    premOK j₀ e.ctx && premOK j₁ e.ctx && decide (MA.e a b ∈ (clOf j₀).pos) &&
      decide (MA.e a u ∈ (clOf j₁).pos) &&
      weakNBE nth (EqPred.supP (trk fr) (clOf j₀) (clOf j₁) a b u) c
  | .supN j₀ j₁ a b u =>
    premOK j₀ e.ctx && premOK j₁ e.ctx && decide (MA.e a b ∈ (clOf j₀).pos) &&
      weakNBE nth (EqPred.supN (trk fr) (clOf j₀) (clOf j₁) a b u) c
  | .fact j a b b' =>
    premOK j e.ctx && decide (MA.e a b' ∈ (clOf j).pos) && decide (b' ≠ b) &&
      weakNBE nth (EqPred.fact (trk fr) (clOf j) a b b') c

def histOKE (evs : Array (EvE F Con Rol)) : Bool :=
  nthOKEB s.O nth && (List.range evs.size).all (fun k => match evs[k]? with
    | some e => s.evOKE fr nth evs k e
    | none => true)

/-- One checked event is valid when its premises are. -/
theorem evOKE_valid (hnth : nthOKEB s.O nth = true) (evs : Array (EvE F Con Rol)) (k : ℕ)
    (e : EvE F Con Rol)
    (hprev : ∀ j < k, ∀ f, evs[j]? = some f → ValidG s.O (s.coreAt f.ctx) (toMC f.cl))
    (h : s.evOKE fr nth evs k e = true) : ValidG s.O (s.coreAt e.ctx) (toMC e.cl) := by
  have hn := nthOKEB_sound hnth
  unfold evOKE at h
  have hcl : ∀ j v, (j < k && match evs[j]? with
      | some f => f.ctx == v
      | none => false) = true → v = e.ctx →
      ValidG s.O (s.coreAt e.ctx) (match evs[j]? with
        | some f => toMC f.cl
        | none => PClause.bot) := by
    intro j v hpk hv
    subst hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpk
    rcases hf : evs[j]? with _ | f
    · rw [hf] at hpk; simp at hpk
    · rw [hf] at hpk
      simp only [beq_iff_eq] at hpk
      have := hprev j hpk.1 f hf
      rw [hpk.2] at this
      simpa using this
  rcases he : e.just with _ | _ | ⟨ko, σl, pl⟩ | ⟨j, i, pl⟩ | ⟨j₀, j₁, a, b, q⟩ | ⟨j₀, j₁, a, b, u⟩ |
      ⟨j₀, j₁, a, b, u⟩ | ⟨j, a, b, b'⟩ <;> rw [he] at h <;> dsimp only at h
  · -- core
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, a, ha, haK⟩ := h
    intro D I hm p x hK _
    exact ⟨a, List.mem_toFinset.2 ha, hK a haK⟩
  · -- tautology
    simp only [List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨a, ha1, ha2⟩ := h
    intro D I hm p x hK hb
    exact ⟨a, List.mem_toFinset.2 ha2, hb a (List.mem_toFinset.2 ha1)⟩
  · -- Hyper
    rcases ho : s.O[ko]? with _ | oc <;> rw [ho] at h
    · exact absurd h (by simp)
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hw⟩ := h
    refine valid_weakNE hn ?_ hw
    refine hyperG_valid fr (List.mem_of_getElem? ho) _ _ (fun a ha => ?_)
    have ha' : a ∈ oc.body.map (instA (lookupD NT.y σl)) := List.mem_toFinset.1 ha
    have h1 := hall a ha'
    rcases hl : pl.lookup a with _ | j' <;> rw [hl] at h1
    · exact absurd h1 (by simp)
    have := hcl j' e.ctx h1 rfl
    simpa [lookupD, hl] using this
  · -- Pred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hjk, h⟩ := h
    rcases hf : evs[j]? with _ | f <;> rw [hf] at h
    · exact absurd h (by simp)
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hI, hKv⟩, hall⟩, hw⟩ := h
    refine valid_weakNE hn ?_ hw
    have hd := hprev j hjk f hf
    refine predG_valid i _ hd (fun a ha => ifB_sound (hI a ?_)) (fun a ha => ifB_sound (hKv a ?_))
      (fun a ha => ?_)
    · rcases Finset.mem_union.1 ha with h1 | h1
      · exact List.mem_append_left _ (List.mem_toFinset.1 h1)
      · exact List.mem_append_right _ (List.mem_toFinset.1 h1)
    · rw [coreAt_eqL] at ha; exact List.mem_toFinset.1 ha
    · have ha' : a ∈ f.cl.1 ++ s.coreL f.ctx := by
        rw [coreAt_eqL] at ha
        rcases Finset.mem_union.1 ha with h1 | h1
        · exact List.mem_append_left _ (List.mem_toFinset.1 h1)
        · exact List.mem_append_right _ (List.mem_toFinset.1 h1)
      have h1 := hall a ha'
      rcases hl : pl.lookup a with _ | j' <;> rw [hl] at h1
      · exact absurd h1 (by simp)
      have := hcl j' e.ctx h1 rfl
      simpa [lookupD, hl] using this
  · -- Eq into a predicate atom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, hm⟩, hw⟩ := h
    exact valid_weakNE hn (supR_valid (hcl j₀ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h0) rfl) (hcl j₁ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1) rfl) hm) hw
  · -- Eq into an equation
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, hm⟩, hm'⟩, hw⟩ := h
    exact valid_weakNE hn (supP_valid (trk fr) (hcl j₀ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h0) rfl) (hcl j₁ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1) rfl) hm hm') hw
  · -- Eq into an inequation
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, hm⟩, hw⟩ := h
    exact valid_weakNE hn (supN_valid (trk fr) (hcl j₀ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h0) rfl) (hcl j₁ e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1) rfl) hm) hw
  · -- Factor
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, hm⟩, hne⟩, hw⟩ := h
    exact valid_weakNE hn (fact_valid (trk fr) (hcl j e.ctx (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h0) rfl) hm hne) hw

/-- **Every event of an accepted history is valid.** -/
theorem histE_valid (evs : Array (EvE F Con Rol)) (h : s.histOKE fr nth evs = true) :
    ∀ k : ℕ, ∀ e : EvE F Con Rol, evs[k]? = some e → ValidG s.O (s.coreAt e.ctx) (toMC e.cl) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e he
    have hk : k < evs.size := by
      rcases Nat.lt_or_ge k evs.size with hk | hk
      · exact hk
      · rw [Array.getElem?_eq_none hk] at he; exact absurd he (by simp)
    simp only [histOKE, Bool.and_eq_true] at h
    have := (List.all_eq_true.1 h.2) k (List.mem_range.2 hk)
    rw [he] at this
    exact s.evOKE_valid fr nth h.1 evs k e (fun j hj f hf => ih j hj f hf) this

/-- Final clauses that carry an event. -/
def finalOKE (evs : Array (EvE F Con Rol)) (wit : List (List ℕ)) : Bool :=
  (List.finRange s.ctxs.size).all (fun u =>
    ((s.ctx u).S.zip (wit.getD u.val [])).length == (s.ctx u).S.length &&
    ((s.ctx u).S.zip (wit.getD u.val [])).all (fun p => match evs[p.2]? with
      | some f => f.ctx == u.val && decide (toMC f.cl = toMC p.1)
      | none => false))

theorem coreAt_eq (u : s.Ctx) : s.coreAt u.val = s.st.core u := by
  simp [coreAt, st, ctx]

/-- **Soundness of the final state (with equality).** -/
theorem stateE_valid (evs : Array (EvE F Con Rol)) (wit : List (List ℕ))
    (h : s.histOKE fr nth evs = true) (hf : s.finalOKE evs wit = true) :
    ∀ u, ∀ c ∈ s.st.S u, ValidG s.O (s.st.core u) c := by
  intro u c hc
  obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
  have h1 := (List.all_eq_true.1 hf) u (List.mem_finRange u)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
  obtain ⟨hlen, hall⟩ := h1
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hl
  have hn2 : n < ((s.ctx u).S.zip (wit.getD u.val [])).length := by rw [hlen]; exact hn
  have hmem := List.getElem_mem hn2
  have h2 := hall _ hmem
  rcases he : evs[(((s.ctx u).S.zip (wit.getD u.val []))[n]).2]? with _ | f <;> rw [he] at h2
  · exact absurd h2 (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  have hv := s.histE_valid fr nth evs h _ f he
  rw [h2.1, h2.2, coreAt_eq] at hv
  simpa [List.getElem_zip] using hv

/-- **Published units are entailed (with equality).** -/
theorem histE_entails (evs : Array (EvE F Con Rol)) (wit : List (List ℕ))
    (h : s.histOKE fr nth evs = true) (hf : s.finalOKE evs wit = true) {q : s.Ctx} {A B : Con}
    (hA : ∀ a ∈ s.st.core q, a = .p (.c A) none) (hu : unitG (.p (.c B) none) ∈ s.st.S q) :
    EntailsE s.O A B := by
  intro D I hm d hAd
  obtain ⟨x, hx, hxt⟩ := s.stateE_valid fr nth evs wit h hf q _ hu D I hm d d
    (fun a ha => by rw [hA a ha]; exact hAd) (fun b hb => by simp [unitG] at hb)
  simp only [unitG, Finset.mem_singleton] at hx
  subst hx; exact hxt

/-- **A published empty clause is an unsatisfiable class (with equality).** -/
theorem histE_unsat (evs : Array (EvE F Con Rol)) (wit : List (List ℕ))
    (h : s.histOKE fr nth evs = true) (hf : s.finalOKE evs wit = true) {q : s.Ctx} {A : Con}
    (hA : ∀ a ∈ s.st.core q, a = .p (.c A) none) (hb : PClause.bot ∈ s.st.S q) : UnsatE s.O A := by
  intro D I hm d hAd
  obtain ⟨x, hx, -⟩ := s.stateE_valid fr nth evs wit h hf q _ hb D I hm d d
    (fun a ha => by rw [hA a ha]; exact hAd) (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

/-- **A published inconsistency is real (with equality).** -/
theorem histE_inconsistent (evs : Array (EvE F Con Rol)) (wit : List (List ℕ))
    (h : s.histOKE fr nth evs = true) (hf : s.finalOKE evs wit = true) {q : s.Ctx}
    (hK : s.st.core q = ∅) (hb : PClause.bot ∈ s.st.S q) : ¬ ConsistentE s.O := by
  rintro ⟨D, I, hm, ⟨d⟩⟩
  obtain ⟨x, hx, -⟩ := s.stateE_valid fr nth evs wit h hf q _ hb D I hm d d
    (by rw [hK]; simp) (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

end SnapE

end ContextCalculus.CBAlg.CheckE
