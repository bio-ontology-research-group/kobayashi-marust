import ContextCalculus.CBAlg.CertCheck
import ContextCalculus.CBAlg.Procedure

/-!
# The positive half of a per-run certificate: a checked insertion history

KM records, with `KM_CB_HISTORY` (or `KM_CB_LEAN_REQUIRED`), every clause it
inserts into a context, with the rule and premises (`CbLiveInsertionEvent`).
Decoded, an event is a context, a clause and a justification whose premises
are earlier events.  `histOK` checks every justification by recomputing the
resolvent of `CBAlg/Basic.lean` (`hyperRes`, `predRes`) and asking that the
recorded clause be a weakening of it; `hist_valid` shows that then every
event's clause is valid for its context's core (`Valid`, through
`hyper_valid` and `pred_valid` of `CBAlg/Procedure.lean`), and
`state_valid` that every clause of the final state is, when each has an
event.  With the completeness half (`CertCheck.check_entails`) this gives
both directions of the readout for one run.
-/

set_option linter.unusedSectionVars false

namespace ContextCalculus.CBAlg.Check

open ContextCalculus.PropRes ContextCalculus.CBAlg

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol]

/-- How an event's clause was obtained.  Premises are event indices. -/
inductive Just (F Con Rol : Type) where
  /-- `→ a` for an atom `a` of the context's core. -/
  | core
  /-- a clause with an atom in both body and head (Succ / r-Succ hypotheses). -/
  | taut
  /-- Hyper with ontology clause `k`, substitution `σ`, premise per body atom. -/
  | hyper (k : ℕ) (σ : List (ℕ × NT F)) (prem : List (LA F Con Rol × ℕ))
  /-- Pred from event `j` (in the successor) over the edge `f_i`, premise per
  atom of its body and of the successor's core. -/
  | pred (j : ℕ) (i : F) (prem : List (LA F Con Rol × ℕ))

structure Ev (F Con Rol : Type) where
  ctx : ℕ
  cl : LCl F Con Rol
  just : Just F Con Rol

def lookupD {α β : Type} [BEq α] (d : β) (l : List (α × β)) (a : α) : β := (l.lookup a).getD d

/-- Finset inclusion, decided by running through the first set. -/
def subF {α : Type} [DecidableEq α] (s t : Finset α) : Bool :=
  @decide (∀ a ∈ s, a ∈ t) Finset.decidableDforallFinset

theorem subF_iff {α : Type} [DecidableEq α] {s t : Finset α} : subF s t = true ↔ s ⊆ t := by
  unfold subF; rw [decide_eq_true_iff]; exact Iff.rfl

/-- A weakening: `c` subsumes `d`. -/
def weakB (c d : PClause (LA F Con Rol)) : Bool := subF c.neg d.neg && subF c.pos d.pos

/-- Atoms of the concepts that `nth` marks as having an ontology clause
`B(x) → ⊥` (KM's `nothing` concepts, whose head atoms `filter_head` drops). -/
def nthA (nth : Con → Bool) : LA F Con Rol → Bool
  | .cx B => nth B
  | .cn B _ => nth B
  | _ => false

/-- `nth` marks only concepts with an ontology clause `B(x) → ⊥`. -/
def NthOK (O : List (OClause F Con Rol)) (nth : Con → Bool) : Prop :=
  ∀ B, nth B = true → ∃ oc ∈ O, oc.body = [.cx B] ∧ oc.head = []

def nthOKB (O : List (OClause F Con Rol)) (nth : Con → Bool) : Bool :=
  decide (∀ B : Con, nth B = true →
    O.any (fun oc => decide (oc.body = [.cx B]) && oc.head.isEmpty) = true)

theorem nthOKB_sound {O : List (OClause F Con Rol)} {nth : Con → Bool} (h : nthOKB O nth = true) :
    NthOK O nth := by
  intro B hB
  have := (decide_eq_true_iff.1 h) B hB
  obtain ⟨oc, hoc, hb⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hb
  exact ⟨oc, hoc, hb.1, hb.2⟩

/-- `c` subsumes `d` once head atoms of `nothing` concepts are dropped. -/
def weakNB (nth : Con → Bool) (c d : PClause (LA F Con Rol)) : Bool :=
  subF c.neg d.neg &&
    @decide (∀ a ∈ c.pos, a ∈ d.pos ∨ nthA nth a = true) Finset.decidableDforallFinset

theorem nothing_false {O : List (OClause F Con Rol)} {nth : Con → Bool} (hn : NthOK O nth)
    {a : LA F Con Rol} (h : nthA nth a = true)
    {D : Type} {I : Interp F Con Rol D} (hm : Model I O) (p x : D) : ¬ holdsL I p x a := by
  have key : ∀ B, nth B = true → ∀ y, ¬ I.conc B y := by
    intro B hB y hy
    obtain ⟨oc, hoc, hb1, hb2⟩ := hn B hB
    obtain ⟨z, hz, -⟩ := hm oc hoc y (fun _ => y) (by rw [hb1]; simpa [holdsO] using hy)
    rw [hb2] at hz; simp at hz
  cases a with
  | cx B => exact key B h x
  | cn B n => exact key B h _
  | out _ _ => simp [nthA] at h
  | inn _ _ => simp [nthA] at h

theorem valid_weakN {O : List (OClause F Con Rol)} {nth : Con → Bool} (hn : NthOK O nth)
    {K : Finset (LA F Con Rol)}
    {c d : PClause (LA F Con Rol)} (hc : Valid O K c) (h : weakNB nth c d = true) :
    Valid O K d := by
  simp only [weakNB, Bool.and_eq_true, subF_iff] at h
  have h2 := @of_decide_eq_true (∀ a ∈ c.pos, a ∈ d.pos ∨ nthA nth a = true)
    Finset.decidableDforallFinset h.2
  intro D I hm p x hK hb
  obtain ⟨a, ha, hat⟩ := hc D I hm p x hK (fun b hb' => hb b (h.1 hb'))
  rcases h2 a ha with h1 | h1
  · exact ⟨a, h1, hat⟩
  · exact absurd hat (nothing_false hn h1 hm p x)

namespace Snap

variable (s : Snap F Con Rol)

/-- The core of context `v` as a Finset (empty out of range). -/
def coreAt (v : ℕ) : Finset (LA F Con Rol) :=
  match s.ctxs[v]? with
  | some c => c.core.toFinset
  | none => ∅

/-- Check event `k` against the earlier events `evs[0..k)`. -/
def evOK (evs : Array (Ev F Con Rol)) (k : ℕ) (e : Ev F Con Rol) : Bool :=
  let c := toPC e.cl
  let clOf (j : ℕ) : PClause (LA F Con Rol) := match evs[j]? with
    | some f => toPC f.cl
    | none => PClause.bot
  let premOK (j : ℕ) (v : ℕ) : Bool := j < k && match evs[j]? with
    | some f => f.ctx == v
    | none => false
  match e.just with
  | .core => e.cl.1.isEmpty && e.cl.2.any (fun a => decide (a ∈ s.coreAt e.ctx))
  | .taut => e.cl.1.any (fun a => e.cl.2.contains a)
  | .hyper ko σl pl =>
    match s.Oa[ko]? with
    | none => false
    | some oc =>
      let σ := lookupD NT.y σl
      let prem := fun a => clOf (lookupD 0 pl a)
      (oc.body.map (inst σ)).all (fun a => match pl.lookup a with
        | some j => premOK j e.ctx
        | none => false) &&
      weakNB s.nth (hyperRes σ oc prem) c
  | .pred j i pl =>
    decide (j < k) && match evs[j]? with
    | none => false
    | some f =>
      let d := toPC f.cl
      let K := s.coreAt f.ctx
      let prem := fun a => clOf (lookupD 0 pl a)
      f.cl.1.all LA.isV && f.cl.2.all LA.isV &&
      (match s.ctxs[f.ctx]? with
        | some cf => cf.core.all LA.isV
        | none => true) &&
      (f.cl.1 ++ (match s.ctxs[f.ctx]? with | some cf => cf.core | none => [])).all
        (fun a => match pl.lookup a with
          | some j' => premOK j' e.ctx
          | none => false) &&
      weakNB s.nth (predRes i d K prem) c

def histOK (evs : Array (Ev F Con Rol)) : Bool :=
  nthOKB s.O s.nth && (List.range evs.size).all (fun k => match evs[k]? with
    | some e => s.evOK evs k e
    | none => true)

theorem valid_weak {O : List (OClause F Con Rol)} {K : Finset (LA F Con Rol)}
    {c d : PClause (LA F Con Rol)} (hc : Valid O K c) (h : weakB c d = true) : Valid O K d := by
  simp only [weakB, Bool.and_eq_true, subF_iff] at h
  intro D I hm p x hK hb
  obtain ⟨a, ha, hat⟩ := hc D I hm p x hK (fun b hb' => hb b (h.1 hb'))
  exact ⟨a, h.2 ha, hat⟩

/-- One checked event is valid when its premises are. -/
theorem evOK_valid (hnth : nthOKB s.O s.nth = true) (evs : Array (Ev F Con Rol)) (k : ℕ)
    (e : Ev F Con Rol) (hprev : ∀ j < k, ∀ f, evs[j]? = some f → Valid s.O (s.coreAt f.ctx) (toPC f.cl))
    (h : s.evOK evs k e = true) : Valid s.O (s.coreAt e.ctx) (toPC e.cl) := by
  unfold evOK at h
  have hcl : ∀ j, j < k → ∀ v, (j < k && match evs[j]? with
      | some f => f.ctx == v
      | none => false) = true → v = e.ctx →
      Valid s.O (s.coreAt e.ctx) (match evs[j]? with
        | some f => toPC f.cl
        | none => PClause.bot) := by
    intro j hj v hpk hv
    subst hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpk
    rcases hf : evs[j]? with _ | f
    · rw [hf] at hpk; simp at hpk
    · rw [hf] at hpk
      simp only [beq_iff_eq] at hpk
      have := hprev j hj f hf
      rw [hpk.2] at this
      simpa using this
  rcases he : e.just with _ | _ | ⟨ko, σl, pl⟩ | ⟨j, i, pl⟩ <;> rw [he] at h <;> dsimp only at h
  · -- core
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, a, ha, haK⟩ := h
    intro D I hm p x hK _
    exact ⟨a, List.mem_toFinset.2 ha, hK a haK⟩
  · -- tautology
    simp only [List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨a, ha1, ha2⟩ := h
    intro D I hm p x hK hb
    exact ⟨a, List.mem_toFinset.2 ha2, hb a (List.mem_toFinset.2 ha1)⟩
  · -- Hyper
    rcases ho : s.Oa[ko]? with _ | oc <;> rw [ho] at h
    · exact absurd h (by simp)
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hw⟩ := h
    refine valid_weakN (nthOKB_sound hnth) ?_ hw
    refine hyper_valid (Array.mem_toList_iff.2 (Array.mem_of_getElem? ho)) _ _ (fun a ha => ?_)
    have ha' : a ∈ oc.body.map (inst (lookupD NT.y σl)) := List.mem_toFinset.1 ha
    have h1 := hall a ha'
    rcases hl : pl.lookup a with _ | j' <;> rw [hl] at h1
    · exact absurd h1 (by simp)
    have hj' : j' < k := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
    have := hcl j' hj' e.ctx h1 rfl
    simpa [lookupD, hl] using this
  · -- Pred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hjk, h⟩ := h
    rcases hf : evs[j]? with _ | f <;> rw [hf] at h
    · exact absurd h (by simp)
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hp⟩, hKv⟩, hall⟩, hw⟩ := h
    refine valid_weakN (nthOKB_sound hnth) ?_ hw
    have hd := hprev j hjk f hf
    have hcoreL : s.coreAt f.ctx = (match s.ctxs[f.ctx]? with
        | some cf => cf.core
        | none => []).toFinset := by
      unfold coreAt; rcases s.ctxs[f.ctx]? with _ | cf <;> rfl
    refine pred_valid i hd (fun a ha => hn a (List.mem_toFinset.1 ha))
      (fun a ha => hp a (List.mem_toFinset.1 ha)) ?_ _ (fun a ha => ?_)
    · intro a ha
      rw [hcoreL] at ha
      have ha' := List.mem_toFinset.1 ha
      rcases hc : s.ctxs[f.ctx]? with _ | cf
      · rw [hc] at ha'; simp at ha'
      · rw [hc] at ha' hKv
        simp only [List.all_eq_true] at hKv
        exact hKv a ha'
    · have ha' : a ∈ f.cl.1 ++ (match s.ctxs[f.ctx]? with
          | some cf => cf.core
          | none => []) := by
        rw [hcoreL] at ha
        rcases Finset.mem_union.1 ha with h1 | h1
        · exact List.mem_append_left _ (List.mem_toFinset.1 h1)
        · exact List.mem_append_right _ (List.mem_toFinset.1 h1)
      have h1 := hall a ha'
      rcases hl : pl.lookup a with _ | j' <;> rw [hl] at h1
      · exact absurd h1 (by simp)
      have hj' : j' < k := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
      have := hcl j' hj' e.ctx h1 rfl
      simpa [lookupD, hl] using this

/-- **Every event of an accepted history is valid.** -/
theorem hist_valid (evs : Array (Ev F Con Rol)) (h : s.histOK evs = true) :
    ∀ k : ℕ, ∀ e : Ev F Con Rol, evs[k]? = some e → Valid s.O (s.coreAt e.ctx) (toPC e.cl) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e he
    have hk : k < evs.size := by
      rcases Nat.lt_or_ge k evs.size with hk | hk
      · exact hk
      · rw [Array.getElem?_eq_none hk] at he; exact absurd he (by simp)
    simp only [histOK, Bool.and_eq_true] at h
    have := (List.all_eq_true.1 h.2) k (List.mem_range.2 hk)
    rw [he] at this
    exact s.evOK_valid h.1 evs k e (fun j hj f hf => ih j hj f hf) this

/-- Final clauses that carry an event. -/
def finalOK (evs : Array (Ev F Con Rol)) (wit : List (List ℕ)) : Bool :=
  (List.finRange s.ctxs.size).all (fun u =>
    ((s.ctx u).S.zip (wit.getD u.val [])).length == (s.ctx u).S.length &&
    ((s.ctx u).S.zip (wit.getD u.val [])).all (fun p => match evs[p.2]? with
      | some f => f.ctx == u.val && decide (toPC f.cl = toPC p.1)
      | none => false))

theorem coreAt_eq (u : s.Ctx) : s.coreAt u.val = s.st.core u := by
  simp [coreAt, st, ctx]

/-- **Soundness of the final state.** -/
theorem state_valid (evs : Array (Ev F Con Rol)) (wit : List (List ℕ))
    (h : s.histOK evs = true) (hf : s.finalOK evs wit = true) :
    ∀ u, ∀ c ∈ s.st.S u, Valid s.O (s.st.core u) c := by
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
  have hv := s.hist_valid evs h _ f he
  rw [h2.1, h2.2, coreAt_eq] at hv
  simpa [List.getElem_zip] using hv

/-- **Published units are entailed.** -/
theorem hist_entails (evs : Array (Ev F Con Rol)) (wit : List (List ℕ))
    (h : s.histOK evs = true) (hf : s.finalOK evs wit = true) {q : s.Ctx} {A B : Con}
    (hA : ∀ a ∈ s.st.core q, a = .cx A) (hu : unitC (.cx B) ∈ s.st.S q) : Entails s.O A B := by
  intro D I hm d hAd
  obtain ⟨x, hx, hxt⟩ := s.state_valid evs wit h hf q _ hu D I hm d d
    (fun a ha => by rw [hA a ha]; exact hAd) (fun b hb => by simp [unitC] at hb)
  simp only [unitC, Finset.mem_singleton] at hx
  subst hx; exact hxt

/-- **A published empty clause is an unsatisfiable class.** -/
theorem hist_unsat (evs : Array (Ev F Con Rol)) (wit : List (List ℕ))
    (h : s.histOK evs = true) (hf : s.finalOK evs wit = true) {q : s.Ctx} {A : Con}
    (hA : ∀ a ∈ s.st.core q, a = .cx A) (hb : PClause.bot ∈ s.st.S q) : Unsat s.O A := by
  intro D I hm d hAd
  obtain ⟨x, hx, -⟩ := s.state_valid evs wit h hf q _ hb D I hm d d
    (fun a ha => by rw [hA a ha]; exact hAd) (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

/-- **A published inconsistency is real**: an empty clause in a context with
empty core. -/
theorem hist_inconsistent (evs : Array (Ev F Con Rol)) (wit : List (List ℕ))
    (h : s.histOK evs = true) (hf : s.finalOK evs wit = true) {q : s.Ctx}
    (hK : s.st.core q = ∅) (hb : PClause.bot ∈ s.st.S q) : ¬ Consistent s.O := by
  rintro ⟨D, I, ⟨d⟩, hm⟩
  obtain ⟨x, hx, -⟩ := s.state_valid evs wit h hf q _ hb D I hm d d
    (by rw [hK]; simp) (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

end Snap

end ContextCalculus.CBAlg.Check
