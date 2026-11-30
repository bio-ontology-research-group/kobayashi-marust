import ContextCalculus.CBAlg.FrontSelfN
import ContextCalculus.CBAlg.FrontSelfQ
import ContextCalculus.CBAlg.FrontCheckT

/-!
# Loops with equality in a certified run: the merge role as a role of the run

The equality counterpart of `FrontSelfN`.  With head equations (functional
roles, `≤ n`) KM's pass `selfq` builds `FrontSelfQ.elimQ O`: loops become the
loop concepts `.inr R`, an equation with one side sent to `x` becomes the
merge role `none`, plus its congruence clauses.  In the run, `.inr R` is the
concept `σ R` and `none` is the role `ε` (`__merge__`): `elimNQ σ ε O`.

* **`elimNQ_entailsE_iff`** (`unsat`, `consistent`): the answers of `O` and
  `elimNQ σ ε O` coincide, for guarded `O` with inequations between Skolem
  terms (the hypotheses of `FrontSelfQ.elimQ_entailsE_iff`), `σ` injective on
  the roles `Rs` of `O`, every symbol of `elimQ O` read back correctly
  (`goodQ`: decided on the computed `elimQ O`).
* **`coverE_model`**: the run's clause set covers `elimNQ σ ε O` up to
  variable names, equations in either orientation.
* **`front_entailsTS`** (`unsat`, `consistent`): the frontend check with
  equality (`FrontCheck.frontOKT`, no transitive or closed role, no pruned
  bridge) on `O` with loops written as loop concepts gives the source answers
  with the loop semantics (`FrontSelfN.selfDI`) and functional roles.
* **`selfQ_entails`** (`unsat`, `consistent`): end to end.
-/

namespace ContextCalculus.CBAlg.FrontSelfNQ

open ContextCalculus.CBAlg EqGlobal EqProc FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-! ## Renaming the loop concepts and the merge role -/

def rC (σ : Rol → Con) : Con ⊕ Rol → Con := Sum.elim id σ

def rR (ε : Rol) : Option Rol → Rol
  | some R => R
  | none => ε

def mapQA (σ : Rol → Con) (ε : Rol) : OA F (Con ⊕ Rol) (Option Rol) → OA F Con Rol
  | .cx c => .cx (rC σ c)
  | .cn c t => .cn (rC σ c) t
  | .out r t => .out (rR ε r) t
  | .inn r t => .inn (rR ε r) t

def mapQC (σ : Rol → Con) (ε : Rol) (oc : OClauseE F (Con ⊕ Rol) (Option Rol)) : OClauseE F Con Rol :=
  ⟨oc.body.map (mapQA σ ε), oc.head.map (mapQA σ ε), oc.heq, oc.hne⟩

/-- **The run's clause set with loops and equality**: `elimQ` renamed. -/
def elimNQ (σ : Rol → Con) (ε : Rol) (O : List (SClauseE F Con Rol)) : List (OClauseE F Con Rol) :=
  (elimQ O).map (mapQC σ ε)

/-- KM's clauses with loops written as loop concepts. -/
def deloopE (σ : Rol → Con) (oc : SClauseE F Con Rol) : OClauseE F Con Rol :=
  ⟨oc.body.map (deA σ), oc.head.map (deA σ), oc.heq, oc.hne⟩

variable [DecidableEq Con] [DecidableEq Rol]

/-- An atom of `elimQ O` whose symbols read back: a source concept that is
no loop concept, the loop concept of a role of `Rs`, a source role other
than `ε`, or the merge role. -/
def goodQ (σ : Rol → Con) (Rs : List Rol) (ε : Rol) : OA F (Con ⊕ Rol) (Option Rol) → Bool
  | .cx c => goodC σ Rs c
  | .cn c _ => goodC σ Rs c
  | .out r _ => goodR ε r
  | .inn r _ => goodR ε r
where
  goodC (σ : Rol → Con) (Rs : List Rol) : Con ⊕ Rol → Bool
    | .inl B => Rs.all (fun R => σ R != B)
    | .inr R => Rs.contains R
  goodR (ε : Rol) : Option Rol → Bool
    | some R => R != ε
    | none => true

def goodAll (σ : Rol → Con) (Rs : List Rol) (ε : Rol) (L : List (OClauseE F (Con ⊕ Rol) (Option Rol))) : Bool :=
  L.all (fun oc => (oc.body ++ oc.head).all (goodQ σ Rs ε))

/-! ## Deciding the shape hypotheses of `FrontSelfQ` -/

def guardsB (j : ℕ) : SAt F Con Rol → Bool
  | .o (.out _ (.z k)) => k == j
  | .o (.inn _ (.z k)) => k == j
  | _ => false

def tz : OT F → Option ℕ
  | .z j => some j
  | .f _ => none

def isFB : OT F → Bool
  | .f _ => true
  | .z _ => false

def guardedSEB (oc : SClauseE F Con Rol) : Bool :=
  oc.body.all (fun a => !a.hasF) &&
    (oc.body ++ oc.head).all (fun a => match a.var? with
      | some j => oc.body.any (guardsB j)
      | none => true) &&
    (oc.heq ++ oc.hne).all (fun q =>
      (match tz q.1 with | some j => oc.body.any (guardsB j) | none => true) &&
      (match tz q.2 with | some j => oc.body.any (guardsB j) | none => true))

def hneFB (oc : SClauseE F Con Rol) : Bool := oc.hne.all (fun q => isFB q.1 && isFB q.2)

theorem guards_of_B {j : ℕ} {a : SAt F Con Rol} (h : guardsB j a = true) : a.guards j := by
  rcases a with (B | ⟨B, t⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
    simp_all [guardsB, SAt.guards, OA.guards]

theorem guarded_of_B {oc : SClauseE F Con Rol} (h : guardedSEB oc = true) : oc.Guarded := by
  simp only [guardedSEB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun a ha j hj => ?_, fun q hq j hj => ?_⟩
  · have := h2 a ha
    rw [hj] at this
    obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 this
    exact ⟨g, hg, guards_of_B hgj⟩
  · obtain ⟨hq1, hq2⟩ := h3 q hq
    rcases hj with hj | hj
    · rw [hj] at hq1
      obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 hq1
      exact ⟨g, hg, guards_of_B hgj⟩
    · rw [hj] at hq2
      obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 hq2
      exact ⟨g, hg, guards_of_B hgj⟩

theorem hneF_of_B {oc : SClauseE F Con Rol} (h : hneFB oc = true) : HneF oc := by
  intro q hq
  simp only [hneFB, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h q hq
  constructor
  · cases hq1 : q.1 <;> simp_all [isFB, OT.IsF]
  · cases hq2 : q.2 <;> simp_all [isFB, OT.IsF]

section Interp

variable {D : Type}

/-- The loop concepts denote the loops, `ε` denotes identity. -/
def setLQ (σ : Rol → Con) (Rs : List Rol) (ε : Rol) (I : Interp F Con Rol D) : Interp F Con Rol D :=
  ⟨(setL σ Rs I).conc, fun r d w => if r = ε then d = w else I.role r d w, I.fn⟩

/-- Read the run's symbols as `elimQ`'s symbols. -/
def pushQ (σ : Rol → Con) (ε : Rol) (J : Interp F Con Rol D) : Interp F (Con ⊕ Rol) (Option Rol) D :=
  ⟨fun c => J.conc (rC σ c), fun r => J.role (rR ε r), J.fn⟩

theorem holds_pushQ (σ : Rol → Con) (ε : Rol) (J : Interp F Con Rol D) (d : D) (e : ℕ → D)
    (a : OA F (Con ⊕ Rol) (Option Rol)) :
    holdsO (pushQ σ ε J) d e a ↔ holdsO J d e (mapQA σ ε a) := by
  rcases a with c | ⟨c, (j | i)⟩ | ⟨r, (j | i)⟩ | ⟨r, (j | i)⟩ <;> exact Iff.rfl

theorem evalO_pushQ (σ : Rol → Con) (ε : Rol) (J : Interp F Con Rol D) (d : D) (e : ℕ → D)
    (t : OT F) : evalO (pushQ σ ε J) d e t = evalO J d e t := by
  cases t <;> rfl

theorem pushQ_model {σ : Rol → Con} {ε : Rol} {O : List (SClauseE F Con Rol)} {J : Interp F Con Rol D}
    (hJ : ModelE J (elimNQ σ ε O)) : ModelE (pushQ σ ε J) (elimQ O) := by
  intro oc hoc d e hb
  rcases hJ _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a ha => by
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact (holds_pushQ σ ε J d e a0).1 (hb a0 ha0)) with
    ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact Or.inl ⟨a0, ha0, (holds_pushQ σ ε J d e a0).2 hh⟩
  · exact Or.inr (Or.inl ⟨q, hq, by rw [evalO_pushQ, evalO_pushQ]; exact hh⟩)
  · exact Or.inr (Or.inr ⟨q, hq, by rw [evalO_pushQ, evalO_pushQ]; exact hh⟩)

theorem holds_setLQ {σ : Rol → Con} {Rs : List Rol} {ε : Rol} (I : Interp F Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (d : D) (e : ℕ → D)
    {a : OA F (Con ⊕ Rol) (Option Rol)} (hg : goodQ σ Rs ε a = true) :
    holdsO (setLQ σ Rs ε I) d e (mapQA σ ε a) ↔ holdsO (selfQ I) d e a := by
  have hC : ∀ (c : Con ⊕ Rol) (w : D), goodQ.goodC σ Rs c = true →
      ((setLQ σ Rs ε I).conc (rC σ c) w ↔ (selfQ I).conc c w) := by
    intro c w hc
    rcases c with B | R
    · simp only [goodQ.goodC, List.all_eq_true, bne_iff_ne, ne_eq] at hc
      exact setL_conc_none I (fun R hR => hc R hR) w
    · simp only [goodQ.goodC, List.contains_iff_mem] at hc
      exact setL_conc_self I hi hc w
  have hR : ∀ (r : Option Rol) (w v : D), goodQ.goodR ε r = true →
      ((setLQ σ Rs ε I).role (rR ε r) w v ↔ (selfQ I).role r w v) := by
    intro r w v hr
    rcases r with _ | R
    · simp [setLQ, rR, selfQ]
    · simp only [goodQ.goodR, bne_iff_ne, ne_eq] at hr
      simp [setLQ, rR, selfQ, hr]
  have hev : ∀ t : OT F, evalO (setLQ σ Rs ε I) d e t = evalO (selfQ I) d e t := by
    intro t; cases t <;> rfl
  rcases a with c | ⟨c, t⟩ | ⟨r, t⟩ | ⟨r, t⟩
  · exact hC c d hg
  · show (setLQ σ Rs ε I).conc (rC σ c) (evalO (setLQ σ Rs ε I) d e t) ↔
      (selfQ I).conc c (evalO (selfQ I) d e t)
    rw [hev]; exact hC c _ hg
  · show (setLQ σ Rs ε I).role (rR ε r) d (evalO (setLQ σ Rs ε I) d e t) ↔
      (selfQ I).role r d (evalO (selfQ I) d e t)
    rw [hev]; exact hR r _ _ hg
  · show (setLQ σ Rs ε I).role (rR ε r) (evalO (setLQ σ Rs ε I) d e t) d ↔
      (selfQ I).role r (evalO (selfQ I) d e t) d
    rw [hev]; exact hR r _ _ hg

theorem setLQ_model {σ : Rol → Con} {Rs : List Rol} {ε : Rol} {O : List (SClauseE F Con Rol)}
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (hF : ∀ oc ∈ O, HneF oc)
    (hgood : goodAll σ Rs ε (elimQ O) = true) {I : Interp F Con Rol D} (hI : SModelE I O) :
    ModelE (setLQ σ Rs ε I) (elimNQ σ ε O) := by
  have hm := selfQ_modelE hI hF
  simp only [goodAll, List.all_eq_true] at hgood
  intro oc' hoc' d e hb
  have hev : ∀ t : OT F, evalO (setLQ σ Rs ε I) d e t = evalO (selfQ I) d e t := by
    intro t; cases t <;> rfl
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  have hat : ∀ a ∈ oc.body ++ oc.head,
      holdsO (setLQ σ Rs ε I) d e (mapQA σ ε a) ↔ holdsO (selfQ I) d e a :=
    fun a ha => holds_setLQ I hi d e (hgood oc hoc a ha)
  rcases hm oc hoc d e (fun a ha => (hat a (List.mem_append_left _ ha)).1
      (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · exact Or.inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (hat a (List.mem_append_right _ ha)).2 hh⟩
  · refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
    rw [hev, hev]; exact hh
  · refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
    rw [hev, hev]; exact hh

end Interp

/-! ## The answers of `O` and `elimNQ σ ε O` -/

section Answers

variable {σ : Rol → Con} {Rs : List Rol} {ε : Rol} {O : List (SClauseE F Con Rol)}
  (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (hgood : goodAll σ Rs ε (elimQ O) = true)
include hg hF hi hgood

theorem elimNQ_entailsE_iff {A B : Con} (hA : ∀ R ∈ Rs, σ R ≠ A) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE (elimNQ σ ε O) A B ↔ SEntailsE O A B := by
  constructor
  · intro h D I hI d hAd
    have := h D (setLQ σ Rs ε I) (setLQ_model hi hF hgood hI) d ((setL_conc_none I hA d).2 hAd)
    exact (setL_conc_none I hB d).1 this
  · intro h D J hJ d hAd
    exact h (D × Bool) _ (red_twoC_modelE hg hF (pushQ_model hJ)) (d, false) hAd

theorem elimNQ_unsatE_iff {A : Con} (hA : ∀ R ∈ Rs, σ R ≠ A) :
    UnsatE (elimNQ σ ε O) A ↔ SUnsatE O A := by
  constructor
  · intro h D I hI d hAd
    exact h D (setLQ σ Rs ε I) (setLQ_model hi hF hgood hI) d ((setL_conc_none I hA d).2 hAd)
  · intro h D J hJ d hAd
    exact h (D × Bool) _ (red_twoC_modelE hg hF (pushQ_model hJ)) (d, false) hAd

theorem elimNQ_consistentE_iff : ConsistentE (elimNQ σ ε O) ↔ SConsistentE O := by
  constructor
  · rintro ⟨D, J, hJ, ⟨d⟩⟩
    exact ⟨D × Bool, _, red_twoC_modelE hg hF (pushQ_model hJ), ⟨(d, false)⟩⟩
  · rintro ⟨D, I, hI, hne⟩
    exact ⟨D, setLQ σ Rs ε I, setLQ_model hi hF hgood hI, hne⟩

end Answers

/-! ## Covering with equality -/

section Cover

variable [DecidableEq F]

def renOC (π : ℕ → ℕ) (q : OT F × OT F) : OT F × OT F := (renOT π q.1, renOT π q.2)

theorem evalO_ren {D : Type} (I : Interp F Con Rol D) (π : ℕ → ℕ) (d : D) (e : ℕ → D) (t : OT F) :
    evalO I d e (renOT π t) = evalO I d (e ∘ π) t := by
  cases t <;> rfl

/-- An equation, in either orientation, among `L`. -/
def eqIn (q : OT F × OT F) (L : List (OT F × OT F)) : Bool := L.contains q || L.contains (q.2, q.1)

def subsE (π : ℕ → ℕ) (c c' : OClauseE F Con Rol) : Bool :=
  c.body.all (fun a => c'.body.contains (renOA π a)) &&
    c.head.all (fun a => c'.head.contains (renOA π a)) &&
    c.heq.all (fun q => eqIn (renOC π q) c'.heq) &&
    c.hne.all (fun q => eqIn (renOC π q) c'.hne)

def tautE (c : OClauseE F Con Rol) : Bool := c.body.any (fun a => c.head.contains a)

def coverEB (L : Array (OClauseE F Con Rol)) (hs : List (ℕ × (ℕ → ℕ))) (c' : OClauseE F Con Rol) : Bool :=
  tautE c' || hs.any (fun p => match L[p.1]? with
    | some c => subsE p.2 c c'
    | none => false)

def coverAllE (L : Array (OClauseE F Con Rol)) (E : List (OClauseE F Con Rol))
    (H : List (List (ℕ × (ℕ → ℕ)))) : Bool :=
  E.length == H.length && (E.zip H).all (fun p => coverEB L p.2 p.1)

theorem eqIn_spec {D : Type} {P : D → D → Prop} (hP : ∀ a b, P a b → P b a) {I : Interp F Con Rol D}
    {d : D} {e : ℕ → D} {q : OT F × OT F} {L : List (OT F × OT F)} (h : eqIn q L = true)
    (hq : P (evalO I d e q.1) (evalO I d e q.2)) :
    ∃ q' ∈ L, P (evalO I d e q'.1) (evalO I d e q'.2) := by
  simp only [eqIn, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact ⟨q, h, hq⟩
  · exact ⟨_, h, hP _ _ hq⟩

theorem coverE_holds {D : Type} {I : Interp F Con Rol D} {L : Array (OClauseE F Con Rol)}
    (hI : ModelE I L.toList) {hs : List (ℕ × (ℕ → ℕ))} {c' : OClauseE F Con Rol}
    (h : coverEB L hs c' = true) : ModelE I [c'] := by
  intro oc hoc d e hb
  rw [List.mem_singleton] at hoc
  subst hoc
  simp only [coverEB, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨i, π⟩, -, hp⟩
  · simp only [tautE, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨a, ha, hh⟩ := h
    exact Or.inl ⟨a, hh, hb a ha⟩
  · simp only at hp
    cases hc : L[i]? with
    | none => rw [hc] at hp; cases hp
    | some c =>
      rw [hc] at hp
      simp only [subsE, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp
      obtain ⟨⟨⟨hpb, hph⟩, hpe⟩, hpn⟩ := hp
      have hcL : c ∈ L.toList := by
        obtain ⟨hi, hci⟩ := Array.getElem?_eq_some_iff.1 hc
        rw [← hci]; exact Array.getElem_mem_toList hi
      rcases hI c hcL d (e ∘ π) (fun a ha => (holds_ren I π d e a).1 (hb _ (hpb a ha))) with
        ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
      · exact Or.inl ⟨_, hph a ha, (holds_ren I π d e a).2 hh⟩
      · refine Or.inr (Or.inl (eqIn_spec (P := fun a b => a = b) (fun _ _ h => h.symm) (hpe q hq) ?_))
        simp only [renOC, evalO_ren]; exact hh
      · refine Or.inr (Or.inr (eqIn_spec (P := fun a b => a ≠ b) (fun _ _ h => Ne.symm h) (hpn q hq) ?_))
        simp only [renOC, evalO_ren]; exact hh

theorem coverE_model {D : Type} {I : Interp F Con Rol D} {L : Array (OClauseE F Con Rol)}
    {E : List (OClauseE F Con Rol)} {H : List (List (ℕ × (ℕ → ℕ)))}
    (h : coverAllE L E H = true) (hI : ModelE I L.toList) : ModelE I E := by
  simp only [coverAllE, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro c' hc'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  have hz : (E[i], H[i]'(hlen ▸ hi)) ∈ E.zip H := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, ← hlen], by simp⟩
  exact coverE_holds hI (hall _ hz) _ (List.mem_singleton_self _)

theorem modelE_iff_of_cover {D : Type} {I : Interp F Con Rol D} {E L : List (OClauseE F Con Rol)}
    {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
    (h₁ : coverAllE L.toArray E H₁ = true) (h₂ : coverAllE E.toArray L H₂ = true) :
    ModelE I E ↔ ModelE I L :=
  ⟨fun h => coverE_model h₂ (by simpa using h), fun h => coverE_model h₁ (by simpa using h)⟩

end Cover

/-! ## The frontend half with equality and loops -/

section Source

def DEntailsTS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT (selfDI σ Rs I) S Fs [] → ∀ d, I.conc A d → I.conc B d

def DUnsatTS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT (selfDI σ Rs I) S Fs [] → ∀ d, ¬ I.conc A d

def DConsistentTS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelT (selfDI σ Rs I) S Fs []

theorem closeI_nil {D : Type} (J : Interp F Con Rol D) :
    FrontTrans.closeI (· ∈ ([] : List Rol)) J = J := by
  cases J
  simp only [FrontTrans.closeI, List.not_mem_nil, false_and, not_false_eq_true, true_and, false_or]

variable [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClauseE F Con Rol)}

theorem jOf_smodelE (h : frontOKT x = true) (hO : x.OE = O.map (deloopE σ))
    (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
    (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
    (hpsi : ∀ R ∈ Rs, x.fi.psi (σ R) = none) {D : Type} {I : DI Con Rol D}
    (hI : DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts) : SModelE (jOf x.fi (selfDI σ Rs I)) O := by
  have hm := modelT_of_dmodelT h hI
  rw [hO] at hm
  intro oc hoc d e hb
  have hat : ∀ a ∈ oc.body ++ oc.head,
      holdsO (jOf x.fi (selfDI σ Rs I)) d e (deA σ a) ↔ holdsS (jOf x.fi (selfDI σ Rs I)) d e a := by
    intro a ha
    rcases a with a | R
    · exact Iff.rfl
    · have hR := hroles oc hoc _ ha R rfl
      show (jOf x.fi (selfDI σ Rs I)).conc (σ R) d ↔ (selfDI σ Rs I).role R d d
      rw [jOf_name x.fi _ (hpsi R hR)]
      exact selfDI_self I hL hR d
  rcases hm _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact (hat a (List.mem_append_left _ ha)).2 (hb a ha)) with
    ⟨a', ha', hh⟩ | hq | hq
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact Or.inl ⟨a, ha, (hat a (List.mem_append_right _ ha)).1 hh⟩
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hq)

theorem setL_dmodelT (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : x.Tc = [])
    (hO : x.OE = O.map (deloopE σ))
    (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
    (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
    (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
    {D : Type} {I : Interp F Con Rol D} (hI : SModelE I O) :
    DModelT (selfDI σ Rs (dI (setL σ Rs I))) x.fi.S.toList x.Fs x.Ts := by
  rw [selfDI_setL]
  have hm : ModelE (setL σ Rs I) x.OE := by
    rw [hO]
    intro oc' hoc' d e hb
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    have hat : ∀ a ∈ oc.body ++ oc.head, holdsO (setL σ Rs I) d e (deA σ a) ↔ holdsS I d e a :=
      fun a ha => holds_deA I hL d e (hroles oc hoc a ha) (hfresh oc hoc a ha)
    have hev : ∀ t : OT F, evalO (setL σ Rs I) d e t = evalO I d e t := by
      intro t; cases t <;> rfl
    rcases hI oc hoc d e (fun a ha =>
        (hat a (List.mem_append_left _ ha)).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with
      ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
    · exact Or.inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (hat a (List.mem_append_right _ ha)).2 hh⟩
    · exact Or.inr (Or.inl ⟨q, hq, by rw [hev, hev]; exact hh⟩)
    · exact Or.inr (Or.inr ⟨q, hq, by rw [hev, hev]; exact hh⟩)
  have := dmodelT_of_modelE h hm
  rwa [hpru, hTc, FrontSelfN.enl_nil, closeI_nil] at this

variable (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : x.Tc = []) (hTs : x.Ts = [])
  (hO : x.OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, x.fi.psi (σ R) = none)
include h hpru hTc hTs hO hL hroles hfresh hpsi

/-- **Named subsumption with equality and loops.** -/
theorem front_entailsTS {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔ DEntailsTS σ Rs x.fi.S.toList x.Fs A B := by
  constructor
  · intro hE D I hI d hAd
    rw [← hTs] at hI
    have := hE D _ (jOf_smodelE x h hO hL hroles hpsi hI) d
      ((jOf_name x.fi _ hA d).2 ((selfDI_none I hAR d).2 hAd))
    exact (selfDI_none I hBR d).1 ((jOf_name x.fi _ hB d).1 this)
  · intro hE D I hI d hAd
    have hm := setL_dmodelT x h hpru hTc hO hL hroles hfresh hI
    rw [hTs] at hm
    have := hE D _ hm d ((setL_conc_none I hAR d).2 hAd)
    exact (setL_conc_none I hBR d).1 this

theorem front_unsatTS {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔ DUnsatTS σ Rs x.fi.S.toList x.Fs A := by
  constructor
  · intro hU D I hI d hAd
    rw [← hTs] at hI
    exact hU D _ (jOf_smodelE x h hO hL hroles hpsi hI) d
      ((jOf_name x.fi _ hA d).2 ((selfDI_none I hAR d).2 hAd))
  · intro hU D I hI d hAd
    have hm := setL_dmodelT x h hpru hTc hO hL hroles hfresh hI
    rw [hTs] at hm
    exact hU D _ hm d ((setL_conc_none I hAR d).2 hAd)

theorem front_consistentTS : SConsistentE O ↔ DConsistentTS σ Rs x.fi.S.toList x.Fs := by
  constructor
  · rintro ⟨D, I, hI, hne⟩
    have hm := setL_dmodelT x h hpru hTc hO hL hroles hfresh hI
    rw [hTs] at hm
    exact ⟨D, _, hne, hm⟩
  · rintro ⟨D, I, hne, hI⟩
    rw [← hTs] at hI
    exact ⟨D, _, jOf_smodelE x h hO hL hroles hpsi hI, hne⟩

/-! ## End to end -/

variable {ε : Rol} (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hgood : goodAll σ Rs ε (elimQ O) = true)
  {E : List (OClauseE F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAllE (elimNQ σ ε O).toArray E H₁ = true) (h₂ : coverAllE E.toArray (elimNQ σ ε O) H₂ = true)
include hg hF hgood h₁ h₂

/-- **The run's answers with loops and equality are the source answers**
(subsumption). -/
theorem selfQ_entails {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE E A B ↔ DEntailsTS σ Rs x.fi.S.toList x.Fs A B := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  have he : EntailsE E A B ↔ EntailsE (elimNQ σ ε O) A B :=
    ⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩
  exact he.trans ((elimNQ_entailsE_iff hg hF hL hgood hAR hBR).trans
    (front_entailsTS x h hpru hTc hTs hO hL hroles hfresh hpsi hA hB hAR hBR))

theorem selfQ_unsat {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    UnsatE E A ↔ DUnsatTS σ Rs x.fi.S.toList x.Fs A := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  have he : UnsatE E A ↔ UnsatE (elimNQ σ ε O) A :=
    ⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩
  exact he.trans ((elimNQ_unsatE_iff hg hF hL hgood hAR).trans
    (front_unsatTS x h hpru hTc hTs hO hL hroles hfresh hpsi hA hAR))

theorem selfQ_consistent : ConsistentE E ↔ DConsistentTS σ Rs x.fi.S.toList x.Fs := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  have he : ConsistentE E ↔ ConsistentE (elimNQ σ ε O) := by
    constructor
    · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, J, (hm D J).1 hJ, hne⟩
    · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, J, (hm D J).2 hJ, hne⟩
  exact he.trans ((elimNQ_consistentE_iff hg hF hL hgood).trans
    (front_consistentTS x h hpru hTc hTs hO hL hroles hfresh hpsi))

end Source

end ContextCalculus.CBAlg.FrontSelfNQ
