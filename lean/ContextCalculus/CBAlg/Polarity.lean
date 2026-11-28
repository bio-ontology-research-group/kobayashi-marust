import ContextCalculus.CBAlg.Rename

/-!
# The polarity pass for complement definers, in the CB model's semantics

`engine/src/frontend/normalise.rs` (`polarity_definers`) post-processes the
clauses of the clausifier.  For a definer `Q` of a negation `¬A` the
clausifier emits the definition clause `Q(x) ∧ A(x) → ⊥` and the excluded
middle `→ Q(x) ∨ A(x)`.  For each candidate pair `(Q, A)`, in order, the
pass checks a gate on the current clauses (both clauses present, `Q ≠ A`,
`Q` not a query name, and every clause whose body mentions `Q` is the
definition clause or a complement constraint `N(x) ∧ Q(x) → ⊥` with
`N ∉ {Q, A}`); on acceptance it rewrites each complement constraint to
`N(x) → A(x)` and removes each excluded middle.  The module
`ContextCalculus.PolarityDefiners` proves the same pass correct over another
clause language; here it is restated over `OClause` and composed with the
CB theorems.

* `pol_model_fwd`, `pol_model_bwd`: models of the input are models of the
  output; a model of the output becomes one of the input when `Q` is read
  as the complement of `A`.
* `polRun_entails`, `polRun_unsat`, `polRun_consistent`: the three
  questions are unchanged for names other than the candidates' `Q`.
* `polRun_guarded`: the output is guarded when the input is.
* `km_alchi_pol_entails_iff`, `km_alchi_pol_unsat_iff`,
  `km_alchi_pol_consistent_iff`: the end-to-end theorems of
  `CBAlg/Rename.lean` for the clauses after the pass.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

section Pol

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- The atom mentions the concept `Q` (on any term). -/
def OA.isCon (Q : Con) : OA F Con Rol → Bool
  | .cx B => decide (B = Q)
  | .cn B _ => decide (B = Q)
  | _ => false

/-- The definition clause `Q(x) ∧ A(x) → ⊥` (either body order). -/
def isDef (Q A : Con) (oc : OClause F Con Rol) : Bool :=
  oc.head.isEmpty &&
    (oc.body == [.cx Q, .cx A] || oc.body == [.cx A, .cx Q])

/-- The excluded middle `→ Q(x) ∨ A(x)` (either head order). -/
def isEM (Q A : Con) (oc : OClause F Con Rol) : Bool :=
  oc.body.isEmpty &&
    (oc.head == [.cx Q, .cx A] || oc.head == [.cx A, .cx Q])

/-- The complement constraint `N(x) ∧ Q(x) → ⊥` with `N ∉ {Q, A}`: its `N`. -/
def ccOf (Q A : Con) (oc : OClause F Con Rol) : Option Con :=
  if oc.head.isEmpty then
    match oc.body with
    | [.cx X, .cx Y] =>
      if Y = Q ∧ X ≠ Q ∧ X ≠ A then some X
      else if X = Q ∧ Y ≠ Q ∧ Y ≠ A then some Y else none
    | _ => none
  else none

/-- The gate of one candidate pair. -/
def polGate (Q A : Con) (O : List (OClause F Con Rol)) : Prop :=
  Q ≠ A ∧ (∃ oc ∈ O, isDef Q A oc = true) ∧ (∃ oc ∈ O, isEM Q A oc = true) ∧
    ∀ oc ∈ O, (∃ a ∈ oc.body, a.isCon Q = true) → isDef Q A oc = true ∨ (ccOf Q A oc).isSome

/-- The rewrite of one clause. -/
def polRw (Q A : Con) (oc : OClause F Con Rol) : OClause F Con Rol :=
  match ccOf Q A oc with
  | some N => ⟨[.cx N], [.cx A]⟩
  | none => oc

/-- One accepted step: rewrite complement constraints, drop excluded middles. -/
def polStep (Q A : Con) (O : List (OClause F Con Rol)) : List (OClause F Con Rol) :=
  (O.filter (fun oc => !isEM Q A oc)).map (polRw Q A)

open Classical in
/-- The pass over a candidate list: a step where the gate holds. -/
noncomputable def polRun : List (Con × Con) → List (OClause F Con Rol) → List (OClause F Con Rol)
  | [], O => O
  | (Q, A) :: ps, O => polRun ps (if polGate Q A O then polStep Q A O else O)

theorem ccOf_spec {Q A : Con} {oc : OClause F Con Rol} {N : Con} (h : ccOf Q A oc = some N) :
    oc.head = [] ∧ (oc.body = [.cx N, .cx Q] ∨ oc.body = [.cx Q, .cx N]) ∧ N ≠ Q ∧ N ≠ A := by
  unfold ccOf at h
  split_ifs at h with hh
  · have hh' : oc.head = [] := List.isEmpty_iff.1 hh
    split at h
    · rename_i X Y hb
      split_ifs at h with hc hc'
      · cases h; exact ⟨hh', Or.inl (hc.1 ▸ hb), hc.2⟩
      · cases h; exact ⟨hh', Or.inr (hc'.1 ▸ hb), hc'.2⟩
    · cases h

theorem isDef_spec {Q A : Con} {oc : OClause F Con Rol} (h : isDef Q A oc = true) :
    oc.head = [] ∧ (oc.body = [.cx Q, .cx A] ∨ oc.body = [.cx A, .cx Q]) := by
  simp only [isDef, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h

theorem isEM_spec {Q A : Con} {oc : OClause F Con Rol} (h : isEM Q A oc = true) :
    oc.body = [] ∧ (oc.head = [.cx Q, .cx A] ∨ oc.head = [.cx A, .cx Q]) := by
  simp only [isEM, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h

variable {D : Type}

/-- Reinterpret `Q` as the complement of `A`. -/
def compl (J : Interp F Con Rol D) (Q A : Con) : Interp F Con Rol D :=
  ⟨fun B d => if B = Q then ¬ J.conc A d else J.conc B d, J.role, J.fn⟩

theorem evalO_compl (J : Interp F Con Rol D) (Q A : Con) (d : D) (e : ℕ → D) (t : OT F) :
    evalO (compl J Q A) d e t = evalO J d e t := by
  cases t <;> rfl

theorem holdsO_compl_of_ne {J : Interp F Con Rol D} {Q A : Con} (d : D) (e : ℕ → D)
    {a : OA F Con Rol} (ha : a.isCon Q = false) : holdsO (compl J Q A) d e a ↔ holdsO J d e a := by
  cases a with
  | cx B => have : B ≠ Q := by simpa [OA.isCon] using ha
            simp [holdsO, compl, this]
  | cn B t => have : B ≠ Q := by simpa [OA.isCon] using ha
              simp only [holdsO]; rw [evalO_compl]; simp [compl, this]
  | out R t => simp [holdsO, compl, evalO]
  | inn R t => simp [holdsO, compl, evalO]

/-- **Forward**: a model of the input is a model of the output. -/
theorem pol_model_fwd {Q A : Con} {O : List (OClause F Con Rol)} {I : Interp F Con Rol D}
    (hem : ∃ oc ∈ O, isEM Q A oc = true) (hI : Model I O) : Model I (polStep Q A O) := by
  classical
  obtain ⟨em, hemO, hemE⟩ := hem
  have hQA : ∀ d, I.conc Q d ∨ I.conc A d := by
    intro d
    obtain ⟨hb, hh⟩ := isEM_spec hemE
    obtain ⟨a, ha, hta⟩ := hI em hemO d (fun _ => d) (by simp [hb])
    rcases hh with hh | hh <;> rw [hh] at ha <;> simp at ha <;>
      rcases ha with rfl | rfl <;> simp_all [holdsO]
  intro oc hoc d e hbody
  obtain ⟨oc0, hoc0, rfl⟩ := List.mem_map.1 hoc
  have hoc0O := (List.mem_filter.1 hoc0).1
  unfold polRw at hbody ⊢
  rcases hcc : ccOf Q A oc0 with _ | N
  · simp only [hcc] at hbody ⊢
    exact hI oc0 hoc0O d e hbody
  · simp only [hcc] at hbody ⊢
    obtain ⟨hh, hb, -, -⟩ := ccOf_spec hcc
    have hN : I.conc N d := by simpa [holdsO] using hbody
    rcases hQA d with hQ | hA
    · exfalso
      obtain ⟨a, ha, -⟩ := hI oc0 hoc0O d e (by
        rcases hb with hb | hb <;> rw [hb] <;> simp [holdsO, hN, hQ])
      simp [hh] at ha
    · exact ⟨.cx A, by simp, hA⟩

/-- **Backward**: a model of the output, with `Q` read as `¬A`, is a model of
the input. -/
theorem pol_model_bwd {Q A : Con} {O : List (OClause F Con Rol)} {J : Interp F Con Rol D}
    (hgate : polGate Q A O) (hJ : Model J (polStep Q A O)) : Model (compl J Q A) O := by
  classical
  obtain ⟨hQA, ⟨df, hdfO, hdfD⟩, -, hocc⟩ := hgate
  have hdefNotEM : isEM Q A df = false := by
    obtain ⟨hh, -⟩ := isDef_spec hdfD
    cases h : isEM Q A df
    · rfl
    · obtain ⟨-, hh'⟩ := isEM_spec h
      rcases hh' with hh' | hh' <;> rw [hh'] at hh <;> simp at hh
  have hdfcc : ccOf Q A df = none := by
    rcases h : ccOf Q A df with _ | N
    · rfl
    · obtain ⟨-, hb, hNQ, hNA⟩ := ccOf_spec h
      obtain ⟨-, hb'⟩ := isDef_spec hdfD
      exfalso
      rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rw [hb] at hb' <;>
        simp at hb' <;> simp_all
  have hdfOut : df ∈ polStep Q A O := by
    refine List.mem_map.2 ⟨df, List.mem_filter.2 ⟨hdfO, by simp [hdefNotEM]⟩, ?_⟩
    simp [polRw, hdfcc]
  -- `J` keeps `Q` inside `¬A`
  have hQsub : ∀ d, J.conc Q d → ¬ J.conc A d := by
    intro d hQ hA
    obtain ⟨-, hb'⟩ := isDef_spec hdfD
    obtain ⟨a, ha, -⟩ := hJ df hdfOut d (fun _ => d) (by
      rcases hb' with hb' | hb' <;> rw [hb'] <;> simp [holdsO, hQ, hA])
    simp [(isDef_spec hdfD).1] at ha
  intro oc hoc d e hbody
  by_cases hem : isEM Q A oc = true
  · obtain ⟨-, hh⟩ := isEM_spec hem
    by_cases hA : J.conc A d
    · exact ⟨.cx A, by rcases hh with hh | hh <;> simp [hh], by
        simp [holdsO, compl, Ne.symm hQA, hA]⟩
    · exact ⟨.cx Q, by rcases hh with hh | hh <;> simp [hh], by simp [holdsO, compl, hA]⟩
  have hocOut : polRw Q A oc ∈ polStep Q A O :=
    List.mem_map.2 ⟨oc, List.mem_filter.2 ⟨hoc, by simpa using hem⟩, rfl⟩
  by_cases hmen : ∃ a ∈ oc.body, a.isCon Q = true
  · rcases hocc oc hoc hmen with hD | hC
    · obtain ⟨-, hb'⟩ := isDef_spec hD
      exfalso
      rcases hb' with hb' | hb' <;> rw [hb'] at hbody <;>
        simp [holdsO, compl, Ne.symm hQA] at hbody <;> tauto
    · obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hC
      obtain ⟨-, hb, hNQ, -⟩ := ccOf_spec hN
      exfalso
      have hJN : J.conc N d ∧ ¬ J.conc A d := by
        rcases hb with hb | hb <;> rw [hb] at hbody <;>
          simp [holdsO, compl, hNQ] at hbody <;> tauto
      obtain ⟨a, ha, hta⟩ := hJ _ hocOut d e (by simp [polRw, hN, holdsO, hJN.1])
      simp only [polRw, hN, List.mem_singleton] at ha
      subst ha
      exact hJN.2 hta
  · push Not at hmen
    have hcc : ccOf Q A oc = none := by
      rcases h : ccOf Q A oc with _ | N
      · rfl
      · obtain ⟨-, hb, -, -⟩ := ccOf_spec h
        exfalso
        rcases hb with hb | hb <;> have := hmen (.cx Q) (by simp [hb]) <;> simp [OA.isCon] at this
    have hJbody : ∀ a ∈ oc.body, holdsO J d e a := fun a ha =>
      (holdsO_compl_of_ne d e (by simpa using hmen a ha)).1 (hbody a ha)
    obtain ⟨a, ha, hta⟩ := hJ _ hocOut d e (by simpa [polRw, hcc] using hJbody)
    simp only [polRw, hcc] at ha
    refine ⟨a, ha, ?_⟩
    cases hq : a.isCon Q
    · exact (holdsO_compl_of_ne d e hq).2 hta
    · cases a with
      | cx B =>
        have hB : B = Q := by simpa [OA.isCon] using hq
        subst hB
        simp only [holdsO, compl] at hta ⊢
        exact hQsub d hta
      | cn B t =>
        have hB : B = Q := by simpa [OA.isCon] using hq
        subst hB
        simp only [holdsO, compl, evalO_compl] at hta ⊢
        exact hQsub _ hta
      | out _ _ => simp [OA.isCon] at hq
      | inn _ _ => simp [OA.isCon] at hq

theorem compl_conc_ne (J : Interp F Con Rol D) {Q A B : Con} (h : B ≠ Q) (d : D) :
    (compl J Q A).conc B d ↔ J.conc B d := by
  simp [compl, h]

/-- The run preserves entailment between names other than the candidates. -/
theorem polRun_entails :
    ∀ (ps : List (Con × Con)) (O : List (OClause F Con Rol)) {B C : Con},
      (∀ p ∈ ps, p.1 ≠ B) → (∀ p ∈ ps, p.1 ≠ C) →
      (Entails (polRun ps O) B C ↔ Entails O B C)
  | [], O, B, C, _, _ => Iff.rfl
  | (Q, A) :: ps, O, B, C, hB, hC => by
    classical
    have ih := polRun_entails ps (if polGate Q A O then polStep Q A O else O)
      (fun p hp => hB p (List.mem_cons_of_mem _ hp)) (fun p hp => hC p (List.mem_cons_of_mem _ hp))
    simp only [polRun]
    rw [ih]
    split_ifs with hg
    · have hBQ : B ≠ Q := fun h => hB (Q, A) (List.mem_cons_self) h.symm
      have hCQ : C ≠ Q := fun h => hC (Q, A) (List.mem_cons_self) h.symm
      constructor
      · intro h D I hI d hBd
        exact h D I (pol_model_fwd hg.2.2.1 hI) d hBd
      · intro h D J hJ d hBd
        have := h D (compl J Q A) (pol_model_bwd hg hJ) d ((compl_conc_ne J hBQ d).2 hBd)
        exact (compl_conc_ne J hCQ d).1 this
    · exact Iff.rfl

theorem polRun_unsat :
    ∀ (ps : List (Con × Con)) (O : List (OClause F Con Rol)) {B : Con},
      (∀ p ∈ ps, p.1 ≠ B) → (Unsat (polRun ps O) B ↔ Unsat O B)
  | [], O, B, _ => Iff.rfl
  | (Q, A) :: ps, O, B, hB => by
    classical
    have ih := polRun_unsat ps (if polGate Q A O then polStep Q A O else O)
      (fun p hp => hB p (List.mem_cons_of_mem _ hp))
    simp only [polRun]
    rw [ih]
    split_ifs with hg
    · have hBQ : B ≠ Q := fun h => hB (Q, A) (List.mem_cons_self) h.symm
      constructor
      · intro h D I hI d hBd
        exact h D I (pol_model_fwd hg.2.2.1 hI) d hBd
      · intro h D J hJ d hBd
        exact h D (compl J Q A) (pol_model_bwd hg hJ) d ((compl_conc_ne J hBQ d).2 hBd)
    · exact Iff.rfl

theorem polRun_consistent :
    ∀ (ps : List (Con × Con)) (O : List (OClause F Con Rol)),
      (Consistent (polRun ps O) ↔ Consistent O)
  | [], O => Iff.rfl
  | (Q, A) :: ps, O => by
    classical
    simp only [polRun]
    rw [polRun_consistent ps]
    split_ifs with hg
    · constructor
      · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, compl J Q A, hne, pol_model_bwd hg hJ⟩
      · rintro ⟨D, I, hne, hI⟩; exact ⟨D, I, hne, pol_model_fwd hg.2.2.1 hI⟩
    · exact Iff.rfl

theorem polRun_guarded :
    ∀ (ps : List (Con × Con)) (O : List (OClause F Con Rol)),
      (∀ oc ∈ O, oc.Guarded) → ∀ oc ∈ polRun ps O, oc.Guarded
  | [], O, h => h
  | (Q, A) :: ps, O, h => by
    classical
    simp only [polRun]
    apply polRun_guarded ps
    split_ifs
    · intro oc hoc
      obtain ⟨oc0, hoc0, rfl⟩ := List.mem_map.1 hoc
      have h0 := h oc0 (List.mem_filter.1 hoc0).1
      unfold polRw
      rcases ccOf Q A oc0 with _ | N
      · exact h0
      · refine ⟨by simp [OA.hasF, OA.term?], ?_⟩
        intro a ha j hj
        simp at ha
        rcases ha with rfl | rfl <;> simp [OA.term?] at hj
    · exact h

end Pol

/-! ## End to end with the polarity pass -/

section EndToEndPol

open Front

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable (intro : Front.Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)
  (ps : List (CSym CN RN × CSym CN RN))

/-- The clauses after the polarity pass over the candidate list `ps`. -/
noncomputable def polClauses := polRun ps (Front.tr intro O rs)

/-- Concept symbols: those of the clauses and every class name. -/
noncomputable def symsAllP : Finset (CSym CN RN) :=
  symsC (polClauses intro O rs ps) ∪ Finset.univ.image Sum.inl

/-- The interned clause set KM saturates after the pass. -/
noncomputable def kmClausesP := finL (polClauses intro O rs ps) (symsAllP intro O rs ps)

variable (fr : FinOf (symsF (polClauses intro O rs ps)) → ℕ)
  (rr : FinOf (symsR (polClauses intro O rs ps)) → ℕ)
  (bwd fwd : FinOf (symsR (polClauses intro O rs ps)) → Bool)

variable {intro O rs ps}

theorem mem_symsAllP (A : CN) : (Sum.inl A : CSym CN RN) ∈ symsAllP intro O rs ps :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem symsC_subP : symsC (polClauses intro O rs ps) ⊆ symsAllP intro O rs ps :=
  Finset.subset_union_left

theorem polClauses_guarded : ∀ oc ∈ polClauses intro O rs ps, oc.Guarded :=
  polRun_guarded ps _ (tr_guarded intro O rs)

/-- **End to end with the polarity pass, subsumption.**  The candidates'
definers are not class names (they are KM's `Q` definers). -/
theorem km_alchi_pol_entails_iff (hcov : Front.Covers O rs) (hneg : NegCover intro O)
    (hps : ∀ p ∈ ps, ∀ A : CN, p.1 ≠ .inl A) (A B : CN) :
    (PClause.bot ∈ kmRun (kmClausesP intro O rs ps) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllP intro O rs ps) (.inl A)))) ∨
      unitC (.cx (pull (symsAllP intro O rs ps) (.inl B))) ∈
        kmRun (kmClausesP intro O rs ps) fr rr bwd fwd incomparable
          (.inl (some (pull (symsAllP intro O rs ps) (.inl A))))) ↔ DEntails O A B := by
  unfold kmClausesP
  rw [km_default_entails_iff (finL_guarded _ polClauses_guarded),
    entails_finL symsC_subP (mem_symsAllP A) (mem_symsAllP B)]
  unfold polClauses
  rw [polRun_entails ps _ (fun p hp => hps p hp A) (fun p hp => hps p hp B),
    tr_entails_iff intro hcov hneg]

/-- **End to end with the polarity pass, unsatisfiable classes.** -/
theorem km_alchi_pol_unsat_iff (hcov : Front.Covers O rs) (hneg : NegCover intro O)
    (hps : ∀ p ∈ ps, ∀ A : CN, p.1 ≠ .inl A) (A : CN) :
    PClause.bot ∈ kmRun (kmClausesP intro O rs ps) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllP intro O rs ps) (.inl A)))) ↔ DUnsat O A := by
  unfold kmClausesP
  rw [km_unsat_iff (finL_guarded _ polClauses_guarded) (fun _ h => h) (fun _ _ _ h _ => h),
    unsat_finL symsC_subP (mem_symsAllP A)]
  unfold polClauses
  rw [polRun_unsat ps _ (fun p hp => hps p hp A), tr_unsat_iff intro hcov hneg]

/-- **End to end with the polarity pass, consistency.** -/
theorem km_alchi_pol_consistent_iff (hcov : Front.Covers O rs) (hneg : NegCover intro O) :
    PClause.bot ∉ kmRun (kmClausesP intro O rs ps) fr rr bwd fwd incomparable (.inl none) ↔
      DConsistent O := by
  unfold kmClausesP
  rw [km_consistent_iff (finL_guarded _ polClauses_guarded) (fun _ h => h)
    (fun _ _ _ h _ => h), consistent_finL symsC_subP]
  unfold polClauses
  rw [polRun_consistent ps, tr_consistent_iff intro hcov hneg]

end EndToEndPol

end ContextCalculus.CBAlg
