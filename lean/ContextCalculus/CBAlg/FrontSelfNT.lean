import ContextCalculus.CBAlg.FrontSelfNG

/-!
# Loops with transitive roles

`FrontSelfNG.gen_entails` needs the completeness map of the frontend check to
be the identity on the clause model.  With transitive roles it is not: the
frontend check with closed roles (`FrontCheck.dmodelT_of_modelE`) replaces each
role of the closure set `Tc` by its transitive closure (`FrontTrans.closeI`),
and that changes the loops of a closed role.  When no loop role is closed
(`Tc ∩ Rs = ∅`) the loops are unchanged, so the loop semantics survives the
closure.

* `genK_entails` (`unsat`, `consistent`): `gen_entails` with a completeness map
  `k` that keeps the concepts and the roles of `Rs`.
* `front_entailsTT` (`unsat`, `consistent`): the frontend check with equality,
  transitive and closed roles (`frontOKT`, no pruned bridge, no loop role
  closed) on KM's clauses with loops written as loop concepts gives the source
  answers with the loop semantics and transitive roles.
* `selfT_entails` (`unsat`, `consistent`): end to end through `elimNQ` (a run
  with equality); `selfTN_entails` (`unsat`, `consistent`): through `elimN` (an
  equality-free run, its clauses read as clauses with equality by `liftE`).
-/

namespace ContextCalculus.CBAlg.FrontSelfNT

open ContextCalculus.CBAlg EqGlobal EqProc FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontSelfNQ
  FrontSelfNA FrontSelfNG FrontCheck FrontTrans

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq Con] [DecidableEq Rol]

theorem lookR_mem {σ : Rol → Con} {Rs : List Rol} {c : Con} {R : Rol} (h : lookR σ Rs c = some R) :
    R ∈ Rs := List.mem_of_find?_eq_some h

theorem lookR_eq {σ : Rol → Con} {Rs : List Rol} {c : Con} {R : Rol} (h : lookR σ Rs c = some R) :
    σ R = c := by
  have := List.find?_some h
  simpa using this

/-- `FrontSelfN.holds_deA` with the role condition on loop atoms only. -/
theorem holds_deA' {D : Type} {σ : Rol → Con} {Rs : List Rol} (I : Interp F Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (d : D) (e : ℕ → D) {a : SAt F Con Rol}
    (hr : ∀ R, a = .self R → R ∈ Rs) (hc : ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c) :
    holdsO (setL σ Rs I) d e (deA σ a) ↔ holdsS I d e a := by
  rcases a with (B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩) | R
  · exact setL_conc_none I (hc B rfl) d
  · exact setL_conc_none I (hc B rfl) _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact setL_conc_self I hi (hr R rfl) d

section GenK

variable (MX : TSem Con Rol) (psi : Con → Option (DC Con Rol))
  (j : ∀ {D : Type}, DI Con Rol D → Interp F Con Rol D) {OE : List (OClauseE F Con Rol)}
  {σ : Rol → Con} {Rs : List Rol} {O : List (SClauseE F Con Rol)}
  (k : ∀ {D : Type}, Interp F Con Rol D → Interp F Con Rol D)
  (hkc : ∀ {D : Type} (J : Interp F Con Rol D), (k J).conc = J.conc)
  (hkr : ∀ {D : Type} (J : Interp F Con Rol D), ∀ R ∈ Rs, (k J).role R = J.role R)
  (hjc : ∀ {D : Type} (I : DI Con Rol D) (c : Con) (d : D), psi c = none → ((j I).conc c d ↔ I.conc c d))
  (hjr : ∀ {D : Type} (I : DI Con Rol D), (j I).role = I.role)
  (hto : ∀ {D : Type} (I : DI Con Rol D), MX D I → ModelE (j I) OE)
  (hfrom : ∀ {D : Type} (J : Interp F Con Rol D), ModelE J OE → MX D (dI (k J)))
  (hO : OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, psi (σ R) = none)

include hkc hkr in
/-- The completeness map keeps the loops of the loop concepts. -/
theorem selfDI_k {D : Type} (I : Interp F Con Rol D) :
    selfDI σ Rs (dI (k (setL σ Rs I))) = dI (k (setL σ Rs I)) := by
  simp only [selfDI, dI]
  congr 1
  funext c d
  cases hc : lookR σ Rs c with
  | none => rfl
  | some R =>
    show (k (setL σ Rs I)).role R d d = (k (setL σ Rs I)).conc c d
    rw [hkr _ R (lookR_mem hc), hkc]
    simp only [setL, hc]

theorem genK_to (hjc : ∀ {D : Type} (I : DI Con Rol D) (c : Con) (d : D), psi c = none →
      ((j I).conc c d ↔ I.conc c d))
    (hjr : ∀ {D : Type} (I : DI Con Rol D), (j I).role = I.role)
    (hto : ∀ {D : Type} (I : DI Con Rol D), MX D I → ModelE (j I) OE)
    (hO : OE = O.map (deloopE σ))
    (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
    (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Rs)
    (hpsi : ∀ R ∈ Rs, psi (σ R) = none)
    {D : Type} {I : DI Con Rol D} (hI : MX D (selfDI σ Rs I)) :
    SModelE (j (selfDI σ Rs I)) O := by
  have hm := hto _ hI
  rw [hO] at hm
  intro oc hoc d e hb
  have hat : ∀ a ∈ oc.body ++ oc.head,
      holdsO (j (selfDI σ Rs I)) d e (deA σ a) ↔ holdsS (j (selfDI σ Rs I)) d e a := by
    intro a ha
    rcases a with a | R
    · exact Iff.rfl
    · have hR := hroles oc hoc _ ha R rfl
      show (j (selfDI σ Rs I)).conc (σ R) d ↔ (j (selfDI σ Rs I)).role R d d
      rw [hjc _ _ _ (hpsi R hR), hjr]
      exact selfDI_self I hL hR d
  rcases hm _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact (hat a (List.mem_append_left _ ha)).2 (hb a ha)) with
    ⟨a', ha', hh⟩ | hq | hq
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact Or.inl ⟨a, ha, (hat a (List.mem_append_right _ ha)).1 hh⟩
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hq)

include hkc hkr hfrom hO hL hroles hfresh

theorem genK_from {D : Type} {I : Interp F Con Rol D} (hI : SModelE I O) :
    MX D (selfDI σ Rs (dI (k (setL σ Rs I)))) := by
  rw [selfDI_k k hkc hkr]
  apply hfrom
  rw [hO]
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  have hat : ∀ a ∈ oc.body ++ oc.head, holdsO (setL σ Rs I) d e (deA σ a) ↔ holdsS I d e a :=
    fun a ha => holds_deA' I hL d e (hroles oc hoc a ha) (hfresh oc hoc a ha)
  have hev : ∀ t : OT F, evalO (setL σ Rs I) d e t = evalO I d e t := by
    intro t; cases t <;> rfl
  rcases hI oc hoc d e (fun a ha =>
      (hat a (List.mem_append_left _ ha)).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with
    ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · exact Or.inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (hat a (List.mem_append_right _ ha)).2 hh⟩
  · exact Or.inr (Or.inl ⟨q, hq, by rw [hev, hev]; exact hh⟩)
  · exact Or.inr (Or.inr ⟨q, hq, by rw [hev, hev]; exact hh⟩)

include hjc hjr hto hpsi

theorem genK_entails {A B : Con} (hA : psi A = none) (hB : psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔ TEntails (MXS MX (σ := σ) (Rs := Rs)) A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D _ (genK_to MX psi j hjc hjr hto hO hL hroles hpsi hI) d
      ((hjc _ A d hA).2 ((selfDI_none I hAR d).2 hAd))
    exact (selfDI_none I hBR d).1 ((hjc _ B d hB).1 this)
  · intro hE D I hI d hAd
    have := hE D _ (genK_from MX k hkc hkr hfrom hO hL hroles hfresh hI) d
      (by simp only [dI, hkc]; exact (setL_conc_none I hAR d).2 hAd)
    simp only [dI, hkc] at this
    exact (setL_conc_none I hBR d).1 this

theorem genK_unsat {A : Con} (hA : psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔ TUnsat (MXS MX (σ := σ) (Rs := Rs)) A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D _ (genK_to MX psi j hjc hjr hto hO hL hroles hpsi hI) d
      ((hjc _ A d hA).2 ((selfDI_none I hAR d).2 hAd))
  · intro hU D I hI d hAd
    exact hU D _ (genK_from MX k hkc hkr hfrom hO hL hroles hfresh hI) d
      (by simp only [dI, hkc]; exact (setL_conc_none I hAR d).2 hAd)

theorem genK_consistent :
    SConsistentE O ↔ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ MXS MX (σ := σ) (Rs := Rs) D I := by
  constructor
  · rintro ⟨D, I, hI, hne⟩
    exact ⟨D, _, hne, genK_from MX k hkc hkr hfrom hO hL hroles hfresh hI⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, _, genK_to MX psi j hjc hjr hto hO hL hroles hpsi hI, hne⟩

end GenK

/-! ## The frontend check with transitive and closed roles -/

/-- The closure leaves a role outside the closure set unchanged. -/
theorem closeI_role_out {D : Type} {𝒯 : Rol → Prop} (J : Interp F Con Rol D) {R : Rol} (hR : ¬ 𝒯 R) :
    (closeI 𝒯 J).role R = J.role R := by
  funext d e
  apply propext
  simp only [closeI, hR, false_and, not_false_eq_true, true_and, false_or]

/-- The source semantics with loops, functional and transitive roles. -/
abbrev MT (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) : TSem Con Rol :=
  fun _ I => DModelT I S Fs Ts

section Inst

variable [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClauseE F Con Rol)}
  (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : ∀ R ∈ Rs, R ∉ x.Tc)
  (hO : x.OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, x.fi.psi (σ R) = none)
include h hpru hTc hO hL hroles hfresh hpsi

theorem hfromT {D : Type} (J : Interp F Con Rol D) (hJ : ModelE J x.OE) :
    MT x.fi.S.toList x.Fs x.Ts D (dI (closeI (· ∈ x.Tc) J)) := by
  have := dmodelT_of_modelE h hJ
  rwa [hpru, FrontSelfN.enl_nil] at this

/-- **Loops with transitive roles: subsumption.** -/
theorem front_entailsTT {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔ TEntails (fun _ I => DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts) A B :=
  genK_entails (MT x.fi.S.toList x.Fs x.Ts) x.fi.psi (jOf x.fi) (fun J => closeI (· ∈ x.Tc) J)
    (fun _ => rfl) (fun J R hR => closeI_role_out J (hTc R hR))
    (fun I _ d hc => jOf_name x.fi I hc d) (fun _ => rfl) (fun _ hI => modelT_of_dmodelT h hI)
    (fun J hJ => hfromT x h hpru hTc hO hL hroles hfresh hpsi J hJ) hO hL hroles hfresh hpsi hA hB hAR hBR

theorem front_unsatTT {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔ TUnsat (fun _ I => DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts) A :=
  genK_unsat (MT x.fi.S.toList x.Fs x.Ts) x.fi.psi (jOf x.fi) (fun J => closeI (· ∈ x.Tc) J)
    (fun _ => rfl) (fun J R hR => closeI_role_out J (hTc R hR))
    (fun I _ d hc => jOf_name x.fi I hc d) (fun _ => rfl) (fun _ hI => modelT_of_dmodelT h hI)
    (fun J hJ => hfromT x h hpru hTc hO hL hroles hfresh hpsi J hJ) hO hL hroles hfresh hpsi hA hAR

theorem front_consistentTT :
    SConsistentE O ↔ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧
      DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts :=
  genK_consistent (MT x.fi.S.toList x.Fs x.Ts) x.fi.psi (jOf x.fi) (fun J => closeI (· ∈ x.Tc) J)
    (fun _ => rfl) (fun J R hR => closeI_role_out J (hTc R hR))
    (fun I _ d hc => jOf_name x.fi I hc d) (fun _ => rfl) (fun _ hI => modelT_of_dmodelT h hI)
    (fun J hJ => hfromT x h hpru hTc hO hL hroles hfresh hpsi J hJ) hO hL hroles hfresh hpsi

/-! ## End to end -/

section E2EQ

variable {ε : Rol} {Rs' : List Rol} (hRs : ∀ R ∈ Rs, R ∈ Rs')
  (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hL' : ∀ R₁ ∈ Rs', ∀ R₂ ∈ Rs', σ R₁ = σ R₂ → R₁ = R₂)
  (hgood : goodAll σ Rs' ε (elimQ O) = true)
  {E : List (OClauseE F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAllE (elimNQ σ ε O).toArray E H₁ = true) (h₂ : coverAllE E.toArray (elimNQ σ ε O) H₂ = true)
include hRs hg hF hL' hgood h₁ h₂

/-- **A run with equality, loops and transitive roles: subsumption.**  `Rs'`:
the roles of `elimQ` (every role), `Rs ⊆ Rs'`: the roles with a loop atom in
`O`, none of them closed. -/
theorem selfT_entails {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs', σ R ≠ A) (hBR : ∀ R ∈ Rs', σ R ≠ B) :
    EntailsE E A B ↔ TEntails (fun _ I => DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts) A B :=
  (run_entails hg hF hL' hgood h₁ h₂ hAR hBR).trans
    (front_entailsTT x h hpru hTc hO hL hroles hfresh hpsi hA hB
      (fun R hR => hAR R (hRs R hR)) (fun R hR => hBR R (hRs R hR)))

theorem selfT_unsat {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs', σ R ≠ A) :
    UnsatE E A ↔ TUnsat (fun _ I => DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts) A :=
  (run_unsat hg hF hL' hgood h₁ h₂ hAR).trans
    (front_unsatTT x h hpru hTc hO hL hroles hfresh hpsi hA (fun R hR => hAR R (hRs R hR)))

theorem selfT_consistent :
    ConsistentE E ↔ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧
      DModelT (selfDI σ Rs I) x.fi.S.toList x.Fs x.Ts :=
  (run_consistent hg hF hL' hgood h₁ h₂).trans
    (front_consistentTT x h hpru hTc hO hL hroles hfresh hpsi)

end E2EQ

end Inst

/-! ## Equality-free runs -/

/-- An equality-free clause with loops as a clause with equality. -/
def liftSE (oc : SClause F Con Rol) : SClauseE F Con Rol := ⟨oc.body, oc.head, [], []⟩

theorem sModelE_liftSE {D : Type} (I : Interp F Con Rol D) (O : List (SClause F Con Rol)) :
    SModelE I (O.map liftSE) ↔ SModel I O := by
  constructor
  · intro h oc hoc d e hb
    rcases h (liftSE oc) (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e hb with h1 | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
    · exact h1
    · simp [liftSE] at hq
    · simp [liftSE] at hq
  · intro h oc' hoc' d e hb
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    exact Or.inl (h oc hoc d e hb)

/-- The checker's form of the clause set: `deloop` then `liftE`. -/
theorem deloopE_liftSE (σ : Rol → Con) (O : List (SClause F Con Rol)) :
    (O.map liftSE).map (deloopE σ) = (O.map (deloop σ)).map FrontCheck.liftE := by
  simp only [List.map_map]
  rfl

section E2EN

variable [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs Ru : List Rol}
  {O : List (SClause F Con Rol)}
  (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : ∀ R ∈ Ru, R ∉ x.Tc)
  (hO : x.OE = (O.map (deloop σ)).map FrontCheck.liftE) (hL : LoopOK σ Rs O)
  (hRu : ∀ R ∈ Ru, R ∈ Rs)
  (hself : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Ru)
  (hpsi : ∀ R ∈ Ru, x.fi.psi (σ R) = none)
  {E : List (OClause F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAll (elimN σ O).toArray E H₁ = true) (h₂ : coverAll E.toArray (elimN σ O) H₂ = true)

include hL hRu in
theorem injU : ∀ R₁ ∈ Ru, ∀ R₂ ∈ Ru, σ R₁ = σ R₂ → R₁ = R₂ :=
  fun R₁ h₁ R₂ h₂ he => hL.inj R₁ (hRu R₁ h₁) R₂ (hRu R₂ h₂) he

include hself in
theorem selfSE : ∀ oc ∈ O.map liftSE, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Ru := by
  intro oc hoc a ha R hR
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hoc
  exact hself o ho a ha R hR

include hL hRu in
theorem freshSE : ∀ oc ∈ O.map liftSE, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c →
    ∀ R ∈ Ru, σ R ≠ c := by
  intro oc hoc a ha c hc R hR
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hoc
  exact hL.fresh o ho a ha c hc R (hRu R hR)

include h hpru hTc hO hL hRu hself hpsi h₁ h₂

/-- **An equality-free run with loops and transitive roles: subsumption.**
`Rs`: the roles of `elimN` (every role of `O`); `Ru ⊆ Rs`: the roles with a
loop atom in `O`, none of them closed. -/
theorem selfTN_entails {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E A B ↔ TEntails (fun _ I => DModelT (selfDI σ Ru I) x.fi.S.toList x.Fs x.Ts) A B := by
  have hm := fun D (J : Interp F Con Rol D) => model_iff_of_cover (I := J) h₁ h₂
  have he : Entails E A B ↔ Entails (elimN σ O) A B :=
    ⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩
  have hs : SEntails O A B ↔ SEntailsE (O.map liftSE) A B :=
    ⟨fun hE D I hI => hE D I ((sModelE_liftSE I O).1 hI),
      fun hE D I hI => hE D I ((sModelE_liftSE I O).2 hI)⟩
  exact he.trans ((elimN_entails_iff hL hAR hBR).trans (hs.trans
    (front_entailsTT x h hpru hTc (hO.trans (deloopE_liftSE σ O).symm) (injU hL hRu)
      (selfSE hself) (freshSE hL hRu) hpsi hA hB
      (fun R hR => hAR R (hRu R hR)) (fun R hR => hBR R (hRu R hR)))))

theorem selfTN_unsat {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat E A ↔ TUnsat (fun _ I => DModelT (selfDI σ Ru I) x.fi.S.toList x.Fs x.Ts) A := by
  have hm := fun D (J : Interp F Con Rol D) => model_iff_of_cover (I := J) h₁ h₂
  have he : Unsat E A ↔ Unsat (elimN σ O) A :=
    ⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩
  have hs : SUnsat O A ↔ SUnsatE (O.map liftSE) A :=
    ⟨fun hE D I hI => hE D I ((sModelE_liftSE I O).1 hI),
      fun hE D I hI => hE D I ((sModelE_liftSE I O).2 hI)⟩
  exact he.trans ((elimN_unsat_iff hL hAR).trans (hs.trans
    (front_unsatTT x h hpru hTc (hO.trans (deloopE_liftSE σ O).symm) (injU hL hRu)
      (selfSE hself) (freshSE hL hRu) hpsi hA (fun R hR => hAR R (hRu R hR)))))

theorem selfTN_consistent :
    Consistent E ↔ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧
      DModelT (selfDI σ Ru I) x.fi.S.toList x.Fs x.Ts := by
  have hm := fun D (J : Interp F Con Rol D) => model_iff_of_cover (I := J) h₁ h₂
  have he : Consistent E ↔ Consistent (elimN σ O) := by
    constructor
    · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, J, hne, (hm D J).1 hJ⟩
    · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, J, hne, (hm D J).2 hJ⟩
  have hs : SConsistent O ↔ SConsistentE (O.map liftSE) := by
    constructor
    · rintro ⟨D, I, hne, hI⟩; exact ⟨D, I, (sModelE_liftSE I O).2 hI, hne⟩
    · rintro ⟨D, I, hI, hne⟩; exact ⟨D, I, hne, (sModelE_liftSE I O).1 hI⟩
  exact he.trans ((elimN_consistent_iff hL).trans (hs.trans
    (front_consistentTT x h hpru hTc (hO.trans (deloopE_liftSE σ O).symm) (injU hL hRu)
      (selfSE hself) (freshSE hL hRu) hpsi)))

end E2EN

/-! ## With an ABox -/

/-- The source with loops and transitive roles as a TBox semantics. -/
abbrev MTT (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) : TSem Con Rol :=
  fun _ I => DModelT (selfDI σ Rs I) S Fs Ts

theorem sumClosed_TT (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) : SumClosed (MTT σ Rs S Fs Ts) := fun D1 D2 I1 I2 h1 h2 => by
  show DModelT (selfDI σ Rs (dsum I1 I2)) S Fs Ts
  rw [selfDI_dsum]; exact sumClosed_T S Fs Ts D1 D2 _ _ h1 h2

theorem full_TT {σ : Rol → Con} {Rs : List Rol} {S : List (GAx Con Rol)} (h : S.all posAx = true)
    (Fs : List (DR Rol)) (Ts : List Rol) : MTT σ Rs S Fs Ts Unit (full Con Rol) := by
  show DModelT (selfDI σ Rs (full Con Rol)) S Fs Ts
  rw [selfDI_full]; exact full_modelT h Fs Ts

section ABoxN

variable {Ec Er Ind : Type} [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs Ru : List Rol}
  {O : List (SClause F Con Rol)} (Ab : ABoxS Con Rol Ec Er Ind)
  (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : ∀ R ∈ Ru, R ∉ x.Tc)
  (hO : x.OE = (O.map (deloop σ)).map FrontCheck.liftE) (hL : LoopOK σ Rs O)
  (hRu : ∀ R ∈ Ru, R ∈ Rs)
  (hself : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Ru)
  (hpsi : ∀ R ∈ Ru, x.fi.psi (σ R) = none)
  {E : List (OClause F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAll (elimN σ O).toArray E H₁ = true) (h₂ : coverAll E.toArray (elimN σ O) H₂ = true)
  (hp : posAB x.fi.S.toList Ab = true)
include h hpru hTc hO hL hRu hself hpsi h₁ h₂ hp

/-- **An equality-free run with loops, transitive roles and a positive ABox:
subsumption.** -/
theorem front_entailsATN {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E A B ↔ KEntails (MTT σ Ru x.fi.S.toList x.Fs x.Ts) Ab A B :=
  (selfTN_entails x h hpru hTc hO hL hRu hself hpsi h₁ h₂ hA hB hAR hBR).trans
    (lift_entails (sumClosed_TT σ Ru _ _ _)
      (pos_consistent (full_TT (posAB_split hp).1 _ _) (posAB_split hp).2) A B)

theorem front_unsatATN {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat E A ↔ KUnsat (MTT σ Ru x.fi.S.toList x.Fs x.Ts) Ab A :=
  (selfTN_unsat x h hpru hTc hO hL hRu hself hpsi h₁ h₂ hA hAR).trans
    (lift_unsat (sumClosed_TT σ Ru _ _ _)
      (pos_consistent (full_TT (posAB_split hp).1 _ _) (posAB_split hp).2) A)

end ABoxN

section ABoxQ

variable {Ec Er Ind : Type} [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClauseE F Con Rol)} (Ab : ABoxS Con Rol Ec Er Ind)
  (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : ∀ R ∈ Rs, R ∉ x.Tc)
  (hO : x.OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, x.fi.psi (σ R) = none)
  {ε : Rol} {Rs' : List Rol} (hRs : ∀ R ∈ Rs, R ∈ Rs')
  (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hL' : ∀ R₁ ∈ Rs', ∀ R₂ ∈ Rs', σ R₁ = σ R₂ → R₁ = R₂)
  (hgood : goodAll σ Rs' ε (elimQ O) = true)
  {E : List (OClauseE F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAllE (elimNQ σ ε O).toArray E H₁ = true) (h₂ : coverAllE E.toArray (elimNQ σ ε O) H₂ = true)
  (hp : posAB x.fi.S.toList Ab = true)
include h hpru hTc hO hL hroles hfresh hpsi hRs hg hF hL' hgood h₁ h₂ hp

/-- **A run with equality, loops, transitive roles and a positive ABox:
subsumption.** -/
theorem front_entailsATQ {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs', σ R ≠ A) (hBR : ∀ R ∈ Rs', σ R ≠ B) :
    EntailsE E A B ↔ KEntails (MTT σ Rs x.fi.S.toList x.Fs x.Ts) Ab A B :=
  (selfT_entails x h hpru hTc hO hL hroles hfresh hpsi hRs hg hF hL' hgood h₁ h₂ hA hB hAR hBR).trans
    (lift_entails (sumClosed_TT σ Rs _ _ _)
      (pos_consistent (full_TT (posAB_split hp).1 _ _) (posAB_split hp).2) A B)

theorem front_unsatATQ {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs', σ R ≠ A) :
    UnsatE E A ↔ KUnsat (MTT σ Rs x.fi.S.toList x.Fs x.Ts) Ab A :=
  (selfT_unsat x h hpru hTc hO hL hroles hfresh hpsi hRs hg hF hL' hgood h₁ h₂ hA hAR).trans
    (lift_unsat (sumClosed_TT σ Rs _ _ _)
      (pos_consistent (full_TT (posAB_split hp).1 _ _) (posAB_split hp).2) A)

end ABoxQ

end ContextCalculus.CBAlg.FrontSelfNT
