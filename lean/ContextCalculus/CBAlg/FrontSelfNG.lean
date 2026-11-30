import ContextCalculus.CBAlg.FrontSelfNA
import ContextCalculus.CBAlg.FrontCheckN

/-!
# Loops with numbers: one argument for every frontend variant with equality

`gen_entails` (`gen_unsat`, `gen_consistent`): any frontend check with
equality whose soundness map `j` (a source model to a clause model) keeps the
roles and the names without a definer, and whose completeness map (a clause
model to a source model) is the identity once there is no closed role and no
pruned bridge, gives the source answers with the loop semantics for KM's
clauses with loops.  Instances: `FrontCheckQ` (at most one, `front_entailsQS`)
and `FrontCheckN` (numbers above one, `front_entailsNS`); end to end with
`elimNQ`: `selfQQ_entails`, `selfQN_entails`.
-/

namespace ContextCalculus.CBAlg.FrontSelfNG

open ContextCalculus.CBAlg EqGlobal EqProc FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontSelfNQ
  FrontSelfNA FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq Con] [DecidableEq Rol]

section Gen

variable (MX : TSem Con Rol) (psi : Con → Option (DC Con Rol))
  (j : ∀ {D : Type}, DI Con Rol D → Interp F Con Rol D) {OE : List (OClauseE F Con Rol)}
  {σ : Rol → Con} {Rs : List Rol} {O : List (SClauseE F Con Rol)}
  (hjc : ∀ {D : Type} (I : DI Con Rol D) (c : Con) (d : D), psi c = none → ((j I).conc c d ↔ I.conc c d))
  (hjr : ∀ {D : Type} (I : DI Con Rol D), (j I).role = I.role)
  (hto : ∀ {D : Type} (I : DI Con Rol D), MX D I → ModelE (j I) OE)
  (hfrom : ∀ {D : Type} (J : Interp F Con Rol D), ModelE J OE → MX D (dI J))
  (hO : OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, psi (σ R) = none)
include hjc hjr hto hfrom hO hL hroles hfresh hpsi

theorem gen_to {D : Type} {I : DI Con Rol D} (hI : MX D (selfDI σ Rs I)) :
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

theorem gen_from {D : Type} {I : Interp F Con Rol D} (hI : SModelE I O) :
    MX D (selfDI σ Rs (dI (setL σ Rs I))) := by
  rw [selfDI_setL]
  apply hfrom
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

/-- The loop semantics of `MX`. -/
abbrev MXS : TSem Con Rol := fun D I => MX D (selfDI σ Rs I)

theorem gen_entails {A B : Con} (hA : psi A = none) (hB : psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔ TEntails (MXS MX (σ := σ) (Rs := Rs)) A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D _ (gen_to MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI) d
      ((hjc _ A d hA).2 ((selfDI_none I hAR d).2 hAd))
    exact (selfDI_none I hBR d).1 ((hjc _ B d hB).1 this)
  · intro hE D I hI d hAd
    have := hE D _ (gen_from MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI) d
      ((setL_conc_none I hAR d).2 hAd)
    exact (setL_conc_none I hBR d).1 this

theorem gen_unsat {A : Con} (hA : psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔ TUnsat (MXS MX (σ := σ) (Rs := Rs)) A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D _ (gen_to MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI) d
      ((hjc _ A d hA).2 ((selfDI_none I hAR d).2 hAd))
  · intro hU D I hI d hAd
    exact hU D _ (gen_from MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI) d
      ((setL_conc_none I hAR d).2 hAd)

theorem gen_consistent :
    SConsistentE O ↔ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ MXS MX (σ := σ) (Rs := Rs) D I := by
  constructor
  · rintro ⟨D, I, hI, hne⟩
    exact ⟨D, _, hne, gen_from MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, _, gen_to MX psi j hjc hjr hto hfrom hO hL hroles hfresh hpsi hI, hne⟩

end Gen

/-! ## End to end through `elimNQ` -/

section E2E

variable [DecidableEq F] {σ : Rol → Con} {Rs : List Rol} {ε : Rol} {O : List (SClauseE F Con Rol)}
  (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hgood : goodAll σ Rs ε (elimQ O) = true)
  {E : List (OClauseE F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAllE (elimNQ σ ε O).toArray E H₁ = true) (h₂ : coverAllE E.toArray (elimNQ σ ε O) H₂ = true)
include hg hF hL hgood h₁ h₂

theorem run_entails {A B : Con} (hA : ∀ R ∈ Rs, σ R ≠ A) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE E A B ↔ SEntailsE O A B := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  exact (⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩ :
    EntailsE E A B ↔ EntailsE (elimNQ σ ε O) A B).trans (elimNQ_entailsE_iff hg hF hL hgood hA hB)

theorem run_unsat {A : Con} (hA : ∀ R ∈ Rs, σ R ≠ A) : UnsatE E A ↔ SUnsatE O A := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  exact (⟨fun hE D J hJ => hE D J ((hm D J).2 hJ), fun hE D J hJ => hE D J ((hm D J).1 hJ)⟩ :
    UnsatE E A ↔ UnsatE (elimNQ σ ε O) A).trans (elimNQ_unsatE_iff hg hF hL hgood hA)

theorem run_consistent : ConsistentE E ↔ SConsistentE O := by
  have hm := fun D (J : Interp F Con Rol D) => modelE_iff_of_cover (I := J) h₁ h₂
  have he : ConsistentE E ↔ ConsistentE (elimNQ σ ε O) := by
    constructor
    · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, J, (hm D J).1 hJ, hne⟩
    · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, J, (hm D J).2 hJ, hne⟩
  exact he.trans (elimNQ_consistentE_iff hg hF hL hgood)

end E2E

/-! ## Instances: at most one, numbers above one -/

section Inst

variable [DecidableEq F] {σ : Rol → Con} {Rs : List Rol} {O : List (SClauseE F Con Rol)}
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
include hL hroles hfresh

/-- **At most one with loops: subsumption.** -/
theorem front_entailsQS (x : FInQ F Con Rol) (h : frontOKQ x = true) (hpru : x.t.fi.pru = [])
    (hTc : x.t.Tc = []) (hO : x.t.OE = O.map (deloopE σ)) (hpsi : ∀ R ∈ Rs, x.t.fi.psi (σ R) = none)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔
      TEntails (fun _ I => DModelQ (selfDI σ Rs I) x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) A B :=
  gen_entails (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) x.t.fi.psi (jOf x.t.fi)
    (fun I c d hc => jOf_name x.t.fi I hc d) (fun _ => rfl) (fun _ hI => modelQ_of_dmodelQ h hI)
    (fun J hJ => by
      have := dmodelQ_of_modelE h hJ
      rwa [hpru, hTc, FrontSelfN.enl_nil, closeI_nil] at this)
    hO hL hroles hfresh hpsi hA hB hAR hBR

theorem front_unsatQS (x : FInQ F Con Rol) (h : frontOKQ x = true) (hpru : x.t.fi.pru = [])
    (hTc : x.t.Tc = []) (hO : x.t.OE = O.map (deloopE σ)) (hpsi : ∀ R ∈ Rs, x.t.fi.psi (σ R) = none)
    {A : Con} (hA : x.t.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔ TUnsat (fun _ I => DModelQ (selfDI σ Rs I) x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) A :=
  gen_unsat (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) x.t.fi.psi (jOf x.t.fi)
    (fun I c d hc => jOf_name x.t.fi I hc d) (fun _ => rfl) (fun _ hI => modelQ_of_dmodelQ h hI)
    (fun J hJ => by
      have := dmodelQ_of_modelE h hJ
      rwa [hpru, hTc, FrontSelfN.enl_nil, closeI_nil] at this)
    hO hL hroles hfresh hpsi hA hAR

/-- **Numbers above one with loops: subsumption.** -/
theorem front_entailsNS (x : FInN F Con Rol) {gw : List (Con × List F)} (h : frontOKN x gw = true)
    (hpru : x.t.fi.pru = []) (hTc : x.t.Tc = []) (hO : x.t.OE = O.map (deloopE σ))
    (hpsi : ∀ R ∈ Rs, x.t.fi.psi (σ R) = none)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O A B ↔
      TEntails (fun _ I => DModelN (selfDI σ Rs I) x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg) A B :=
  gen_entails (fun _ I => DModelN I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg) x.t.fi.psi (jOfN x)
    (fun I c d hc => jOfN_name (x := x) I hc d) (fun _ => rfl) (fun _ hI => modelN_of_dmodelN h hI)
    (fun J hJ => by
      have := dmodelN_of_modelE h hJ
      rwa [hpru, hTc, FrontSelfN.enl_nil, closeI_nil] at this)
    hO hL hroles hfresh hpsi hA hB hAR hBR

theorem front_unsatNS (x : FInN F Con Rol) {gw : List (Con × List F)} (h : frontOKN x gw = true)
    (hpru : x.t.fi.pru = []) (hTc : x.t.Tc = []) (hO : x.t.OE = O.map (deloopE σ))
    (hpsi : ∀ R ∈ Rs, x.t.fi.psi (σ R) = none)
    {A : Con} (hA : x.t.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsatE O A ↔
      TUnsat (fun _ I => DModelN (selfDI σ Rs I) x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg) A :=
  gen_unsat (fun _ I => DModelN I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg) x.t.fi.psi (jOfN x)
    (fun I c d hc => jOfN_name (x := x) I hc d) (fun _ => rfl) (fun _ hI => modelN_of_dmodelN h hI)
    (fun J hJ => by
      have := dmodelN_of_modelE h hJ
      rwa [hpru, hTc, FrontSelfN.enl_nil, closeI_nil] at this)
    hO hL hroles hfresh hpsi hA hAR

end Inst

end ContextCalculus.CBAlg.FrontSelfNG
