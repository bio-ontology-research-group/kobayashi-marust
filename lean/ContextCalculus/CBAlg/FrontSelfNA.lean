import ContextCalculus.CBAlg.FrontSelfNQ
import ContextCalculus.CBAlg.FrontCheckA

/-!
# Loops with an ABox

The loop semantics `FrontSelfN.selfDI` as a TBox semantics of `FrontCheckA`
(`MS`, `MTS`): it is closed under disjoint unions (`sumClosed_S`,
`sumClosed_TS`: loops stay inside each part) and the one-point model where
everything holds is a model of every positive source (`full_S`, `full_TS`).
So `FrontCheckA.lift_entails` carries the run's answers (`self_entails`,
`selfQ_entails`) to the source with its ABox: `front_entailsAS`,
`front_unsatAS`, `front_consistentAS` (base path) and `front_entailsATS`,
`front_unsatATS`, `front_consistentATS` (equality), each given a positive
source and ABox (`posAB`), and the primed forms for any consistency witness
(the atomic one, `FrontCheckA.atomic_consistent`, applies to `MS` and `MTS`).
-/

namespace ContextCalculus.CBAlg.FrontSelfNA

open ContextCalculus.CBAlg EqGlobal EqProc FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontSelfNQ FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol Ec Er Ind : Type} [DecidableEq Con] [DecidableEq Rol]

/-- The source with loops as a TBox semantics. -/
abbrev MS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) : TSem Con Rol :=
  fun _ I => DModel (selfDI σ Rs I) S

abbrev MTS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol)) :
    TSem Con Rol :=
  fun _ I => DModelT (selfDI σ Rs I) S Fs []

theorem selfDI_dsum (σ : Rol → Con) (Rs : List Rol) {D1 D2 : Type} (I1 : DI Con Rol D1)
    (I2 : DI Con Rol D2) : selfDI σ Rs (dsum I1 I2) = dsum (selfDI σ Rs I1) (selfDI σ Rs I2) := by
  simp only [selfDI, dsum]
  congr 1
  funext c x
  rcases x with d | e <;> cases lookR σ Rs c <;> rfl

theorem selfDI_full (σ : Rol → Con) (Rs : List Rol) : selfDI σ Rs (full Con Rol) = full Con Rol := by
  simp only [selfDI, full]
  congr 1
  funext c x
  cases lookR σ Rs c <;> rfl

theorem sumClosed_S (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) :
    SumClosed (MS σ Rs S) := fun _ _ I1 I2 h1 h2 => by
  show DModel (selfDI σ Rs (dsum I1 I2)) S
  rw [selfDI_dsum]; exact dmodel_dsum h1 h2

theorem sumClosed_TS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (Fs : List (DR Rol)) :
    SumClosed (MTS σ Rs S Fs) := fun D1 D2 I1 I2 h1 h2 => by
  show DModelT (selfDI σ Rs (dsum I1 I2)) S Fs []
  rw [selfDI_dsum]; exact sumClosed_T S Fs [] D1 D2 _ _ h1 h2

theorem full_S {σ : Rol → Con} {Rs : List Rol} {S : List (GAx Con Rol)} (h : S.all posAx = true) :
    MS σ Rs S Unit (full Con Rol) := by
  show DModel (selfDI σ Rs (full Con Rol)) S
  rw [selfDI_full]; exact full_model h

theorem full_TS {σ : Rol → Con} {Rs : List Rol} {S : List (GAx Con Rol)} (h : S.all posAx = true)
    (Fs : List (DR Rol)) : MTS σ Rs S Fs Unit (full Con Rol) := by
  show DModelT (selfDI σ Rs (full Con Rol)) S Fs []
  rw [selfDI_full]; exact full_modelT h Fs []

/-! ## Base path -/

section Base

variable [DecidableEq F] (fi : FIn F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClause F Con Rol)} (Ab : ABoxS Con Rol Ec Er Ind)
  (h : frontOK fi = true) (hpru : fi.pru = []) (hO : fi.O.toList = O.map (deloop σ))
  (hL : LoopOK σ Rs O) (hpsi : ∀ R ∈ Rs, fi.psi (σ R) = none)
  {E : List (OClause F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAll (elimN σ O).toArray E H₁ = true) (h₂ : coverAll E.toArray (elimN σ O) H₂ = true)
include h hpru hO hL hpsi h₁ h₂

theorem front_entailsAS' (hc : KConsistent (MS σ Rs fi.S.toList) Ab) {A B : Con}
    (hA : fi.psi A = none) (hB : fi.psi B = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E A B ↔ KEntails (MS σ Rs fi.S.toList) Ab A B :=
  (self_entails fi h hpru hO hL hpsi h₁ h₂ hA hB hAR hBR).trans
    (lift_entails (sumClosed_S σ Rs _) hc A B)

theorem front_unsatAS' (hc : KConsistent (MS σ Rs fi.S.toList) Ab) {A : Con}
    (hA : fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat E A ↔ KUnsat (MS σ Rs fi.S.toList) Ab A :=
  (self_unsat fi h hpru hO hL hpsi h₁ h₂ hA hAR).trans (lift_unsat (sumClosed_S σ Rs _) hc A)

variable (hp : posAB fi.S.toList Ab = true)
include hp

theorem consistentAS : KConsistent (MS σ Rs fi.S.toList) Ab :=
  pos_consistent (full_S (posAB_split hp).1) (posAB_split hp).2

/-- **Loops and an ABox: subsumption.** -/
theorem front_entailsAS {A B : Con} (hA : fi.psi A = none) (hB : fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E A B ↔ KEntails (MS σ Rs fi.S.toList) Ab A B :=
  front_entailsAS' fi Ab h hpru hO hL hpsi h₁ h₂ (consistentAS fi Ab h hpru hO hL hpsi h₁ h₂ hp)
    hA hB hAR hBR

theorem front_unsatAS {A : Con} (hA : fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat E A ↔ KUnsat (MS σ Rs fi.S.toList) Ab A :=
  front_unsatAS' fi Ab h hpru hO hL hpsi h₁ h₂ (consistentAS fi Ab h hpru hO hL hpsi h₁ h₂ hp) hA hAR

end Base

/-! ## With equality -/

section Eq

variable [DecidableEq F] (x : FInT F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClauseE F Con Rol)} (Ab : ABoxS Con Rol Ec Er Ind)
  (h : frontOKT x = true) (hpru : x.fi.pru = []) (hTc : x.Tc = []) (hTs : x.Ts = [])
  (hO : x.OE = O.map (deloopE σ))
  (hL : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂)
  (hroles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs)
  (hfresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c)
  (hpsi : ∀ R ∈ Rs, x.fi.psi (σ R) = none)
  {ε : Rol} (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
  (hgood : goodAll σ Rs ε (elimQ O) = true)
  {E : List (OClauseE F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAllE (elimNQ σ ε O).toArray E H₁ = true) (h₂ : coverAllE E.toArray (elimNQ σ ε O) H₂ = true)
include h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂

theorem front_entailsATS' (hc : KConsistent (MTS σ Rs x.fi.S.toList x.Fs) Ab) {A B : Con}
    (hA : x.fi.psi A = none) (hB : x.fi.psi B = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE E A B ↔ KEntails (MTS σ Rs x.fi.S.toList x.Fs) Ab A B :=
  (selfQ_entails x h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂ hA hB hAR hBR).trans
    (lift_entails (sumClosed_TS σ Rs _ _) hc A B)

theorem front_unsatATS' (hc : KConsistent (MTS σ Rs x.fi.S.toList x.Fs) Ab) {A : Con}
    (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    UnsatE E A ↔ KUnsat (MTS σ Rs x.fi.S.toList x.Fs) Ab A :=
  (selfQ_unsat x h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂ hA hAR).trans
    (lift_unsat (sumClosed_TS σ Rs _ _) hc A)

variable (hp : posAB x.fi.S.toList Ab = true)
include hp

theorem consistentATS : KConsistent (MTS σ Rs x.fi.S.toList x.Fs) Ab :=
  pos_consistent (full_TS (posAB_split hp).1 _) (posAB_split hp).2

theorem front_entailsATS {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE E A B ↔ KEntails (MTS σ Rs x.fi.S.toList x.Fs) Ab A B :=
  front_entailsATS' x Ab h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂
    (consistentATS x Ab h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂ hp) hA hB hAR hBR

theorem front_unsatATS {A : Con} (hA : x.fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    UnsatE E A ↔ KUnsat (MTS σ Rs x.fi.S.toList x.Fs) Ab A :=
  front_unsatATS' x Ab h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂
    (consistentATS x Ab h hpru hTc hTs hO hL hroles hfresh hpsi hg hF hgood h₁ h₂ hp) hA hAR

end Eq

end ContextCalculus.CBAlg.FrontSelfNA
