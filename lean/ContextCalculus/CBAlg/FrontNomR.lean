import ContextCalculus.CBAlg.FrontNom
import ContextCalculus.CBAlg.FrontCheckR

/-!
# Nominals with role hierarchies, transitivity and chains (`FrontCheckR`)

The readouts of `FrontNom` for the `__ria__`/`__chain__` path of the
frontend half: the same witness (`nom_witness`), with `dmodelR_of_modelE`
and `modelR_of_dmodelT` in place of the base lemmas.
-/

namespace ContextCalculus.CBAlg.FrontNom

open ContextCalculus.CBAlg ContextCalculus.CBAlg.FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

def DEntailsRN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) (noms : List Con) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelR I S Fs Ts Ch → NomS I noms → ∀ d, I.conc A d → I.conc B d

def DUnsatRN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) (noms : List Con) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelR I S Fs Ts Ch → NomS I noms → ∀ d, ¬ I.conc A d

def DConsistentRN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) (noms : List Con) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelR I S Fs Ts Ch ∧ NomS I noms

variable {x : FInR F Con Rol} {O0 Op : List (OClause F Con Rol)} {noms : List Con}
  {τ : Con → Con → Bool}

theorem front_entailsRNom (h : frontOKR x = true) (hOE : x.t.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none) :
    (Entails O0 A B → DEntailsRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms A B) ∧
      (DEntailsRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms A B → Entails Op A B) := by
  constructor
  · intro hE D I hI _ d hAd
    have hm : Model (jOf x.t.fi I) O0 := (modelE_lift_iff _ O0).1 (hOE ▸ modelR_of_dmodelT h hI)
    exact (jOf_name x.t.fi I hB d).1 (hE D _ hm d ((jOf_name x.t.fi I hA d).2 hAd))
  · intro hE D J hJ d hAd
    by_contra hBd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.t.OE :=
      hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact hBd ((ha B).1 (hE D' _ (dmodelR_of_modelE h hO) hnom a ((ha A).2 hAd)))

theorem front_unsatRNom (h : frontOKR x = true) (hOE : x.t.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) {A : Con} (hA : x.t.fi.psi A = none) :
    (Unsat O0 A → DUnsatRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms A) ∧
      (DUnsatRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms A → Unsat Op A) := by
  constructor
  · intro hU D I hI _ d hAd
    have hm : Model (jOf x.t.fi I) O0 := (modelE_lift_iff _ O0).1 (hOE ▸ modelR_of_dmodelT h hI)
    exact hU D _ hm d ((jOf_name x.t.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.t.OE :=
      hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact hU D' _ (dmodelR_of_modelE h hO) hnom a ((ha A).2 hAd)

theorem front_consistentRNom (h : frontOKR x = true) (hOE : x.t.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) :
    (Consistent Op → DConsistentRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms) ∧
      (DConsistentRN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch noms → Consistent O0) := by
  constructor
  · rintro ⟨D, J, ⟨d⟩, hJ⟩
    obtain ⟨D', J', hJ', hnom, a, -⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.t.OE :=
      hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact ⟨D', _, ⟨a⟩, dmodelR_of_modelE h hO, hnom⟩
  · rintro ⟨D, I, hne, hI, -⟩
    exact ⟨D, jOf x.t.fi I, hne, (modelE_lift_iff _ O0).1 (hOE ▸ modelR_of_dmodelT h hI)⟩

end ContextCalculus.CBAlg.FrontNom
