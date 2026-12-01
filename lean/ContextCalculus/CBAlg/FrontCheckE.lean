import ContextCalculus.CBAlg.FrontCheck
import ContextCalculus.CBAlg.EqGlobal
import ContextCalculus.CBAlg.EqProc

/-!
# The frontend half with functional roles

`FrontCheck` relates an equality-free clause set to its DL source.  This file
adds the source axioms `Functional(R)` and `InverseFunctional(R)` (a list
`Fs` of roles, `.iv r` for an inverse-functional `r`) and clause sets with
equality (`OClauseE`).  A clause with an equation must be KM's schema
`R(x,z_i) ∧ R(x,z_j) → z_i ≈ z_j` for a role of `Fs` (`funSch`); the other
clauses are the equality-free clause set of `FrontCheck`, checked by
`frontOK` as before.  `frontOKE` also asks every role of `Fs` to have its
schema clause, and no pruned inverse bridges when `Fs` is not empty (the
enlarged roles of `model_enl` need not stay functional).

Readouts: `front_entailsE`, `front_unsatE`, `front_consistentE`: the clause
set with equality (models `ModelE`, equality as identity) and the source
with functional roles (`DModelE`) have the same named subsumptions,
unsatisfiable names and consistency.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- `R` is functional in `I`. -/
def Func {D : Type} (I : DI Con Rol D) (R : DR Rol) : Prop :=
  ∀ d e e', evalR I R d e → evalR I R d e' → e = e'

def DModelE {D : Type} (I : DI Con Rol D) (S : List (GAx Con Rol)) (Fs : List (DR Rol)) : Prop :=
  DModel I S ∧ ∀ R ∈ Fs, Func I R

def DEntailsE (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelE I S Fs → ∀ d, I.conc A d → I.conc B d

def DUnsatE (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelE I S Fs → ∀ d, ¬ I.conc A d

def DConsistentE (S : List (GAx Con Rol)) (Fs : List (DR Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelE I S Fs

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- KM's clause for a functional role: `R(x,z_i) ∧ R(x,z_j) → z_i ≈ z_j`. -/
def funSch (oc : OClauseE F Con Rol) : Option (DR Rol) :=
  match oc.body, oc.head, oc.heq, oc.hne with
  | [a, b], [], [(p, q)], [] =>
    match roleOf a, roleOf b with
    | some (R, .z i), some (R', .z j) =>
      if R = R' ∧ i ≠ j ∧ ((p = .z i ∧ q = .z j) ∨ (p = .z j ∧ q = .z i)) then some R else none
    | _, _ => none
  | _, _, _, _ => none

theorem funSch_spec {oc : OClauseE F Con Rol} {R : DR Rol} (h : funSch oc = some R) :
    ∃ a b i j p q, oc.body = [a, b] ∧ oc.head = [] ∧ oc.heq = [(p, q)] ∧ oc.hne = [] ∧
      roleOf a = some (R, .z i) ∧ roleOf b = some (R, .z j) ∧ i ≠ j ∧
      ((p = .z i ∧ q = .z j) ∨ (p = .z j ∧ q = .z i)) := by
  unfold funSch at h
  split at h
  · rename_i a b p q hb hh he hn
    split at h
    · rename_i R0 i R' j ha hb'
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hij, hpq⟩ := hc
      exact ⟨a, b, i, j, p, q, hb, hh, he, hn, ha, hb', hij, hpq⟩
    · simp at h
  · simp at h

/-- The equality-free clause of a clause without equations. -/
def toOC (oc : OClauseE F Con Rol) : OClause F Con Rol := ⟨oc.body, oc.head⟩

def sameOC (a b : OClause F Con Rol) : Bool := decide (a.body = b.body) && decide (a.head = b.head)

theorem sameOC_eq {a b : OClause F Con Rol} (h : sameOC a b = true) : a = b := by
  simp only [sameOC, Bool.and_eq_true, decide_eq_true_eq] at h
  cases a; cases b; simp_all

/-- Input of the frontend check with equality. -/
structure FInE (F Con Rol : Type) where
  fi : FIn F Con Rol
  /-- the clause set the engine saturated -/
  OE : List (OClauseE F Con Rol)
  /-- functional roles of the source (`.iv r`: `r` inverse functional) -/
  Fs : List (DR Rol)

variable (x : FInE F Con Rol)

def frontOKE : Bool :=
  frontOK x.fi && (x.Fs.isEmpty || x.fi.pru.isEmpty) &&
  x.OE.all (fun oc =>
    if oc.heq.isEmpty && oc.hne.isEmpty then x.fi.O.toList.any (sameOC (toOC oc))
    else match funSch oc with
      | some R => x.Fs.contains R
      | none => false) &&
  x.fi.O.toList.all (fun oc => x.OE.any (fun oc' =>
    oc'.heq.isEmpty && oc'.hne.isEmpty && sameOC (toOC oc') oc)) &&
  x.Fs.all (fun R => x.OE.any (fun oc => funSch oc == some R))

structure OKE : Prop where
  front : frontOK x.fi = true
  pru : x.Fs = [] ∨ x.fi.pru = []
  cl : ∀ oc ∈ x.OE, (oc.heq = [] ∧ oc.hne = [] ∧ toOC oc ∈ x.fi.O.toList) ∨
    ∃ R, funSch oc = some R ∧ R ∈ x.Fs
  back : ∀ oc ∈ x.fi.O.toList, ∃ oc' ∈ x.OE, oc'.heq = [] ∧ oc'.hne = [] ∧ toOC oc' = oc
  fs : ∀ R ∈ x.Fs, ∃ oc ∈ x.OE, funSch oc = some R

theorem okE_of (h : frontOKE x = true) : OKE x := by
  simp only [frontOKE, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hf, hp⟩, hc⟩, hb⟩, hs⟩ := h
  refine ⟨hf, hp, fun oc hoc => ?_, fun oc hoc => ?_, fun R hR => ?_⟩
  · have := hc oc hoc
    by_cases he : oc.heq = [] ∧ oc.hne = []
    · rw [if_pos he] at this
      obtain ⟨o, ho, hs'⟩ := List.any_eq_true.1 this
      exact Or.inl ⟨he.1, he.2, sameOC_eq hs' ▸ ho⟩
    · rw [if_neg he] at this
      rcases hR : funSch oc with _ | R <;> rw [hR] at this
      · exact absurd this (by simp)
      · exact Or.inr ⟨R, rfl, List.contains_iff_mem.1 this⟩
  · obtain ⟨o, ho, h1⟩ := hb oc hoc
    exact ⟨o, ho, h1.1.1, h1.1.2, sameOC_eq h1.2⟩
  · obtain ⟨o, ho, h1⟩ := hs R hR
    exact ⟨o, ho, by simpa using h1⟩

variable {x}

theorem enl_nil {D : Type} (J : Interp F Con Rol D) (ρ : Rol) (d e : D) :
    (enl ([] : List (Rol × Rol)) J).role ρ d e ↔ J.role ρ d e := by
  simp [enl]

/-- **Soundness**: a model of the source with functional roles gives a model
of the clause set with equality. -/
theorem modelE_of_dmodelE (h : frontOKE x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelE I x.fi.S.toList x.Fs) : ModelE (jOf x.fi I) x.OE := by
  have ok := okE_of x h
  have hm := model_of_dmodel x.fi ok.front hI.1
  intro oc hoc d e hbody
  rcases ok.cl oc hoc with ⟨-, -, hmem⟩ | ⟨R, hR, hRF⟩
  · obtain ⟨a, ha, hat⟩ := hm _ hmem d e hbody
    exact Or.inl ⟨a, ha, hat⟩
  · obtain ⟨a, b, i, j, p, q, hb, -, he, -, ha, hb', -, hpq⟩ := funSch_spec hR
    have hev : ∀ R d e, evalR (dI (jOf x.fi I)) R d e ↔ evalR I R d e := by
      intro R d e; cases R <;> rfl
    rw [hb] at hbody
    have h1 := (hev _ _ _).1 ((holds_role _ d e ha).1 (hbody a (by simp)))
    have h2 := (hev _ _ _).1 ((holds_role _ d e hb').1 (hbody b (by simp)))
    have := hI.2 R hRF d _ _ h1 h2
    refine Or.inr (Or.inl ⟨(p, q), by rw [he]; simp, ?_⟩)
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm

/-- **Completeness**: a model of the clause set with equality is a model of
the source with functional roles. -/
theorem dmodelE_of_modelE (h : frontOKE x = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : ModelE J x.OE) : DModelE (dI (enl x.fi.pru J)) x.fi.S.toList x.Fs := by
  have ok := okE_of x h
  have hJ0 : Model J x.fi.O.toList := by
    intro oc hoc d e hbody
    obtain ⟨oc', ho', he, hn, rfl⟩ := ok.back oc hoc
    rcases hJ oc' ho' d e hbody with h1 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · exact h1
    · rw [he] at hp; simp at hp
    · rw [hn] at hp; simp at hp
  refine ⟨dmodel_of_model x.fi ok.front hJ0, fun R hR => ?_⟩
  have hpru : x.fi.pru = [] := by
    rcases ok.pru with h1 | h1
    · rw [h1] at hR; simp at hR
    · exact h1
  obtain ⟨oc, hoc, hs⟩ := ok.fs R hR
  obtain ⟨a, b, i, j, p, q, hb, hh, he, hn, ha, hb', hij, hpq⟩ := funSch_spec hs
  intro d e1 e2 h1 h2
  have hev : ∀ R d e, evalR (dI (enl x.fi.pru J)) R d e ↔ evalR (dI J) R d e := by
    intro R d e; rw [hpru]; cases R <;> simp [evalR, dI, enl]
  let ev : ℕ → D := fun k => if k = i then e1 else e2
  have hi : ev i = e1 := by simp [ev]
  have hj : ev j = e2 := by simp [ev, Ne.symm hij]
  have hbody : ∀ c ∈ oc.body, holdsO J d ev c := by
    rw [hb]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (holds_role J d ev ha).2 (by simp only [evalO, hi]; exact (hev _ _ _).1 h1)
    · exact (holds_role J d ev hb').2 (by simp only [evalO, hj]; exact (hev _ _ _).1 h2)
  rcases hJ oc hoc d ev hbody with h3 | ⟨pq, hpq', hval⟩ | ⟨pq, hpq', -⟩
  · obtain ⟨c, hc, -⟩ := h3
    rw [hh] at hc; simp at hc
  · rw [he] at hpq'
    simp only [List.mem_singleton] at hpq'
    subst hpq'
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [evalO, hi, hj] using hval
    · simpa [evalO, hi, hj] using hval.symm
  · rw [hn] at hpq'; simp at hpq'

/-! ## The readouts -/

/-- **Named subsumption agrees between the clauses with equality and the
source with functional roles.** -/
theorem front_entailsE (h : frontOKE x = true) {A B : Con} (hA : x.fi.psi A = none)
    (hB : x.fi.psi B = none) : EntailsE x.OE A B ↔ DEntailsE x.fi.S.toList x.Fs A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOf x.fi I) (modelE_of_dmodelE h hI) d ((jOf_name x.fi I hA d).2 hAd)
    exact (jOf_name x.fi I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D (dI (enl x.fi.pru J)) (dmodelE_of_modelE h hJ) d hAd

/-- **Unsatisfiable names agree.** -/
theorem front_unsatE (h : frontOKE x = true) {A : Con} (hA : x.fi.psi A = none) :
    UnsatE x.OE A ↔ DUnsatE x.fi.S.toList x.Fs A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOf x.fi I) (modelE_of_dmodelE h hI) d ((jOf_name x.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D (dI (enl x.fi.pru J)) (dmodelE_of_modelE h hJ) d hAd

/-- **Consistency agrees.** -/
theorem front_consistentE (h : frontOKE x = true) :
    ConsistentE x.OE ↔ DConsistentE x.fi.S.toList x.Fs := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, dI (enl x.fi.pru J), hne, dmodelE_of_modelE h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOf x.fi I, modelE_of_dmodelE h hI, hne⟩

end ContextCalculus.CBAlg.FrontCheck
