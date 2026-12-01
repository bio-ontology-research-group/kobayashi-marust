import ContextCalculus.CBAlg.FrontCheckE
import ContextCalculus.CBAlg.FrontTransX

/-!
# The frontend half with functional and transitive roles

Extends `FrontCheckE` by transitive roles `Ts` of the source.  KM drops the
transitivity axioms and encodes each existential consumer over a transitive
`T` with a marker `P` (`__trans__T__C`): `T(x,z₀) ∧ C(z₀) → P(x)`,
`T(x,z₀) ∧ P(z₀) → P(x)`, `P(x) → Q(x)`.

* Soundness (a source model gives a clause model): the marker is read as
  `∃T.C` (an untrusted `psi` entry); the propagation clause
  `T(x,z₀) ∧ P(z₀) → P(x)` holds by the transitivity of `T` (`transB`), the
  other clauses by `frontOK` as before.
* Completeness (a clause model gives a source model): the roles of `Ts` are
  replaced by their transitive closures (`FrontTrans.closeI`); every clause
  without equality is admissible (`admB`, `FrontTransX.close_modelX`), so the
  closure is again a model, now with `Ts` transitive; functional roles must
  be outside `Ts` and keep their values.

`frontOKT` is the Boolean check; readouts `front_entailsT`, `front_unsatT`,
`front_consistentT`; `entails_liftE` etc. relate an equality-free clause set
to its lift into `OClauseE`.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc
  ContextCalculus.CBAlg.FrontTrans

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

def TransR {D : Type} (I : DI Con Rol D) (T : Rol) : Prop :=
  ∀ a b c, I.role T a b → I.role T b c → I.role T a c

def DModelT {D : Type} (I : DI Con Rol D) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) : Prop :=
  DModel I S ∧ (∀ R ∈ Fs, Func I R) ∧ ∀ T ∈ Ts, TransR I T

def DEntailsT (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT I S Fs Ts → ∀ d, I.conc A d → I.conc B d

def DUnsatT (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT I S Fs Ts → ∀ d, ¬ I.conc A d

def DConsistentT (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelT I S Fs Ts

/-! ## Equality-free clause sets as clause sets with equality -/

def liftE (oc : OClause F Con Rol) : OClauseE F Con Rol := ⟨oc.body, oc.head, [], []⟩

theorem modelE_lift_iff {D : Type} (J : Interp F Con Rol D) (O : List (OClause F Con Rol)) :
    ModelE J (O.map liftE) ↔ Model J O := by
  constructor
  · intro h oc hoc d e hb
    rcases h (liftE oc) (List.mem_map_of_mem hoc) d e hb with h1 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · exact h1
    · simp [liftE] at hp
    · simp [liftE] at hp
  · intro h oc hoc d e hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hoc
    exact Or.inl (h o ho d e hb)

theorem entails_liftE (O : List (OClause F Con Rol)) (A B : Con) :
    Entails O A B ↔ EntailsE (O.map liftE) A B := by
  constructor
  · intro h D J hJ d hA; exact h D J ((modelE_lift_iff J O).1 hJ) d hA
  · intro h D J hJ d hA; exact h D J ((modelE_lift_iff J O).2 hJ) d hA

theorem unsat_liftE (O : List (OClause F Con Rol)) (A : Con) :
    Unsat O A ↔ UnsatE (O.map liftE) A := by
  constructor
  · intro h D J hJ d hA; exact h D J ((modelE_lift_iff J O).1 hJ) d hA
  · intro h D J hJ d hA; exact h D J ((modelE_lift_iff J O).2 hJ) d hA

theorem consistent_liftE (O : List (OClause F Con Rol)) :
    Consistent O ↔ ConsistentE (O.map liftE) := by
  constructor
  · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, J, (modelE_lift_iff J O).2 hJ, hne⟩
  · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, J, hne, (modelE_lift_iff J O).1 hJ⟩

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-! ## The check -/

structure FInT (F Con Rol : Type) where
  fi : FIn F Con Rol
  OE : List (OClauseE F Con Rol)
  Fs : List (DR Rol)
  Ts : List Rol
  /-- the roles replaced by their transitive closure: the transitive roles and
  the roles they are included in (untrusted; checked by `admB`) -/
  Tc : List Rol := Ts
  /-- per equality-free clause (in `efree` order): indices of the clauses
  `admB` may look up (untrusted; none: the whole list) -/
  ah : Array (List ℕ) := #[]

variable (x : FInT F Con Rol)

def eqFreeB (oc : OClauseE F Con Rol) : Bool := oc.heq.isEmpty && oc.hne.isEmpty

/-- The equality-free clauses of the clause set. -/
def efree : List (OClause F Con Rol) := (x.OE.filter eqFreeB).map toOC

/-- A marker propagation clause `T(x,z₀) ∧ P(z₀) → P(x)` for a transitive `T`
whose marker reads `∃T.G`. -/
def transB (oc : OClause F Con Rol) : Bool :=
  match oc.head with
  | [.cx P] =>
    match x.fi.psi P with
    | some (.ex (.nm T) _) => x.Ts.contains T && x.fi.pru.all (fun p => p.1 != T) &&
        permB oc ⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩
    | _ => false
  | _ => false

/-- The clause of the whole list that is not in the `frontOK` list. -/
def otherB (oc : OClauseE F Con Rol) : Bool :=
  if eqFreeB oc then transB x (toOC oc)
  else match funSch oc with
    | some R => x.Fs.contains R && !(x.Tc.contains R.sym)
    | none => false

/-- Walk the whole clause list and the `frontOK` list (a subsequence of its
equality-free clauses) together: linear where the two `all`/`any` checks are
quadratic (1272: 92,105 clauses). -/
def walkB : List (OClauseE F Con Rol) → List (OClause F Con Rol) → Bool
  | [], rest => rest.isEmpty
  | oc :: os, [] => otherB x oc && walkB os []
  | oc :: os, r :: rs =>
    if eqFreeB oc && sameOC (toOC oc) r then walkB os rs else otherB x oc && walkB os (r :: rs)

theorem walkB_sound : ∀ (OE : List (OClauseE F Con Rol)) (O : List (OClause F Con Rol)), walkB x OE O = true →
    (∀ oc ∈ OE, (eqFreeB oc = true ∧ toOC oc ∈ O) ∨ otherB x oc = true) ∧
    (∀ c ∈ O, ∃ oc ∈ OE, eqFreeB oc = true ∧ toOC oc = c) := by
  intro OE
  induction OE with
  | nil =>
    intro O h
    simp only [walkB, List.isEmpty_iff] at h
    subst h
    simp
  | cons oc os ih =>
    intro O h
    cases O with
    | nil =>
      simp only [walkB, Bool.and_eq_true] at h
      obtain ⟨h1, -⟩ := ih [] h.2
      refine ⟨fun o ho => ?_, by simp⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inr h.1
      · exact h1 o ho
    | cons r rs =>
      simp only [walkB] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨h1, h2⟩ := ih rs h
        have hr : toOC oc = r := sameOC_eq hc.2
        refine ⟨fun o ho => ?_, fun c hc' => ?_⟩
        · rcases List.mem_cons.1 ho with rfl | ho
          · exact Or.inl ⟨hc.1, hr ▸ List.mem_cons_self⟩
          · rcases h1 o ho with ⟨he, hm⟩ | hm
            · exact Or.inl ⟨he, List.mem_cons_of_mem _ hm⟩
            · exact Or.inr hm
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact ⟨oc, List.mem_cons_self, hc.1, hr⟩
          · obtain ⟨o, ho, he, hto⟩ := h2 c hc'
            exact ⟨o, List.mem_cons_of_mem _ ho, he, hto⟩
      · simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := ih (r :: rs) h.2
        refine ⟨fun o ho => ?_, fun c hc' => ?_⟩
        · rcases List.mem_cons.1 ho with rfl | ho
          · exact Or.inr h.1
          · exact h1 o ho
        · obtain ⟨o, ho, he, hto⟩ := h2 c hc'
          exact ⟨o, List.mem_cons_of_mem _ ho, he, hto⟩

/-- The candidates `admB` looks up for the `i`-th equality-free clause. -/
def candA (i : ℕ) : List (OClause F Con Rol) :=
  match x.ah[i]? with
  | some is => is.filterMap (fun j => (efree x)[j]?)
  | none => efree x

theorem candA_sub (i : ℕ) : ∀ c ∈ candA x i, c ∈ efree x := by
  intro c hc
  unfold candA at hc
  split at hc
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hc
    exact List.mem_of_getElem? hj
  · exact hc

/-- Every equality-free clause is admissible, looking up its candidates only. -/
def admAll : Bool :=
  ((efree x).zipIdx).all fun p => admB x.Tc (p.1 :: candA x p.2) p.1

theorem admAll_sound (h : admAll x = true) :
    ∀ oc ∈ efree x, ∃ L, (∀ c ∈ L, c ∈ efree x) ∧ admB x.Tc (oc :: L) oc = true := by
  intro oc hoc
  obtain ⟨i, hi⟩ := List.getElem_of_mem hoc
  have hm : (oc, i) ∈ (efree x).zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simpa using hi.1, ?_⟩
    simp [hi.2]
  exact ⟨candA x i, candA_sub x i, List.all_eq_true.1 h _ hm⟩

def frontOKT : Bool :=
  frontOK x.fi && x.Fs.all (fun R => x.fi.pru.all (fun p => p.1 != R.sym)) && x.Ts.all x.Tc.contains &&
  x.fi.pru.all (fun p => x.Tc.contains p.1 == x.Tc.contains p.2) &&
  (walkB x x.OE x.fi.O.toList ||
  (x.OE.all (fun oc =>
    if eqFreeB oc then x.fi.O.toList.any (sameOC (toOC oc)) || transB x (toOC oc)
    else match funSch oc with
      | some R => x.Fs.contains R && !(x.Tc.contains R.sym)
      | none => false) &&
  x.fi.O.toList.all (fun oc => x.OE.any (fun oc' => eqFreeB oc' && sameOC (toOC oc') oc)))) &&
  x.Fs.all (fun R => x.OE.any (fun oc => funSch oc == some R)) &&
  admAll x

structure OKT : Prop where
  front : frontOK x.fi = true
  pru : ∀ R ∈ x.Fs, ∀ p ∈ x.fi.pru, p.1 ≠ R.sym
  tc : ∀ T ∈ x.Ts, T ∈ x.Tc
  pruT : ∀ p ∈ x.fi.pru, (p.1 ∈ x.Tc ↔ p.2 ∈ x.Tc)
  cl : ∀ oc ∈ x.OE, (eqFreeB oc = true ∧ (toOC oc ∈ x.fi.O.toList ∨ transB x (toOC oc) = true)) ∨
    ∃ R, funSch oc = some R ∧ R ∈ x.Fs ∧ R.sym ∉ x.Tc
  back : ∀ oc ∈ x.fi.O.toList, oc ∈ efree x
  fs : ∀ R ∈ x.Fs, ∃ oc ∈ x.OE, funSch oc = some R
  adm : ∀ oc ∈ efree x, ∃ L, (∀ c ∈ L, c ∈ efree x) ∧ admB x.Tc (oc :: L) oc = true

theorem mem_efree {oc : OClause F Con Rol} :
    oc ∈ efree x ↔ ∃ o ∈ x.OE, eqFreeB o = true ∧ toOC o = oc := by
  simp [efree, List.mem_map, List.mem_filter, and_assoc]

theorem okT_of (h : frontOKT x = true) : OKT x := by
  simp only [frontOKT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hp⟩, htc⟩, hpt⟩, hw⟩, hs⟩, ha⟩ := h
  rcases Bool.or_eq_true_iff.1 hw with hw | hw
  · obtain ⟨hw1, hw2⟩ := walkB_sound x _ _ hw
    simp only [List.all_eq_true, List.any_eq_true] at hp htc hpt hs
    refine ⟨hf, fun R hR p hp' => by simpa using hp R hR p hp', fun T hT => List.contains_iff_mem.1 (htc T hT),
      fun p hp' => ?_, fun oc hoc => ?_, fun oc hoc => ?_, fun R hR => ?_, admAll_sound x ha⟩
    · have := hpt p hp'
      rw [beq_iff_eq] at this
      constructor
      · intro h1; exact List.contains_iff_mem.1 (this ▸ List.contains_iff_mem.2 h1)
      · intro h1; exact List.contains_iff_mem.1 (this.symm ▸ List.contains_iff_mem.2 h1)
    · rcases hw1 oc hoc with ⟨he, hm⟩ | hm
      · exact Or.inl ⟨he, Or.inl hm⟩
      · unfold otherB at hm
        by_cases he : eqFreeB oc = true
        · rw [if_pos he] at hm
          exact Or.inl ⟨he, Or.inr hm⟩
        · rw [if_neg he] at hm
          rcases hR : funSch oc with _ | R <;> rw [hR] at hm
          · exact absurd hm (by simp)
          · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hm
            refine Or.inr ⟨R, rfl, hm.1, fun hm' => ?_⟩
            have := hm.2
            simp_all
    · obtain ⟨o, ho, h1, h2⟩ := hw2 oc hoc
      exact (mem_efree x).2 ⟨o, ho, h1, h2⟩
    · obtain ⟨o, ho, h1⟩ := hs R hR
      exact ⟨o, ho, by simpa using h1⟩
  simp only [Bool.and_eq_true] at hw
  obtain ⟨hc, hb⟩ := hw
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hp htc hpt hc hb hs
  refine ⟨hf, fun R hR p hp' => by simpa using hp R hR p hp', fun T hT => List.contains_iff_mem.1 (htc T hT),
    fun p hp' => ?_, fun oc hoc => ?_, fun oc hoc => ?_, fun R hR => ?_, admAll_sound x ha⟩
  · have := hpt p hp'
    rw [beq_iff_eq] at this
    constructor
    · intro h1; exact List.contains_iff_mem.1 (this ▸ List.contains_iff_mem.2 h1)
    · intro h1; exact List.contains_iff_mem.1 (this.symm ▸ List.contains_iff_mem.2 h1)
  · have := hc oc hoc
    by_cases he : eqFreeB oc = true
    · rw [if_pos he] at this
      rcases Bool.or_eq_true_iff.1 this with h1 | h1
      · obtain ⟨o, ho, hs'⟩ := List.any_eq_true.1 h1
        exact Or.inl ⟨he, Or.inl (sameOC_eq hs' ▸ ho)⟩
      · exact Or.inl ⟨he, Or.inr h1⟩
    · rw [if_neg he] at this
      rcases hR : funSch oc with _ | R <;> rw [hR] at this
      · exact absurd this (by simp)
      · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
        refine Or.inr ⟨R, rfl, this.1, fun hm => ?_⟩
        have := this.2
        simp_all
  · obtain ⟨o, ho, h1, h2⟩ := hb oc hoc
    exact (mem_efree x).2 ⟨o, ho, h1, sameOC_eq h2⟩
  · obtain ⟨o, ho, h1⟩ := hs R hR
    exact ⟨o, ho, by simpa using h1⟩

theorem transB_spec {oc : OClause F Con Rol} (h : transB x oc = true) :
    ∃ P T G, x.fi.psi P = some (.ex (.nm T) G) ∧ T ∈ x.Ts ∧ (∀ p ∈ x.fi.pru, p.1 ≠ T) ∧
      PermC oc ⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩ := by
  unfold transB at h
  split at h
  · rename_i P hh
    split at h
    · rename_i T G hP
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨P, T, G, hP, h.1.1, h.1.2, permB_sound h.2⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

variable {x}

theorem eqFreeB_iff {oc : OClauseE F Con Rol} : eqFreeB oc = true ↔ oc.heq = [] ∧ oc.hne = [] := by
  simp [eqFreeB]

/-- **Soundness**: a model of the source with functional and transitive roles
gives a model of the clause set with equality. -/
theorem modelT_of_dmodelT (h : frontOKT x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelT I x.fi.S.toList x.Fs x.Ts) : ModelE (jOf x.fi I) x.OE := by
  have ok := okT_of x h
  have hm := model_of_dmodel x.fi ok.front hI.1
  have hev : ∀ R d e, evalR (dI (jOf x.fi I)) R d e ↔ evalR I R d e := by
    intro R d e; cases R <;> rfl
  intro oc hoc d e hbody
  rcases ok.cl oc hoc with ⟨-, hmem | htr⟩ | ⟨R, hR, hRF, -⟩
  · obtain ⟨a, ha, hat⟩ := hm _ hmem d e hbody
    exact Or.inl ⟨a, ha, hat⟩
  · obtain ⟨P, T, G, hP, hT, -, hp⟩ := transB_spec x htr
    have key : Model (jOf x.fi I) [(⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩ : OClause F Con Rol)] := by
      intro c hc d' e' hb
      rw [List.mem_singleton] at hc; subst hc
      have h1 : I.role T d' (e' 0) := hb (.out T (.z 0)) (by simp)
      have h2 : ext I (psiC x.fi.psi P) (e' 0) := hb (.cn P (.z 0)) (by simp)
      simp only [psiC, hP, Option.getD_some, ext, evalR] at h2
      obtain ⟨w, hw, hG⟩ := h2
      refine ⟨.cx P, by simp, ?_⟩
      show ext I (psiC x.fi.psi P) d'
      simp only [psiC, hP, Option.getD_some, ext, evalR]
      exact ⟨w, hI.2.2 T hT _ _ _ h1 hw, hG⟩
    obtain ⟨a, ha, hat⟩ := sat_perm (jOf x.fi I) ⟨hp.1.symm, hp.2.symm⟩ d e
      (key _ (List.mem_singleton_self _) d e) hbody
    exact Or.inl ⟨a, ha, hat⟩
  · obtain ⟨a, b, i, j, p, q, hb, -, he, -, ha, hb', -, hpq⟩ := funSch_spec hR
    rw [hb] at hbody
    have h1 := (hev _ _ _).1 ((holds_role _ d e ha).1 (hbody a (by simp)))
    have h2 := (hev _ _ _).1 ((holds_role _ d e hb').1 (hbody b (by simp)))
    have := hI.2.1 R hRF d _ _ h1 h2
    refine Or.inr (Or.inl ⟨(p, q), by rw [he]; simp, ?_⟩)
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm

theorem holdsO_close_role {D : Type} {𝒯 : Rol → Prop} {J : Interp F Con Rol D} {d : D} {e : ℕ → D}
    {a : OA F Con Rol} {R : DR Rol} {t : OT F} (h : FrontCheck.roleOf a = some (R, t)) (hR : ¬ 𝒯 R.sym) :
    holdsO (closeI 𝒯 J) d e a ↔ holdsO J d e a := by
  apply holdsO_close_iff
  intro R' hR'
  cases a with
  | out r t' =>
    simp only [FrontCheck.roleOf, Option.some.injEq, Prod.mk.injEq] at h
    simp only [FrontTrans.roleOf, Option.some.injEq] at hR'
    obtain ⟨rfl, -⟩ := h; subst hR'; exact hR
  | inn r t' =>
    simp only [FrontCheck.roleOf, Option.some.injEq, Prod.mk.injEq] at h
    simp only [FrontTrans.roleOf, Option.some.injEq] at hR'
    obtain ⟨rfl, -⟩ := h; subst hR'; exact hR
  | cx _ => simp [FrontCheck.roleOf] at h
  | cn _ _ => simp [FrontCheck.roleOf] at h

theorem trans_swap {D : Type} {R S : D → D → Prop} (h : ∀ a b, R a b → S b a) {a b : D}
    (hab : Relation.TransGen R a b) : Relation.TransGen S b a := by
  induction hab with
  | single h' => exact Relation.TransGen.single (h _ _ h')
  | tail _ hbc ih => exact Relation.TransGen.head (h _ _ hbc) ih

/-- **Completeness**: from a model of the clause set with equality, the
transitive closure (of the roles of `Ts`) of the model with the pruned
inverse bridges restored is a model of the source with functional and
transitive roles. -/
theorem dmodelT_of_modelE (h : frontOKT x = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : ModelE J x.OE) :
    DModelT (dI (closeI (· ∈ x.Tc) (enl x.fi.pru J))) x.fi.S.toList x.Fs x.Ts := by
  have ok := okT_of x h
  have hpruOK : pruOK x.fi = true := by
    have := ok.front
    simp only [frontOK, Bool.and_eq_true] at this; exact this.1.2
  have hJ0 : Model J (efree x) := by
    intro oc hoc d e hbody
    obtain ⟨o, ho, he, rfl⟩ := (mem_efree x).1 hoc
    rcases hJ o ho d e hbody with h1 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · exact h1
    · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
    · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
  have hJf0 : Model J x.fi.O.toList := fun oc hoc => hJ0 oc (ok.back oc hoc)
  have hEf := model_enl x.fi hpruOK hJf0
  -- the enlarged model is a model of every equality-free clause
  have hE : Model (enl x.fi.pru J) (efree x) := by
    intro oc hoc d e hbody
    obtain ⟨o, ho, he, rfl⟩ := (mem_efree x).1 hoc
    rcases ok.cl o ho with ⟨-, hmem | htr⟩ | ⟨R, hR, -, -⟩
    · exact hEf _ hmem d e hbody
    · obtain ⟨P, T, G, -, -, hnp, hp⟩ := transB_spec x htr
      have hsame : ∀ a ∈ (toOC o).body ++ (toOC o).head,
          holdsO (enl x.fi.pru J) d e a ↔ holdsO J d e a := by
        intro a ha
        apply holds_same
        intro pr hpr q hq hqe
        have ha' : a ∈ [.out T (.z 0), .cn P (.z 0), .cx P] := by
          rcases List.mem_append.1 ha with h1 | h1
          · have := hp.1.mem_iff.1 h1; simp only [List.mem_cons, List.not_mem_nil] at this ⊢; tauto
          · have := hp.2.mem_iff.1 h1; simp only [List.mem_cons, List.not_mem_nil] at this ⊢; tauto
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · simp only [FrontCheck.roleOf, Option.some.injEq] at hpr
          subst hpr
          exact hnp q hq hqe
        · simp [FrontCheck.roleOf] at hpr
        · simp [FrontCheck.roleOf] at hpr
      obtain ⟨a, ha, hat⟩ := hJ0 _ hoc d e (fun a ha =>
        (hsame a (List.mem_append_left _ ha)).1 (hbody a ha))
      exact ⟨a, ha, (hsame a (List.mem_append_right _ ha)).2 hat⟩
    · obtain ⟨_, _, _, _, _, _, _, _, he', _⟩ := funSch_spec hR
      rw [(eqFreeB_iff.1 he).1] at he'; simp at he'
  obtain ⟨hKc, htr, -⟩ := close_modelX (𝒯 := (· ∈ x.Tc))
    (fun oc hoc => by
      obtain ⟨L, hL, ha⟩ := ok.adm oc hoc
      refine admX_mono (L := oc :: L) ?_ (admB_sound List.mem_cons_self ha)
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hoc
      · exact hL c hc) hE
  let K := closeI (· ∈ x.Tc) (enl x.fi.pru J)
  have hKf : Model K x.fi.O.toList := fun oc hoc => hKc oc (ok.back oc hoc)
  -- enlarging the closed model again changes nothing
  have hKK : enl x.fi.pru K = K := by
    have hrole : (enl x.fi.pru K).role = K.role := by
      funext ρ d e
      apply propext
      constructor
      · rintro (h1 | ⟨r, hr, h1⟩)
        · exact h1
        · have hiff := ok.pruT _ hr
          have hsw : ∀ a b, (enl x.fi.pru J).role r a b → (enl x.fi.pru J).role ρ b a := by
            intro a b hab
            rcases hab with h2 | ⟨r', hr', h2⟩
            · exact Or.inr ⟨r, hr, h2⟩
            · have := (pru_unique x.fi hpruOK hr hr').2 rfl
              simp only at this
              subst this
              exact Or.inl h2
          by_cases hρ : ρ ∈ x.Tc
          · have hrT : r ∈ x.Tc := hiff.1 hρ
            exact (role_close_in hρ).2 (trans_swap hsw ((role_close_in hrT).1 h1))
          · have hrT : r ∉ x.Tc := fun h' => hρ (hiff.2 h')
            exact (role_close_out hρ).2 (hsw _ _ ((role_close_out hrT).1 h1))
      · exact Or.inl
    show (⟨K.conc, (enl x.fi.pru K).role, K.fn⟩ : Interp F Con Rol D) = K
    rw [hrole]
  have hD := dmodel_of_model x.fi ok.front hKf
  rw [hKK] at hD
  refine ⟨hD, fun R hR => ?_, fun T hT => htr T (ok.tc T hT)⟩
  have hpru : ∀ p ∈ x.fi.pru, p.1 ≠ R.sym := ok.pru R hR
  have hen : ∀ d e, (enl x.fi.pru J).role R.sym d e ↔ J.role R.sym d e := by
    intro d e
    simp only [enl]
    constructor
    · rintro (h1 | ⟨r, hr, -⟩)
      · exact h1
      · exact absurd rfl (hpru _ hr)
    · exact Or.inl
  obtain ⟨oc, hoc, hs⟩ := ok.fs R hR
  have hRT : R.sym ∉ x.Tc := by
    rcases ok.cl oc hoc with ⟨he, -⟩ | ⟨R', hR', -, hRT⟩
    · obtain ⟨_, _, _, _, _, _, _, _, he', _⟩ := funSch_spec hs
      rw [(eqFreeB_iff.1 he).1] at he'; simp at he'
    · rw [hs] at hR'; cases hR'; exact hRT
  obtain ⟨a, b, i, j, p, q, hb, hh, he, hn, ha, hb', hij, hpq⟩ := funSch_spec hs
  intro d e1 e2 h1 h2
  have hev : ∀ d e, evalR (dI K) R d e ↔ evalR (dI J) R d e := by
    intro d e
    cases R with
    | nm r =>
      show K.role r d e ↔ J.role r d e
      exact (role_close_out (𝒯 := (· ∈ x.Tc)) hRT).trans (hen d e)
    | iv r =>
      show K.role r e d ↔ J.role r e d
      exact (role_close_out (𝒯 := (· ∈ x.Tc)) hRT).trans (hen e d)
  let ev : ℕ → D := fun k => if k = i then e1 else e2
  have hi : ev i = e1 := by simp [ev]
  have hj : ev j = e2 := by simp [ev, Ne.symm hij]
  have hbody : ∀ c ∈ oc.body, holdsO J d ev c := by
    rw [hb]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (holds_role J d ev ha).2 (by simp only [evalO, hi]; exact (hev _ _).1 h1)
    · exact (holds_role J d ev hb').2 (by simp only [evalO, hj]; exact (hev _ _).1 h2)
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

/-- **Named subsumption agrees between the clauses and the source with
functional and transitive roles.** -/
theorem front_entailsT (h : frontOKT x = true) {A B : Con} (hA : x.fi.psi A = none)
    (hB : x.fi.psi B = none) : EntailsE x.OE A B ↔ DEntailsT x.fi.S.toList x.Fs x.Ts A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOf x.fi I) (modelT_of_dmodelT h hI) d ((jOf_name x.fi I hA d).2 hAd)
    exact (jOf_name x.fi I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D _ (dmodelT_of_modelE h hJ) d hAd

theorem front_unsatT (h : frontOKT x = true) {A : Con} (hA : x.fi.psi A = none) :
    UnsatE x.OE A ↔ DUnsatT x.fi.S.toList x.Fs x.Ts A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOf x.fi I) (modelT_of_dmodelT h hI) d ((jOf_name x.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D _ (dmodelT_of_modelE h hJ) d hAd

theorem front_consistentT (h : frontOKT x = true) :
    ConsistentE x.OE ↔ DConsistentT x.fi.S.toList x.Fs x.Ts := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, _, hne, dmodelT_of_modelE h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOf x.fi I, modelT_of_dmodelT h hI, hne⟩

end ContextCalculus.CBAlg.FrontCheck
