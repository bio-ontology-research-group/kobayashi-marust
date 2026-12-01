import ContextCalculus.CBAlg.FrontCheckT
import ContextCalculus.CBAlg.FrontCheckR

/-!
# The frontend half with at-most-one restrictions `A ⊑ ≤1 R.C`

KM clausifies `A ⊑ ≤1 R.C` with a definer `Q` (`A(x) → Q(x)`) and the schema
`Q(x) ∧ R(x,z_i) ∧ R(x,z_j) ∧ P(z_i) ∧ P(z_j) → z_i ≈ z_j` where `P` holds
everywhere `C` does (`→ P(x)` for `C = ⊤`).  The source keeps such axioms as
constraints `(A, R, C)` (`QFunc`: `A`-elements have at most one `R`-successor
in `C`); `≥1 R.C` is read as `∃R.C` (decoder).

`frontOKQ` splits the clause list: the schema clauses (`qfind`, checked by
`qsOK`) and the rest, which `FrontCheckT.frontOKT` checks.

* Soundness: every disjunct of the definer's reading `psi Q` is below the
  guard of a constraint with the same role whose filler is above `psi P`
  (`ent`), so the schema holds in every source model.
* Completeness: for every constraint `(A, R, C)` there is a schema clause with
  the same role, the clause `A(x) → Q(x)` (or `→ Q(x)` for `A = ⊤`) and
  `C(x) → P(x)` (or `→ P(x)`); the role is outside the closure set and not
  pruned, so the model built by `FrontCheckT` keeps it, and the schema clause
  gives the equation.

Readouts `front_entailsQ`, `front_unsatQ`, `front_consistentQ`.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc
  ContextCalculus.CBAlg.FrontTrans

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- `G ⊑ ≤1 R.C` in `I`. -/
def QFunc {D : Type} (I : DI Con Rol D) (q : GC Con Rol × DR Rol × GC Con Rol) : Prop :=
  ∀ d e e', gext I q.1 d → evalR I q.2.1 d e → evalR I q.2.1 d e' → gext I q.2.2 e → gext I q.2.2 e' →
    e = e'

def DModelQ {D : Type} (I : DI Con Rol D) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) : Prop :=
  DModelT I S Fs Ts ∧ ∀ q ∈ Lq, QFunc I q

def DEntailsQ (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelQ I S Fs Ts Lq → ∀ d, I.conc A d → I.conc B d

def DUnsatQ (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelQ I S Fs Ts Lq → ∀ d, ¬ I.conc A d

def DConsistentQ (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelQ I S Fs Ts Lq

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- A schema instance: guard `Q`, role `R`, filler `P`, the two role atoms and
the two neighbour indices. -/
structure QS (F Con Rol : Type) where
  Q : Con
  R : DR Rol
  P : Con
  a : OA F Con Rol
  b : OA F Con Rol
  i : ℕ
  j : ℕ

/-- `oc` is the schema `Q(x) ∧ R(x,z_i) ∧ R(x,z_j) ∧ P(z_i) ∧ P(z_j) → z_i ≈ z_j`
(atoms in any order). -/
def qsOK (oc : OClauseE F Con Rol) (s : QS F Con Rol) : Bool :=
  oc.head.isEmpty && oc.hne.isEmpty &&
  (oc.heq == [(.z s.i, .z s.j)] || oc.heq == [(.z s.j, .z s.i)]) &&
  roleOf s.a == some (s.R, .z s.i) && roleOf s.b == some (s.R, .z s.j) && s.i != s.j &&
  oc.body.all (fun c => c == .cx s.Q || c == s.a || c == s.b || c == .cn s.P (.z s.i) ||
    c == .cn s.P (.z s.j)) &&
  [.cx s.Q, s.a, s.b, .cn s.P (.z s.i), .cn s.P (.z s.j)].all oc.body.contains

/-- Untrusted: read the schema off a clause. -/
def qfind (oc : OClauseE F Con Rol) : Option (QS F Con Rol) :=
  match oc.body.filterMap cxOf, oc.body.filter (fun a => (roleOf a).isSome) with
  | [Q], [a, b] =>
    match roleOf a, roleOf b with
    | some (R, .z i), some (_, .z j) =>
      match oc.body.find? (fun c => match c with | .cn _ (.z k) => k == i | _ => false) with
      | some (.cn P _) =>
        let s : QS F Con Rol := ⟨Q, R, P, a, b, i, j⟩
        if qsOK oc s then some s else none
      | _ => none
    | _, _ => none
  | _, _ => none

def isQ (oc : OClauseE F Con Rol) : Bool := (qfind oc).isSome

/-- Input: `t.OE` is the whole clause list. -/
structure FInQ (F Con Rol : Type) where
  t : FInT F Con Rol
  /-- the constraints `G ⊑ ≤1 R.C` of the source -/
  Lq : List (GC Con Rol × DR Rol × GC Con Rol)

variable (x : FInQ F Con Rol)

/-- The clause list without the schema clauses, for `frontOKT`. -/
def tq : FInT F Con Rol := { x.t with OE := x.t.OE.filter (fun oc => !isQ oc) }

/-- The schema holds in every source model. -/
def qsound (s : QS F Con Rol) : Bool :=
  (disjs (psiC x.t.fi.psi s.Q)).all fun g => x.Lq.any fun c => c.2.1 == s.R &&
    ent x.t.fi.fuel [] (.or (neg g) (nnf true c.1)) &&
    ent x.t.fi.fuel [] (.or (neg (psiC x.t.fi.psi s.P)) (nnf true c.2.2))

/-- `A(x) → Q(x)` for `G = A`, `→ Q(x)` for `G = ⊤`, among the equality-free clauses. -/
def guardB (G : GC Con Rol) (Q : Con) : Bool :=
  match G with
  | .atom A => (efree x.t).any (sameOC ⟨[.cx A], [.cx Q]⟩)
  | .top => (efree x.t).any (sameOC ⟨[], [.cx Q]⟩)
  | _ => false

/-- A constraint is enforced by a schema clause. -/
def qcomp (c : GC Con Rol × DR Rol × GC Con Rol) : Bool :=
  x.t.OE.any fun oc => match qfind oc with
    | some s => qsOK oc s && s.R == c.2.1 && !(x.t.Tc.contains s.R.sym) &&
        x.t.fi.pru.all (fun p => p.1 != s.R.sym) && guardB x c.1 s.Q && guardB x c.2.2 s.P
    | none => false

def frontOKQ : Bool :=
  frontOKT (tq x) &&
  x.t.OE.all (fun oc => !isQ oc || match qfind oc with
    | some s => qsOK oc s && qsound x s
    | none => false) &&
  x.Lq.all (qcomp x)

theorem qsOK_spec {oc : OClauseE F Con Rol} {s : QS F Con Rol} (h : qsOK oc s = true) :
    oc.head = [] ∧ oc.hne = [] ∧ (oc.heq = [(.z s.i, .z s.j)] ∨ oc.heq = [(.z s.j, .z s.i)]) ∧
    roleOf s.a = some (s.R, .z s.i) ∧ roleOf s.b = some (s.R, .z s.j) ∧ s.i ≠ s.j ∧
    (∀ c ∈ oc.body, c = .cx s.Q ∨ c = s.a ∨ c = s.b ∨ c = .cn s.P (.z s.i) ∨ c = .cn s.P (.z s.j)) ∧
    .cx s.Q ∈ oc.body ∧ s.a ∈ oc.body ∧ s.b ∈ oc.body ∧ .cn s.P (.z s.i) ∈ oc.body ∧
    .cn s.P (.z s.j) ∈ oc.body := by
  simp only [qsOK, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun c hc => ?_, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2⟩
  have := h7 c hc
  tauto

variable {x}

theorem mem_tq {oc : OClauseE F Con Rol} : oc ∈ (tq x).OE ↔ oc ∈ x.t.OE ∧ isQ oc = false := by
  simp [tq, List.mem_filter]

/-- The schema in an interpretation: the body holds exactly when its five atoms do. -/
theorem qbody_iff {D : Type} (J : Interp F Con Rol D) {oc : OClauseE F Con Rol} {s : QS F Con Rol}
    (h : qsOK oc s = true) (d : D) (e : ℕ → D) :
    (∀ c ∈ oc.body, holdsO J d e c) ↔ (J.conc s.Q d ∧ holdsO J d e s.a ∧ holdsO J d e s.b ∧
      J.conc s.P (e s.i) ∧ J.conc s.P (e s.j)) := by
  obtain ⟨-, -, -, -, -, -, hall, m1, m2, m3, m4, m5⟩ := qsOK_spec h
  constructor
  · intro hb
    exact ⟨hb _ m1, hb _ m2, hb _ m3, hb _ m4, hb _ m5⟩
  · rintro ⟨k1, k2, k3, k4, k5⟩ c hc
    rcases hall c hc with rfl | rfl | rfl | rfl | rfl
    · exact k1
    · exact k2
    · exact k3
    · exact k4
    · exact k5

theorem modelQ_schema {D : Type} {I : DI Con Rol D} (hI : ∀ q ∈ x.Lq, QFunc I q)
    {oc : OClauseE F Con Rol} {s : QS F Con Rol} (h1 : qsOK oc s = true) (h2 : qsound x s = true) :
    ModelE (jOf x.t.fi I) [oc] := by
  intro oc' hoc' d e hbody
  rw [List.mem_singleton] at hoc'
  subst hoc'
  obtain ⟨-, -, heq, ha, hb, -, -⟩ := qsOK_spec h1
  obtain ⟨k1, k2, k3, k4, k5⟩ := (qbody_iff _ h1 d e).1 hbody
  have hev : ∀ R d e, evalR (dI (jOf x.t.fi I)) R d e ↔ evalR I R d e := by
    intro R d e; cases R <;> rfl
  have r1 := (hev _ _ _).1 ((holds_role _ d e ha).1 k2)
  have r2 := (hev _ _ _).1 ((holds_role _ d e hb).1 k3)
  simp only [evalO] at r1 r2
  -- a disjunct of the guard's reading and its constraint
  obtain ⟨g, hg, hgd⟩ := (ext_disjs I _ d).1 k1
  obtain ⟨c, hc, hcc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h2 g hg)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcc
  obtain ⟨⟨hR, hG⟩, hC⟩ := hcc
  have vG := ent_sound _ _ _ hG D I (by simp) d
  have hGd : gext I c.1 d := by
    have := (ext_nnf I c.1 true d).1 ((vG.resolve_left (by rw [ext_neg]; exact not_not.2 hgd)))
    simpa using this
  have hCe : ∀ k, ext I (psiC x.t.fi.psi s.P) (e k) → gext I c.2.2 (e k) := by
    intro k hk
    have vC := ent_sound _ _ _ hC D I (by simp) (e k)
    have := (ext_nnf I c.2.2 true (e k)).1 (vC.resolve_left (by rw [ext_neg]; exact not_not.2 hk))
    simpa using this
  have hq := hI c hc d (e s.i) (e s.j) hGd (hR ▸ r1) (hR ▸ r2) (hCe _ k4) (hCe _ k5)
  rcases heq with he | he
  · exact Or.inr (Or.inl ⟨(.z s.i, .z s.j), by rw [he]; simp, by simp only [evalO]; exact hq⟩)
  · exact Or.inr (Or.inl ⟨(.z s.j, .z s.i), by rw [he]; simp, by simp only [evalO]; exact hq.symm⟩)

/-- **Soundness**: a model of the source with the constraints gives a model of
the whole clause list. -/
theorem modelQ_of_dmodelQ (h : frontOKQ x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) : ModelE (jOf x.t.fi I) x.t.OE := by
  simp only [frontOKQ, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hT, hQ⟩, -⟩ := h
  have hm : ModelE (jOf (tq x).fi I) (tq x).OE := modelT_of_dmodelT hT hI.1
  intro oc hoc d e hbody
  by_cases hq : isQ oc = true
  · have := hQ oc hoc
    simp only [hq, Bool.not_true, Bool.false_or] at this
    split at this
    · rename_i s _
      simp only [Bool.and_eq_true] at this
      exact modelQ_schema hI.2 this.1 this.2 oc (List.mem_singleton_self _) d e hbody
    · cases this
  · exact hm oc (mem_tq.2 ⟨hoc, by simpa using hq⟩) d e hbody

/-- **Completeness**: the model `FrontCheckT` builds from a model of the clause
list also satisfies the constraints. -/
theorem dmodelQ_of_modelE (h : frontOKQ x = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : ModelE J x.t.OE) :
    DModelQ (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq := by
  simp only [frontOKQ, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hT, -⟩, hC⟩ := h
  have hJq : ModelE J (tq x).OE := fun oc hoc => hJ oc (mem_tq.1 hoc).1
  refine ⟨dmodelT_of_modelE hT hJq, fun c hc => ?_⟩
  let K := closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J)
  obtain ⟨oc, hoc, hqc⟩ := List.any_eq_true.1 (hC c hc)
  split at hqc
  · rename_i s _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, bne_iff_ne,
      ne_eq] at hqc
    obtain ⟨⟨⟨⟨⟨h1, hR⟩, hTc⟩, hpru⟩, hgG⟩, hgC⟩ := hqc
    obtain ⟨-, -, heq, ha, hb, hij, -⟩ := qsOK_spec h1
    have hRT : s.R.sym ∉ x.t.Tc := fun hm => by rw [List.contains_iff_mem.2 hm] at hTc; cases hTc
    -- the closed model keeps the role
    have hrole : ∀ d e, evalR (dI K) s.R d e ↔ evalR (dI J) s.R d e := by
      have hen : ∀ d e, (enl x.t.fi.pru J).role s.R.sym d e ↔ J.role s.R.sym d e := by
        intro d e
        simp only [enl]
        constructor
        · rintro (h1 | ⟨r, hr, -⟩)
          · exact h1
          · exact absurd rfl (hpru _ hr)
        · exact Or.inl
      intro d e
      cases hs : s.R with
      | nm r =>
        rw [hs] at hRT hen
        show K.role r d e ↔ J.role r d e
        exact (role_close_out (𝒯 := (· ∈ x.t.Tc)) hRT).trans (hen d e)
      | iv r =>
        rw [hs] at hRT hen
        show K.role r e d ↔ J.role r e d
        exact (role_close_out (𝒯 := (· ∈ x.t.Tc)) hRT).trans (hen e d)
    -- a guard clause in `J`
    have guard : ∀ (G : GC Con Rol) (Q : Con), guardB x G Q = true → ∀ d, gext (dI K) G d → J.conc Q d := by
      intro G Q hg d hd
      unfold guardB at hg
      split at hg
      · rename_i A
        obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 hg
        have ho' := sameOC_eq hs
        subst ho'
        obtain ⟨o', ho', he, hto⟩ := (mem_efree x.t).1 ho
        rcases hJ o' ho' d (fun _ => d) (by
            intro a ha
            have : a ∈ (toOC o').body := ha
            rw [hto] at this
            rw [List.mem_singleton] at this
            subst this
            exact hd) with h3 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
        · obtain ⟨a, ha, hat⟩ := h3
          have : a ∈ (toOC o').head := ha
          rw [hto, List.mem_singleton] at this
          subst this
          exact hat
        · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
        · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
      · obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 hg
        have ho' := sameOC_eq hs
        subst ho'
        obtain ⟨o', ho', he, hto⟩ := (mem_efree x.t).1 ho
        rcases hJ o' ho' d (fun _ => d) (by
            intro a ha
            have : a ∈ (toOC o').body := ha
            rw [hto] at this
            simp at this) with h3 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
        · obtain ⟨a, ha, hat⟩ := h3
          have : a ∈ (toOC o').head := ha
          rw [hto, List.mem_singleton] at this
          subst this
          exact hat
        · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
        · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
      · cases hg
    intro d e1 e2 hG h1' h2' hc1 hc2
    let ev : ℕ → D := fun k => if k = s.i then e1 else e2
    have hi : ev s.i = e1 := by simp [ev]
    have hj : ev s.j = e2 := by simp [ev, Ne.symm hij]
    have hbody : ∀ c ∈ oc.body, holdsO J d ev c := by
      refine (qbody_iff J h1 d ev).2 ⟨guard _ _ hgG d hG, ?_, ?_, ?_, ?_⟩
      · exact (holds_role J d ev ha).2 (by simp only [evalO, hi]; exact (hrole _ _).1 (hR ▸ h1'))
      · exact (holds_role J d ev hb).2 (by simp only [evalO, hj]; exact (hrole _ _).1 (hR ▸ h2'))
      · rw [hi]; exact guard _ _ hgC e1 hc1
      · rw [hj]; exact guard _ _ hgC e2 hc2
    obtain ⟨hh, hn, -⟩ := qsOK_spec h1
    rcases hJ oc hoc d ev hbody with h3 | ⟨pq, hpq, hval⟩ | ⟨pq, hpq, -⟩
    · obtain ⟨a, ha', -⟩ := h3; rw [hh] at ha'; simp at ha'
    · rcases heq with he | he <;> rw [he, List.mem_singleton] at hpq <;> subst hpq <;>
        simp only [evalO, hi, hj] at hval
      · exact hval
      · exact hval.symm
    · rw [hn] at hpq; simp at hpq
  · cases hqc

/-! ## The readouts -/

theorem front_entailsQ (h : frontOKQ x = true) {A B : Con} (hA : x.t.fi.psi A = none)
    (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ DEntailsQ x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOf x.t.fi I) (modelQ_of_dmodelQ h hI) d ((jOf_name x.t.fi I hA d).2 hAd)
    exact (jOf_name x.t.fi I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D _ (dmodelQ_of_modelE h hJ) d hAd

theorem front_unsatQ (h : frontOKQ x = true) {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ DUnsatQ x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOf x.t.fi I) (modelQ_of_dmodelQ h hI) d ((jOf_name x.t.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D _ (dmodelQ_of_modelE h hJ) d hAd

theorem front_consistentQ (h : frontOKQ x = true) :
    ConsistentE x.t.OE ↔ DConsistentQ x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, _, hne, dmodelQ_of_modelE h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOf x.t.fi I, modelQ_of_dmodelQ h hI, hne⟩

end ContextCalculus.CBAlg.FrontCheck
