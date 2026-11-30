import ContextCalculus.CBAlg.FrontCheckR
import ContextCalculus.CBAlg.FrontCheckQ

/-!
# The frontend half with an ABox: disjoint unions and a consistency witness

The certified route keeps the source's ABox (class and role assertions), but
KM's CB worker saturates the TBox clauses only.  This file proves, at the
level of the DL source of `FrontCheck` (no nominals), that a **consistent**
ABox leaves the named subsumptions and the unsatisfiable names unchanged, and
gives a per-run check that the ABox is consistent with the TBox.

* The ABox is over the source names and extra names (`Con ⊕ Ec`,
  `Rol ⊕ Er`): names that occur only in the ABox are outside the clause
  signature.  `KEntails M Ab A B` is entailment with the ABox, for any
  TBox semantics `M` (`DModel`, `DModelT`, `DModelQ`, `DModelR`).
* `dsum`: the disjoint union of two interpretations; `gext_dsum_l`,
  `gext_dsum_r`: every source concept keeps its extension on each side.
  `sumClosed_*`: every TBox semantics of the checker is closed under
  disjoint unions (concept and role inclusions, functional roles, at-most-one
  constraints, transitivity, chains).
* `lift_entails`, `lift_unsat`: if the knowledge base with the ABox has a
  model, `A ⊑ B` (and `A ⊑ ⊥`) holds with the ABox iff it holds in the TBox
  alone (`⇐`: the disjoint union of a TBox countermodel and a model of the
  knowledge base).
* The witness (`posAB`, decided per run): every right side of a concept
  inclusion and every asserted concept is built from names, `⊤`, `⊓`, `⊔`,
  `∃`, `∀` (`posC`).  Then the one-point interpretation where every name
  and every role is true is a model of the TBox, of every functional,
  at-most-one, transitivity and chain constraint, and of the ABox
  (`full_model*`, `pos_consistent*`).
* Readouts `front_entailsA*`, `front_unsatA*`, `front_consistentA*`: when
  the frontend check accepts and `posAB` holds, the clause set's named
  subsumptions and unsatisfiable names are exactly those of the source
  **with its ABox**, and the knowledge base is consistent.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc

set_option linter.unusedSectionVars false

variable {F Con Rol Ec Er Ind : Type}

/-! ## ABoxes over the source names and extra names -/

/-- Class assertions `C(a)` and role assertions `r(a, b)` (role names only:
the parser swaps the arguments of an assertion over an inverse role). -/
structure ABoxS (Con Rol Ec Er Ind : Type) where
  cas : List (GC (Con ⊕ Ec) (Rol ⊕ Er) × Ind)
  ras : List ((Rol ⊕ Er) × Ind × Ind)

/-- The source part of an interpretation of the knowledge base. -/
def resI {D : Type} (I : DI (Con ⊕ Ec) (Rol ⊕ Er) D) : DI Con Rol D :=
  ⟨fun a => I.conc (.inl a), fun r => I.role (.inl r)⟩

def AHolds {D : Type} (I : DI (Con ⊕ Ec) (Rol ⊕ Er) D) (ind : Ind → D)
    (Ab : ABoxS Con Rol Ec Er Ind) : Prop :=
  (∀ p ∈ Ab.cas, gext I p.1 (ind p.2)) ∧ ∀ p ∈ Ab.ras, I.role p.1 (ind p.2.1) (ind p.2.2)

/-- A TBox semantics: which interpretations are models. -/
abbrev TSem (Con Rol : Type) := (D : Type) → DI Con Rol D → Prop

def TEntails (M : TSem Con Rol) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), M D I → ∀ d, I.conc A d → I.conc B d

def TUnsat (M : TSem Con Rol) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), M D I → ∀ d, ¬ I.conc A d

/-- Entailment with the ABox. -/
def KEntails (M : TSem Con Rol) (Ab : ABoxS Con Rol Ec Er Ind) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI (Con ⊕ Ec) (Rol ⊕ Er) D) (ind : Ind → D), M D (resI I) → AHolds I ind Ab →
    ∀ d, I.conc (.inl A) d → I.conc (.inl B) d

def KUnsat (M : TSem Con Rol) (Ab : ABoxS Con Rol Ec Er Ind) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI (Con ⊕ Ec) (Rol ⊕ Er) D) (ind : Ind → D), M D (resI I) → AHolds I ind Ab →
    ∀ d, ¬ I.conc (.inl A) d

def KConsistent (M : TSem Con Rol) (Ab : ABoxS Con Rol Ec Er Ind) : Prop :=
  ∃ (D : Type) (I : DI (Con ⊕ Ec) (Rol ⊕ Er) D) (ind : Ind → D), Nonempty D ∧
    M D (resI I) ∧ AHolds I ind Ab

/-! ## Disjoint unions -/

section Sum

variable {C R : Type}

def dsum {D1 D2 : Type} (I1 : DI C R D1) (I2 : DI C R D2) : DI C R (D1 ⊕ D2) where
  conc a x := match x with
    | .inl d => I1.conc a d
    | .inr e => I2.conc a e
  role r x y := match x, y with
    | .inl d, .inl d' => I1.role r d d'
    | .inr e, .inr e' => I2.role r e e'
    | _, _ => False

variable {D1 D2 : Type} (I1 : DI C R D1) (I2 : DI C R D2)

theorem evalR_ll (Q : DR R) (d d' : D1) :
    evalR (dsum I1 I2) Q (.inl d) (.inl d') ↔ evalR I1 Q d d' := by
  cases Q <;> exact Iff.rfl

theorem evalR_rr (Q : DR R) (e e' : D2) :
    evalR (dsum I1 I2) Q (.inr e) (.inr e') ↔ evalR I2 Q e e' := by
  cases Q <;> exact Iff.rfl

theorem evalR_lr (Q : DR R) (d : D1) (e : D2) : ¬ evalR (dsum I1 I2) Q (.inl d) (.inr e) := by
  cases Q <;> exact id

theorem evalR_rl (Q : DR R) (d : D1) (e : D2) : ¬ evalR (dsum I1 I2) Q (.inr e) (.inl d) := by
  cases Q <;> exact id

theorem gext_dsum (c : GC C R) :
    (∀ d, gext (dsum I1 I2) c (.inl d) ↔ gext I1 c d) ∧
      ∀ e, gext (dsum I1 I2) c (.inr e) ↔ gext I2 c e := by
  induction c with
  | top => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | bot => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | atom a => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | not c ih => exact ⟨fun d => not_congr (ih.1 d), fun e => not_congr (ih.2 e)⟩
  | and c e ih1 ih2 =>
    exact ⟨fun d => and_congr (ih1.1 d) (ih2.1 d), fun d => and_congr (ih1.2 d) (ih2.2 d)⟩
  | or c e ih1 ih2 =>
    exact ⟨fun d => or_congr (ih1.1 d) (ih2.1 d), fun d => or_congr (ih1.2 d) (ih2.2 d)⟩
  | ex Q c ih =>
    refine ⟨fun d => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, hc⟩
      cases y with
      | inl d' => exact ⟨d', (evalR_ll I1 I2 Q d d').1 hy, (ih.1 d').1 hc⟩
      | inr e' => exact absurd hy (evalR_lr I1 I2 Q d e')
    · rintro ⟨d', hy, hc⟩
      exact ⟨.inl d', (evalR_ll I1 I2 Q d d').2 hy, (ih.1 d').2 hc⟩
    · rintro ⟨y, hy, hc⟩
      cases y with
      | inl d' => exact absurd hy (evalR_rl I1 I2 Q d' e)
      | inr e' => exact ⟨e', (evalR_rr I1 I2 Q e e').1 hy, (ih.2 e').1 hc⟩
    · rintro ⟨e', hy, hc⟩
      exact ⟨.inr e', (evalR_rr I1 I2 Q e e').2 hy, (ih.2 e').2 hc⟩
  | all Q c ih =>
    refine ⟨fun d => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
    · intro h d' hy
      exact (ih.1 d').1 (h (.inl d') ((evalR_ll I1 I2 Q d d').2 hy))
    · intro h y hy
      cases y with
      | inl d' => exact (ih.1 d').2 (h d' ((evalR_ll I1 I2 Q d d').1 hy))
      | inr e' => exact absurd hy (evalR_lr I1 I2 Q d e')
    · intro h e' hy
      exact (ih.2 e').1 (h (.inr e') ((evalR_rr I1 I2 Q e e').2 hy))
    · intro h y hy
      cases y with
      | inl d' => exact absurd hy (evalR_rl I1 I2 Q d' e)
      | inr e' => exact (ih.2 e').2 (h e' ((evalR_rr I1 I2 Q e e').1 hy))

theorem gext_dsum_l (c : GC C R) (d : D1) : gext (dsum I1 I2) c (.inl d) ↔ gext I1 c d :=
  (gext_dsum I1 I2 c).1 d

theorem gext_dsum_r (c : GC C R) (e : D2) : gext (dsum I1 I2) c (.inr e) ↔ gext I2 c e :=
  (gext_dsum I1 I2 c).2 e

variable {I1 I2}

theorem dmodel_dsum {S : List (GAx C R)} (h1 : DModel I1 S) (h2 : DModel I2 S) :
    DModel (dsum I1 I2) S := by
  intro ax hax
  have h1 := h1 ax hax
  have h2 := h2 ax hax
  cases ax with
  | sub c e =>
    intro y hy
    cases y with
    | inl d => exact (gext_dsum_l I1 I2 e d).2 (h1 d ((gext_dsum_l I1 I2 c d).1 hy))
    | inr d => exact (gext_dsum_r I1 I2 e d).2 (h2 d ((gext_dsum_r I1 I2 c d).1 hy))
  | rsub Q T =>
    intro y y' hy
    cases y with
    | inl d =>
      cases y' with
      | inl d' => exact (evalR_ll I1 I2 T d d').2 (h1 d d' ((evalR_ll I1 I2 Q d d').1 hy))
      | inr e' => exact absurd hy (evalR_lr I1 I2 Q d e')
    | inr e =>
      cases y' with
      | inl d' => exact absurd hy (evalR_rl I1 I2 Q d' e)
      | inr e' => exact (evalR_rr I1 I2 T e e').2 (h2 e e' ((evalR_rr I1 I2 Q e e').1 hy))

theorem func_dsum {Q : DR R} (h1 : Func I1 Q) (h2 : Func I2 Q) : Func (dsum I1 I2) Q := by
  intro y a b ha hb
  cases y with
  | inl d =>
    cases a with
    | inr e => exact absurd ha (evalR_lr I1 I2 Q d e)
    | inl a =>
      cases b with
      | inr e => exact absurd hb (evalR_lr I1 I2 Q d e)
      | inl b => exact congrArg Sum.inl (h1 d a b ((evalR_ll I1 I2 Q d a).1 ha) ((evalR_ll I1 I2 Q d b).1 hb))
  | inr d =>
    cases a with
    | inl e => exact absurd ha (evalR_rl I1 I2 Q e d)
    | inr a =>
      cases b with
      | inl e => exact absurd hb (evalR_rl I1 I2 Q e d)
      | inr b => exact congrArg Sum.inr (h2 d a b ((evalR_rr I1 I2 Q d a).1 ha) ((evalR_rr I1 I2 Q d b).1 hb))

theorem trans_dsum {T : R} (h1 : TransR I1 T) (h2 : TransR I2 T) : TransR (dsum I1 I2) T := by
  intro a b c hab hbc
  cases a <;> cases b <;> cases c <;> first
    | exact h1 _ _ _ hab hbc
    | exact h2 _ _ _ hab hbc
    | exact absurd hab id
    | exact absurd hbc id

theorem chain_dsum {Ch : List (R × R × R)} (h1 : ChainR I1 Ch) (h2 : ChainR I2 Ch) :
    ChainR (dsum I1 I2) Ch := by
  intro c hc a b e hab hbe
  cases a <;> cases b <;> cases e <;> first
    | exact h1 c hc _ _ _ hab hbe
    | exact h2 c hc _ _ _ hab hbe
    | exact absurd hab id
    | exact absurd hbe id

theorem qfunc_dsum {q : GC C R × DR R × GC C R} (h1 : QFunc I1 q) (h2 : QFunc I2 q) :
    QFunc (dsum I1 I2) q := by
  intro y a b hg ha hb hca hcb
  cases y with
  | inl d =>
    cases a with
    | inr e => exact absurd ha (evalR_lr I1 I2 _ d e)
    | inl a =>
      cases b with
      | inr e => exact absurd hb (evalR_lr I1 I2 _ d e)
      | inl b =>
        exact congrArg Sum.inl (h1 d a b ((gext_dsum_l I1 I2 _ d).1 hg) ((evalR_ll I1 I2 _ d a).1 ha)
          ((evalR_ll I1 I2 _ d b).1 hb) ((gext_dsum_l I1 I2 _ a).1 hca) ((gext_dsum_l I1 I2 _ b).1 hcb))
  | inr d =>
    cases a with
    | inl e => exact absurd ha (evalR_rl I1 I2 _ e d)
    | inr a =>
      cases b with
      | inl e => exact absurd hb (evalR_rl I1 I2 _ e d)
      | inr b =>
        exact congrArg Sum.inr (h2 d a b ((gext_dsum_r I1 I2 _ d).1 hg) ((evalR_rr I1 I2 _ d a).1 ha)
          ((evalR_rr I1 I2 _ d b).1 hb) ((gext_dsum_r I1 I2 _ a).1 hca) ((gext_dsum_r I1 I2 _ b).1 hcb))

end Sum

/-- A TBox semantics closed under disjoint unions. -/
def SumClosed (M : TSem Con Rol) : Prop :=
  ∀ (D1 D2 : Type) (I1 : DI Con Rol D1) (I2 : DI Con Rol D2), M D1 I1 → M D2 I2 → M _ (dsum I1 I2)

theorem sumClosed_D (S : List (GAx Con Rol)) : SumClosed (fun _ I => DModel I S) :=
  fun _ _ _ _ h1 h2 => dmodel_dsum h1 h2

theorem sumClosed_T (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) :
    SumClosed (fun _ I => DModelT I S Fs Ts) := fun _ _ _ _ h1 h2 =>
  ⟨dmodel_dsum h1.1 h2.1, fun R hR => func_dsum (h1.2.1 R hR) (h2.2.1 R hR),
    fun T hT => trans_dsum (h1.2.2 T hT) (h2.2.2 T hT)⟩

theorem sumClosed_Q (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) :
    SumClosed (fun _ I => DModelQ I S Fs Ts Lq) := fun D1 D2 I1 I2 h1 h2 =>
  ⟨sumClosed_T S Fs Ts D1 D2 I1 I2 h1.1 h2.1, fun q hq => qfunc_dsum (h1.2 q hq) (h2.2 q hq)⟩

theorem sumClosed_R (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) :
    SumClosed (fun _ I => DModelR I S Fs Ts Ch) := fun D1 D2 I1 I2 h1 h2 =>
  ⟨sumClosed_T S Fs Ts D1 D2 I1 I2 h1.1 h2.1, chain_dsum h1.2 h2.2⟩

/-! ## The ABox changes no named subsumption of a consistent knowledge base -/

/-- A source interpretation extended to the extra names (all empty). -/
def ext0 {D : Type} (I : DI Con Rol D) : DI (Con ⊕ Ec) (Rol ⊕ Er) D :=
  ⟨Sum.elim I.conc (fun _ _ => False), Sum.elim I.role (fun _ _ _ => False)⟩

/-- The knowledge-base countermodel: the disjoint union of a TBox model and a
model of the knowledge base, with the individuals on the right. -/
theorem union_model {M : TSem Con Rol} (hM : SumClosed M) {D1 D2 : Type} {I1 : DI Con Rol D1}
    {I2 : DI (Con ⊕ Ec) (Rol ⊕ Er) D2} {ind : Ind → D2} {Ab : ABoxS Con Rol Ec Er Ind}
    (h1 : M D1 I1) (h2 : M D2 (resI I2)) (hab : AHolds I2 ind Ab) :
    M _ (resI (dsum (ext0 I1) I2)) ∧ AHolds (dsum (ext0 I1) I2) (fun i => .inr (ind i)) Ab := by
  refine ⟨hM D1 D2 I1 (resI I2) h1 h2, fun p hp => ?_, fun p hp => hab.2 p hp⟩
  exact (gext_dsum_r (ext0 I1) I2 p.1 (ind p.2)).2 (hab.1 p hp)

theorem lift_entails {M : TSem Con Rol} (hM : SumClosed M) {Ab : ABoxS Con Rol Ec Er Ind}
    (hc : KConsistent M Ab) (A B : Con) : TEntails M A B ↔ KEntails M Ab A B := by
  constructor
  · intro h D I ind hI _ d hA
    exact h D (resI I) hI d hA
  · intro h D1 I1 h1 d hA
    obtain ⟨D2, I2, ind, -, h2, hab⟩ := hc
    obtain ⟨hm, ha⟩ := union_model (Ec := Ec) (Er := Er) hM h1 h2 hab
    exact h _ _ _ hm ha (.inl d) hA

theorem lift_unsat {M : TSem Con Rol} (hM : SumClosed M) {Ab : ABoxS Con Rol Ec Er Ind}
    (hc : KConsistent M Ab) (A : Con) : TUnsat M A ↔ KUnsat M Ab A := by
  constructor
  · intro h D I ind hI _ d hA
    exact h D (resI I) hI d hA
  · intro h D1 I1 h1 d hA
    obtain ⟨D2, I2, ind, -, h2, hab⟩ := hc
    obtain ⟨hm, ha⟩ := union_model (Ec := Ec) (Er := Er) hM h1 h2 hab
    exact h _ _ _ hm ha (.inl d) hA

/-! ## The consistency witness: positive sources -/

/-- Concepts without negation and `⊥`. -/
def posC {C R : Type} : GC C R → Bool
  | .top => true
  | .bot => false
  | .atom _ => true
  | .not _ => false
  | .and c e => posC c && posC e
  | .or c e => posC c || posC e
  | .ex _ c => posC c
  | .all _ c => posC c

def posAx {C R : Type} : GAx C R → Bool
  | .sub _ e => posC e
  | .rsub _ _ => true

/-- The witness check: every right side and every asserted concept is positive. -/
def posAB (S : List (GAx Con Rol)) (Ab : ABoxS Con Rol Ec Er Ind) : Bool :=
  S.all posAx && Ab.cas.all (fun p => posC p.1)

/-- The one-point interpretation where every name and every role is true. -/
def full (C R : Type) : DI C R Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem evalR_full {C R : Type} (Q : DR R) : evalR (full C R) Q () () := by
  cases Q <;> trivial

theorem gext_full {C R : Type} : ∀ c : GC C R, posC c = true → gext (full C R) c ()
  | .top, _ => trivial
  | .atom _, _ => trivial
  | .and c e, h => by
    simp only [posC, Bool.and_eq_true] at h
    exact ⟨gext_full c h.1, gext_full e h.2⟩
  | .or c e, h => by
    simp only [posC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (gext_full c h)
    · exact Or.inr (gext_full e h)
  | .ex Q c, h => ⟨(), evalR_full Q, gext_full c h⟩
  | .all _ c, h => fun _ _ => gext_full c h

theorem full_model {S : List (GAx Con Rol)} (h : S.all posAx = true) : DModel (full Con Rol) S := by
  intro ax hax
  have hp := List.all_eq_true.1 h ax hax
  cases ax with
  | sub c e => exact fun _ _ => gext_full e hp
  | rsub Q T => exact fun _ _ _ => evalR_full T

theorem full_modelT {S : List (GAx Con Rol)} (h : S.all posAx = true) (Fs : List (DR Rol))
    (Ts : List Rol) : DModelT (full Con Rol) S Fs Ts :=
  ⟨full_model h, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => trivial⟩

theorem full_modelQ {S : List (GAx Con Rol)} (h : S.all posAx = true) (Fs : List (DR Rol))
    (Ts : List Rol) (Lq : List (GC Con Rol × DR Rol × GC Con Rol)) :
    DModelQ (full Con Rol) S Fs Ts Lq :=
  ⟨full_modelT h Fs Ts, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem full_modelR {S : List (GAx Con Rol)} (h : S.all posAx = true) (Fs : List (DR Rol))
    (Ts : List Rol) (Ch : List (Rol × Rol × Rol)) : DModelR (full Con Rol) S Fs Ts Ch :=
  ⟨full_modelT h Fs Ts, fun _ _ _ _ _ _ _ => trivial⟩

/-- The one-point model satisfies a positive ABox. -/
theorem full_aholds {Ab : ABoxS Con Rol Ec Er Ind} (h : Ab.cas.all (fun p => posC p.1) = true) :
    AHolds (full (Con ⊕ Ec) (Rol ⊕ Er)) (fun _ => ()) Ab :=
  ⟨fun p hp => gext_full p.1 (List.all_eq_true.1 h p hp), fun _ _ => trivial⟩

/-- **The witness**: a TBox semantics that the one-point model satisfies has a
model of the knowledge base. -/
theorem pos_consistent {M : TSem Con Rol} {Ab : ABoxS Con Rol Ec Er Ind}
    (hM : M Unit (full Con Rol)) (h : Ab.cas.all (fun p => posC p.1) = true) : KConsistent M Ab :=
  ⟨Unit, full (Con ⊕ Ec) (Rol ⊕ Er), fun _ => (), ⟨()⟩, hM, full_aholds h⟩

theorem posAB_split {S : List (GAx Con Rol)} {Ab : ABoxS Con Rol Ec Er Ind} (h : posAB S Ab = true) :
    S.all posAx = true ∧ Ab.cas.all (fun p => posC p.1) = true := by
  simpa [posAB] using h

/-! ## A second witness: class assertions of names, no role assertions -/

theorem sat_of_not_unsat {M : TSem Con Rol} {A : Con} (h : ¬ TUnsat M A) :
    ∃ (D : Type) (I : DI Con Rol D), M D I ∧ ∃ d, I.conc A d := by
  by_contra hn
  exact h (fun D I hI d hA => hn ⟨D, I, hI, d, hA⟩)

/-- Models of the TBox with one element per listed individual in its picked name. -/
theorem pick_models {M : TSem Con Rol} (hM : SumClosed M) (pick : Ind → Con) :
    ∀ L : List Ind, L ≠ [] → (∀ i ∈ L, ¬ TUnsat M (pick i)) →
      ∃ (D : Type) (I : DI Con Rol D) (ind : Ind → D), Nonempty D ∧ M D I ∧
        ∀ i ∈ L, I.conc (pick i) (ind i)
  | [], h, _ => absurd rfl h
  | i :: L, _, hs => by
    classical
    obtain ⟨D2, I2, h2, d2, hd2⟩ := sat_of_not_unsat (hs i List.mem_cons_self)
    by_cases hL : L = []
    · subst hL
      exact ⟨D2, I2, fun _ => d2, ⟨d2⟩, h2, fun j hj => by
        rw [List.mem_singleton] at hj; subst hj; exact hd2⟩
    · obtain ⟨D1, I1, ind1, ⟨d1⟩, h1, hc1⟩ :=
        pick_models hM pick L hL (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      refine ⟨D1 ⊕ D2, dsum I1 I2, fun j => if j = i then .inr d2 else .inl (ind1 j), ⟨.inl d1⟩,
        hM D1 D2 I1 I2 h1 h2, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [if_true]; exact hd2
      · simp only [hji, if_false]
        exact hc1 j ((List.mem_cons.1 hj).resolve_left hji)

/-- **Atomic ABoxes**: with class assertions of names only and no role
assertion, the knowledge base is consistent when every individual has a
picked name that the TBox does not make unsatisfiable and that is below every
source name asserted of it (extra names are free). -/
theorem atomic_consistent {M : TSem Con Rol} (hM : SumClosed M) {Ab : ABoxS Con Rol Ec Er Ind}
    (hras : Ab.ras = []) (hat : ∀ p ∈ Ab.cas, ∃ a, p.1 = .atom a) (hne : Ab.cas ≠ [])
    (pick : Ind → Con) (hsat : ∀ p ∈ Ab.cas, ¬ TUnsat M (pick p.2))
    (hsub : ∀ p ∈ Ab.cas, ∀ A, p.1 = .atom (.inl A) → TEntails M (pick p.2) A) :
    KConsistent M Ab := by
  obtain ⟨D, I, ind, hD, hI, hc⟩ := pick_models hM pick (Ab.cas.map (·.2))
    (by simpa using hne) (fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi; exact hsat p hp)
  refine ⟨D, ⟨Sum.elim I.conc (fun _ _ => True), Sum.elim I.role (fun _ _ _ => False)⟩, ind, hD,
    hI, fun p hp => ?_, fun p hp => by rw [hras] at hp; cases hp⟩
  obtain ⟨a, ha⟩ := hat p hp
  rw [ha]
  cases a with
  | inl A =>
    exact hsub p hp A ha D I hI (ind p.2) (hc p.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
  | inr e => trivial

/-! ## Readouts with the ABox -/

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section R
variable (x : FInR F Con Rol) (Ab : ABoxS Con Rol Ec Er Ind)

/-- The readouts from any consistency witness (`pos_consistent`, `atomic_consistent`). -/
theorem front_entailsAR' (h : frontOKR x = true) (hc : KConsistent (fun _ I => DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) Ab)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ KEntails (fun _ I => DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) Ab A B :=
  (front_entailsR h hA hB).trans (lift_entails (sumClosed_R _ _ _ _) hc A B)

theorem front_unsatAR' (h : frontOKR x = true) (hc : KConsistent (fun _ I => DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) Ab)
    {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ KUnsat (fun _ I => DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) Ab A :=
  (front_unsatR h hA).trans (lift_unsat (sumClosed_R _ _ _ _) hc A)

/-- The source semantics of `FrontCheckR`. -/
abbrev MR : TSem Con Rol := fun _ I => DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch

theorem consistentA_R (hp : posAB x.t.fi.S.toList Ab = true) : KConsistent (MR x) Ab :=
  pos_consistent (full_modelR (posAB_split hp).1 _ _ _) (posAB_split hp).2

/-- **Named subsumption agrees between the clauses and the source with its
ABox** (`FrontCheckR` semantics). -/
theorem front_entailsAR (h : frontOKR x = true) (hp : posAB x.t.fi.S.toList Ab = true)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ KEntails (MR x) Ab A B :=
  (front_entailsR h hA hB).trans (lift_entails (sumClosed_R _ _ _ _) (consistentA_R x Ab hp) A B)

theorem front_unsatAR (h : frontOKR x = true) (hp : posAB x.t.fi.S.toList Ab = true)
    {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ KUnsat (MR x) Ab A :=
  (front_unsatR h hA).trans (lift_unsat (sumClosed_R _ _ _ _) (consistentA_R x Ab hp) A)

theorem front_consistentAR (h : frontOKR x = true) (hp : posAB x.t.fi.S.toList Ab = true) :
    ConsistentE x.t.OE ∧ KConsistent (MR x) Ab :=
  ⟨(front_consistentR h).2 ⟨Unit, full Con Rol, ⟨()⟩, full_modelR (posAB_split hp).1 _ _ _⟩,
    consistentA_R x Ab hp⟩

end R

section Q
variable (x : FInQ F Con Rol) (Ab : ABoxS Con Rol Ec Er Ind)

theorem front_entailsAQ' (h : frontOKQ x = true) (hc : KConsistent (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) Ab)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ KEntails (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) Ab A B :=
  (front_entailsQ h hA hB).trans (lift_entails (sumClosed_Q _ _ _ _) hc A B)

theorem front_unsatAQ' (h : frontOKQ x = true) (hc : KConsistent (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) Ab)
    {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ KUnsat (fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq) Ab A :=
  (front_unsatQ h hA).trans (lift_unsat (sumClosed_Q _ _ _ _) hc A)

abbrev MQ : TSem Con Rol := fun _ I => DModelQ I x.t.fi.S.toList x.t.Fs x.t.Ts x.Lq

theorem consistentA_Q (hp : posAB x.t.fi.S.toList Ab = true) : KConsistent (MQ x) Ab :=
  pos_consistent (full_modelQ (posAB_split hp).1 _ _ _) (posAB_split hp).2

theorem front_entailsAQ (h : frontOKQ x = true) (hp : posAB x.t.fi.S.toList Ab = true)
    {A B : Con} (hA : x.t.fi.psi A = none) (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ KEntails (MQ x) Ab A B :=
  (front_entailsQ h hA hB).trans (lift_entails (sumClosed_Q _ _ _ _) (consistentA_Q x Ab hp) A B)

theorem front_unsatAQ (h : frontOKQ x = true) (hp : posAB x.t.fi.S.toList Ab = true)
    {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ KUnsat (MQ x) Ab A :=
  (front_unsatQ h hA).trans (lift_unsat (sumClosed_Q _ _ _ _) (consistentA_Q x Ab hp) A)

theorem front_consistentAQ (h : frontOKQ x = true) (hp : posAB x.t.fi.S.toList Ab = true) :
    ConsistentE x.t.OE ∧ KConsistent (MQ x) Ab :=
  ⟨(front_consistentQ h).2 ⟨Unit, full Con Rol, ⟨()⟩, full_modelQ (posAB_split hp).1 _ _ _⟩,
    consistentA_Q x Ab hp⟩

end Q

section T
variable (x : FInT F Con Rol) (Ab : ABoxS Con Rol Ec Er Ind)

theorem front_entailsAT' (h : frontOKT x = true) (hc : KConsistent (fun _ I => DModelT I x.fi.S.toList x.Fs x.Ts) Ab)
    {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none) :
    EntailsE x.OE A B ↔ KEntails (fun _ I => DModelT I x.fi.S.toList x.Fs x.Ts) Ab A B :=
  (front_entailsT h hA hB).trans (lift_entails (sumClosed_T _ _ _) hc A B)

theorem front_unsatAT' (h : frontOKT x = true) (hc : KConsistent (fun _ I => DModelT I x.fi.S.toList x.Fs x.Ts) Ab)
    {A : Con} (hA : x.fi.psi A = none) :
    UnsatE x.OE A ↔ KUnsat (fun _ I => DModelT I x.fi.S.toList x.Fs x.Ts) Ab A :=
  (front_unsatT h hA).trans (lift_unsat (sumClosed_T _ _ _) hc A)

abbrev MT : TSem Con Rol := fun _ I => DModelT I x.fi.S.toList x.Fs x.Ts

theorem consistentA_T (hp : posAB x.fi.S.toList Ab = true) : KConsistent (MT x) Ab :=
  pos_consistent (full_modelT (posAB_split hp).1 _ _) (posAB_split hp).2

theorem front_entailsAT (h : frontOKT x = true) (hp : posAB x.fi.S.toList Ab = true)
    {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none) :
    EntailsE x.OE A B ↔ KEntails (MT x) Ab A B :=
  (front_entailsT h hA hB).trans (lift_entails (sumClosed_T _ _ _) (consistentA_T x Ab hp) A B)

theorem front_unsatAT (h : frontOKT x = true) (hp : posAB x.fi.S.toList Ab = true)
    {A : Con} (hA : x.fi.psi A = none) :
    UnsatE x.OE A ↔ KUnsat (MT x) Ab A :=
  (front_unsatT h hA).trans (lift_unsat (sumClosed_T _ _ _) (consistentA_T x Ab hp) A)

theorem front_consistentAT (h : frontOKT x = true) (hp : posAB x.fi.S.toList Ab = true) :
    ConsistentE x.OE ∧ KConsistent (MT x) Ab :=
  ⟨(front_consistentT h).2 ⟨Unit, full Con Rol, ⟨()⟩, full_modelT (posAB_split hp).1 _ _⟩,
    consistentA_T x Ab hp⟩

end T

section D
variable (fi : FIn F Con Rol) (Ab : ABoxS Con Rol Ec Er Ind)

theorem front_entailsAD' (h : frontOK fi = true) (hc : KConsistent (fun _ I => DModel I fi.S.toList) Ab)
    {A B : Con} (hA : fi.psi A = none) (hB : fi.psi B = none) :
    Entails fi.O.toList A B ↔ KEntails (fun _ I => DModel I fi.S.toList) Ab A B :=
  (front_entails fi h hA hB).trans (lift_entails (sumClosed_D _) hc A B)

theorem front_unsatAD' (h : frontOK fi = true) (hc : KConsistent (fun _ I => DModel I fi.S.toList) Ab)
    {A : Con} (hA : fi.psi A = none) :
    Unsat fi.O.toList A ↔ KUnsat (fun _ I => DModel I fi.S.toList) Ab A :=
  (front_unsat fi h hA).trans (lift_unsat (sumClosed_D _) hc A)

abbrev MD : TSem Con Rol := fun _ I => DModel I fi.S.toList

theorem consistentA_D (hp : posAB fi.S.toList Ab = true) : KConsistent (MD fi) Ab :=
  pos_consistent (full_model (posAB_split hp).1) (posAB_split hp).2

theorem front_entailsAD (h : frontOK fi = true) (hp : posAB fi.S.toList Ab = true)
    {A B : Con} (hA : fi.psi A = none) (hB : fi.psi B = none) :
    Entails fi.O.toList A B ↔ KEntails (MD fi) Ab A B :=
  (front_entails fi h hA hB).trans (lift_entails (sumClosed_D _) (consistentA_D fi Ab hp) A B)

theorem front_unsatAD (h : frontOK fi = true) (hp : posAB fi.S.toList Ab = true)
    {A : Con} (hA : fi.psi A = none) :
    Unsat fi.O.toList A ↔ KUnsat (MD fi) Ab A :=
  (front_unsat fi h hA).trans (lift_unsat (sumClosed_D _) (consistentA_D fi Ab hp) A)

theorem front_consistentAD (h : frontOK fi = true) (hp : posAB fi.S.toList Ab = true) :
    Consistent fi.O.toList ∧ KConsistent (MD fi) Ab :=
  ⟨(front_consistent fi h).2 ⟨Unit, full Con Rol, ⟨()⟩, full_model (posAB_split hp).1⟩,
    consistentA_D fi Ab hp⟩

end D

end ContextCalculus.CBAlg.FrontCheck
