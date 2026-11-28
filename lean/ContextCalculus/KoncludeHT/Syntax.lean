import Mathlib.Data.Finset.Basic

/-!
# Konclude-port hypertableau: concepts, roles, terminologies, semantics

This is the syntax layer of the Lean model of the hypertableau algorithm in
`engine/src/konclude_ht/` (KM's function-by-function port of Konclude).

## Correspondence with the port

* `Concept` mirrors the operator codes of `konclude_ht::model::op`
  (`CCTOP`, `CCBOTTOM`, `CCATOM`/named class, `CCAND`, `CCOR`, `CCSOME`,
  `CCALL`).  The port's n-ary `CCAND`/`CCOR` operand lists correspond to
  right-nested binary `and`/`or` (same semantics; the n-ary rule application
  is a sequence of binary ones).
* `SC` mirrors Konclude's concept descriptor: a concept together with a
  negation flag (`CConceptDescriptor::isNegated`).  Konclude never builds NNF:
  it dispatches every rule on the pair (operator code, negation), and so does
  the model (a negated `and` is processed by the OR rule, a negated `all` by
  the SOME rule, ...).
* `Role` mirrors `CRole` together with the inverse link: a role name index
  plus an inverse flag.
* `LRule` mirrors the absorbed terminology: Konclude's lazy unfolding lists
  (`CCSUB` unfoldings of a named class), binary-absorption implication
  triggers (`CCIMPL`/`CCIMPLTRIG`), negative unfoldings and the global
  `TOP` unfolding of non-absorbable GCIs are all *local rules*: when every
  trigger descriptor is in a node label, add the consequent.
* `DomainRule` mirrors the domain/range concepts that the port stores on a
  role and adds when a role link is installed ("domain/range at link
  install").
* `RIA` mirrors the told role hierarchy (super-role lists of `CRole`).
-/

namespace ContextCalculus.KoncludeHT

/-- A role: a role name index and an inverse flag. -/
structure Role where
  name : Nat
  inv : Bool
deriving DecidableEq, Repr

def Role.inverse (r : Role) : Role := ⟨r.name, !r.inv⟩

@[simp] theorem Role.inverse_inverse (r : Role) : r.inverse.inverse = r := by
  cases r; simp [Role.inverse]

@[simp] theorem Role.inverse_name (r : Role) : r.inverse.name = r.name := rfl
@[simp] theorem Role.inverse_inv (r : Role) : r.inverse.inv = !r.inv := rfl

/-- Konclude concept operators of the ALCHI core. -/
inductive Concept where
  | top
  | bottom
  | atom (a : Nat)
  /-- A negated operand link (Konclude's operand negation flag, `CCNOT`). -/
  | not (c : Concept)
  | and (c d : Concept)
  | or (c d : Concept)
  | some (r : Role) (c : Concept)
  | all (r : Role) (c : Concept)
deriving DecidableEq, Repr

/-- A concept descriptor: concept plus Konclude's negation flag. -/
structure SC where
  c : Concept
  neg : Bool
deriving DecidableEq, Repr

def SC.pos (c : Concept) : SC := ⟨c, false⟩
def SC.ng (c : Concept) : SC := ⟨c, true⟩

/-- A told role inclusion `sub ⊑ sup`. -/
structure RIA where
  sub : Role
  sup : Role
deriving DecidableEq, Repr

/-- A general concept inclusion of the source TBox. -/
structure GCI where
  lhs : Concept
  rhs : Concept
deriving DecidableEq, Repr

/-- A source TBox (the input the bridge's terminology builder reads). -/
structure TBox where
  gcis : List GCI
  rias : List RIA
  /-- Names of transitive roles. -/
  trans : List Nat := []

/-- An absorbed local rule: if every trigger is in a node label, add `cons`. -/
structure LRule where
  trig : List SC
  cons : SC
deriving DecidableEq, Repr

/-- A role-domain rule: a node with an `role`-neighbour gets `cons`. -/
structure DomainRule where
  role : Role
  cons : SC
deriving DecidableEq, Repr

/-- The preprocessed (absorbed) Konclude terminology the completion
algorithm runs on. -/
structure Terminology where
  rules : List LRule
  domains : List DomainRule
  rias : List RIA
  /-- Names of transitive roles. -/
  trans : List Nat := []

/-! ## Semantics -/

structure Interp (D : Type) where
  atom : Nat → D → Prop
  role : Nat → D → D → Prop

namespace Interp

variable {D : Type} (I : Interp D)

def rel (r : Role) (x y : D) : Prop :=
  if r.inv then I.role r.name y x else I.role r.name x y

theorem rel_inverse (r : Role) (x y : D) : I.rel r.inverse x y ↔ I.rel r y x := by
  cases r with
  | mk n b => cases b <;> simp [rel, Role.inverse]

def sat : Concept → D → Prop
  | .top, _ => True
  | .bottom, _ => False
  | .atom a, x => I.atom a x
  | .not c, x => ¬ sat c x
  | .and c d, x => sat c x ∧ sat d x
  | .or c d, x => sat c x ∨ sat d x
  | .some r c, x => ∃ y, I.rel r x y ∧ sat c y
  | .all r c, x => ∀ y, I.rel r x y → sat c y

def satSC (s : SC) (x : D) : Prop :=
  if s.neg then ¬ I.sat s.c x else I.sat s.c x

@[simp] theorem satSC_pos (c : Concept) (x : D) : I.satSC ⟨c, false⟩ x ↔ I.sat c x := by
  simp [satSC]
@[simp] theorem satSC_neg (c : Concept) (x : D) : I.satSC ⟨c, true⟩ x ↔ ¬ I.sat c x := by
  simp [satSC]

def modelsRIA (a : RIA) : Prop := ∀ x y, I.rel a.sub x y → I.rel a.sup x y

/-- The role name `n` is interpreted transitively. -/
def TransRole (n : Nat) : Prop := ∀ x y z, I.role n x y → I.role n y z → I.role n x z

theorem rel_trans {r : Role} (h : I.TransRole r.name) {x y z : D} (h1 : I.rel r x y)
    (h2 : I.rel r y z) : I.rel r x z := by
  rcases r with ⟨n, b⟩
  cases b
  · simp only [rel] at h1 h2 ⊢; exact h _ _ _ h1 h2
  · simp only [rel, if_true] at h1 h2 ⊢; exact h _ _ _ h2 h1

def modelsTBox (O : TBox) : Prop :=
  (∀ g ∈ O.gcis, ∀ x, I.sat g.lhs x → I.sat g.rhs x) ∧ (∀ a ∈ O.rias, I.modelsRIA a) ∧
    (∀ n ∈ O.trans, I.TransRole n)

def modelsRule (r : LRule) : Prop :=
  ∀ x, (∀ t ∈ r.trig, I.satSC t x) → I.satSC r.cons x

def modelsDomain (d : DomainRule) : Prop :=
  ∀ x y, I.rel d.role x y → I.satSC d.cons x

def modelsTerm (T : Terminology) : Prop :=
  (∀ r ∈ T.rules, I.modelsRule r) ∧ (∀ d ∈ T.domains, I.modelsDomain d) ∧
    (∀ a ∈ T.rias, I.modelsRIA a) ∧ (∀ n ∈ T.trans, I.TransRole n)

/-- A rule whose triggers are all positive named classes.  Only these rules
are needed for model construction: in the canonical model a positive named
class holds exactly where it is in the label, so such a rule is satisfied as
soon as it is saturated.  Other rules (negative unfoldings, structural
triggers) are sound shortcuts. -/
def _root_.ContextCalculus.KoncludeHT.LRule.PosTrig (r : LRule) : Prop :=
  ∀ t ∈ r.trig, ∃ a, t = ⟨.atom a, false⟩

def modelsPosTerm (T : Terminology) : Prop :=
  (∀ r ∈ T.rules, r.PosTrig → I.modelsRule r) ∧ (∀ d ∈ T.domains, I.modelsDomain d) ∧
    (∀ a ∈ T.rias, I.modelsRIA a) ∧ (∀ n ∈ T.trans, I.TransRole n)

end Interp

/-- The preprocessing contract between a source TBox `O` and the absorbed
terminology `T`: every model of `O` satisfies every rule of `T` (soundness of
absorption), and the positively triggered rules, the domain rules and the
role hierarchy of `T` already axiomatise `O` (completeness of absorption). -/
structure Faithful (T : Terminology) (O : TBox) : Prop where
  sound : ∀ (D : Type) (I : Interp D), I.modelsTBox O → I.modelsTerm T
  complete : ∀ (D : Type) (I : Interp D), I.modelsPosTerm T → I.modelsTBox O

/-! ## Entailment -/

def Satisfiable (O : TBox) (c : Concept) : Prop :=
  ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, I.sat c x

def SatisfiableSC (O : TBox) (s : List SC) : Prop :=
  ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ s, I.satSC t x

def EntailsSub (O : TBox) (c d : Concept) : Prop :=
  ∀ (D : Type) (I : Interp D), I.modelsTBox O → ∀ x, I.sat c x → I.sat d x

def Consistent (O : TBox) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (I : Interp D), I.modelsTBox O

/-! ## Role hierarchy -/

/-- Reflexive-transitive closure of the told role hierarchy, closed under
inverses (`r ⊑ s` gives `r⁻ ⊑ s⁻`). -/
inductive SubRole (H : List RIA) : Role → Role → Prop
  | refl (r : Role) : SubRole H r r
  | step {r s t : Role} : SubRole H r s →
      (⟨s, t⟩ ∈ H ∨ ⟨s.inverse, t.inverse⟩ ∈ H) → SubRole H r t

namespace SubRole

variable {H : List RIA}

theorem trans {r s t : Role} (h1 : SubRole H r s) (h2 : SubRole H s t) : SubRole H r t := by
  induction h2 with
  | refl => exact h1
  | step _ hm ih => exact .step ih hm

theorem inverse {r s : Role} (h : SubRole H r s) : SubRole H r.inverse s.inverse := by
  induction h with
  | refl => exact .refl _
  | step _ hm ih =>
      refine .step ih ?_
      rcases hm with hm | hm
      · right; simpa using hm
      · left; simpa using hm

theorem sound {D : Type} (I : Interp D) (hH : ∀ a ∈ H, I.modelsRIA a)
    {r s : Role} (h : SubRole H r s) (x y : D) (hxy : I.rel r x y) : I.rel s x y := by
  induction h with
  | refl => exact hxy
  | step _ hm ih =>
      rcases hm with hm | hm
      · exact hH _ hm _ _ ih
      · have := hH _ hm y x ((I.rel_inverse _ _ _).2 ih)
        exact (I.rel_inverse _ _ _).1 this

end SubRole

end ContextCalculus.KoncludeHT
