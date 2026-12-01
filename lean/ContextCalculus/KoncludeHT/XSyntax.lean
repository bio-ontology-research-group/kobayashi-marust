import ContextCalculus.KoncludeHT.Syntax

/-!
# The full concept language the bridge admits (without datatypes)

`XC` extends the SHI concepts of `Syntax.lean` with the remaining operator
codes the bridge's terminology builder emits for object properties
(`build_source_concept`): nominals (`CCNOMINAL`), qualified number
restrictions (`CCATLEAST`, `CCATMOST`), `∃R.Self` (`CCSELF`) and the
universal-along-a-word concepts that Konclude's role automata
(`CCAQALL`) propagate for complex role inclusions (`allw`).  Interpretations
interpret individuals (`ind`).  The cardinality semantics is the list-based
one of `OWL/Semantics.lean` (`AtLeast`/`AtMost`).
-/

namespace ContextCalculus.KoncludeHT

inductive XC where
  | top
  | bottom
  | atom (a : Nat)
  | nom (i : Nat)
  | not (c : XC)
  | and (c d : XC)
  | or (c d : XC)
  | some (r : Role) (c : XC)
  | all (r : Role) (c : XC)
  | atLeast (n : Nat) (r : Role) (c : XC)
  | atMost (n : Nat) (r : Role) (c : XC)
  | self (r : Role)
  /-- `∀` along the role word `w` (an automaton state of `CCAQALL`). -/
  | allw (w : List Role) (c : XC)
deriving DecidableEq, Repr

structure XS where
  c : XC
  neg : Bool
deriving DecidableEq, Repr

/-- A role chain inclusion `R₁ ∘ … ∘ Rₙ ⊑ S`. -/
structure Chain where
  word : List Role
  sup : Role
deriving DecidableEq, Repr

structure XGCI where
  lhs : XC
  rhs : XC
deriving DecidableEq, Repr

/-- An ABox: concept assertions, role assertions, different individuals. -/
structure XABox where
  types : List (Nat × XC)
  roles : List (Role × Nat × Nat)
  diff : List (Nat × Nat)

structure XTBox where
  gcis : List XGCI
  rias : List RIA
  trans : List Nat := []
  chains : List Chain := []

structure XLRule where
  trig : List XS
  cons : XS
deriving DecidableEq, Repr

structure XDomainRule where
  role : Role
  cons : XS
deriving DecidableEq, Repr

structure XTerm where
  rules : List XLRule
  domains : List XDomainRule
  rias : List RIA
  trans : List Nat := []
  chains : List Chain := []

structure XInterp (D : Type) where
  atom : Nat → D → Prop
  role : Nat → D → D → Prop
  ind : Nat → D

namespace XInterp

variable {D : Type} (I : XInterp D)

def toInterp : Interp D := ⟨I.atom, I.role⟩

def rel (r : Role) (x y : D) : Prop := I.toInterp.rel r x y

theorem rel_inverse (r : Role) (x y : D) : I.rel r.inverse x y ↔ I.rel r y x :=
  I.toInterp.rel_inverse r x y

def wordRel : List Role → D → D → Prop
  | [], x, y => x = y
  | r :: w, x, y => ∃ z, I.rel r x z ∧ wordRel w z y

def sat : XC → D → Prop
  | .top, _ => True
  | .bottom, _ => False
  | .atom a, x => I.atom a x
  | .nom i, x => x = I.ind i
  | .not c, x => ¬ sat c x
  | .and c d, x => sat c x ∧ sat d x
  | .or c d, x => sat c x ∨ sat d x
  | .some r c, x => ∃ y, I.rel r x y ∧ sat c y
  | .all r c, x => ∀ y, I.rel r x y → sat c y
  | .atLeast n r c, x => ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.rel r x y ∧ sat c y
  | .atMost n r c, x => ∀ l : List D, l.Nodup → (∀ y ∈ l, I.rel r x y ∧ sat c y) → l.length ≤ n
  | .self r, x => I.rel r x x
  | .allw w c, x => ∀ y, I.wordRel w x y → sat c y

def satS (s : XS) (x : D) : Prop := if s.neg then ¬ I.sat s.c x else I.sat s.c x

@[simp] theorem satS_pos (c : XC) (x : D) : I.satS ⟨c, false⟩ x ↔ I.sat c x := by simp [satS]
@[simp] theorem satS_neg (c : XC) (x : D) : I.satS ⟨c, true⟩ x ↔ ¬ I.sat c x := by simp [satS]

def modelsRIA (a : RIA) : Prop := ∀ x y, I.rel a.sub x y → I.rel a.sup x y
def TransRole (n : Nat) : Prop := ∀ x y z, I.role n x y → I.role n y z → I.role n x z
def modelsChain (ch : Chain) : Prop := ∀ x y, I.wordRel ch.word x y → I.rel ch.sup x y

def modelsTBox (O : XTBox) : Prop :=
  (∀ g ∈ O.gcis, ∀ x, I.sat g.lhs x → I.sat g.rhs x) ∧ (∀ a ∈ O.rias, I.modelsRIA a) ∧
    (∀ n ∈ O.trans, I.TransRole n) ∧ (∀ ch ∈ O.chains, I.modelsChain ch)

def modelsABox (A : XABox) : Prop :=
  (∀ p ∈ A.types, I.sat p.2 (I.ind p.1)) ∧
  (∀ p ∈ A.roles, I.rel p.1 (I.ind p.2.1) (I.ind p.2.2)) ∧
  (∀ p ∈ A.diff, I.ind p.1 ≠ I.ind p.2)

def modelsRule (r : XLRule) : Prop := ∀ x, (∀ t ∈ r.trig, I.satS t x) → I.satS r.cons x
def modelsDomain (d : XDomainRule) : Prop := ∀ x y, I.rel d.role x y → I.satS d.cons x

def modelsTerm (T : XTerm) : Prop :=
  (∀ r ∈ T.rules, I.modelsRule r) ∧ (∀ d ∈ T.domains, I.modelsDomain d) ∧
    (∀ a ∈ T.rias, I.modelsRIA a) ∧ (∀ n ∈ T.trans, I.TransRole n) ∧
    (∀ ch ∈ T.chains, I.modelsChain ch)

theorem rel_trans {r : Role} (h : I.TransRole r.name) {x y z : D} (h1 : I.rel r x y)
    (h2 : I.rel r y z) : I.rel r x z :=
  I.toInterp.rel_trans h h1 h2

theorem subRole_sound {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a) {r s : Role}
    (h : SubRole H r s) (x y : D) (hxy : I.rel r x y) : I.rel s x y :=
  SubRole.sound I.toInterp hH h x y hxy

end XInterp

/-- The absorption contract, soundness half: every model of the source
TBox satisfies the terminology. -/
def XSound (T : XTerm) (O : XTBox) : Prop :=
  ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsTerm T

/-- The bridge's absorbed terminology contains the told RBox and a sound
encoding of every GCI.  The simplest sound encoding puts every GCI on TOP;
the port's absorption refines this (its soundness is obligation 6). -/
def xtop (O : XTBox) : XTerm where
  rules := O.gcis.map fun g => ⟨[], ⟨.or (.not g.lhs) g.rhs, false⟩⟩
  domains := []
  rias := O.rias
  trans := O.trans
  chains := O.chains

theorem xtop_sound (O : XTBox) : XSound (xtop O) O := by
  intro D I hO
  refine ⟨?_, by simp [xtop], hO.2.1, hO.2.2.1, hO.2.2.2⟩
  intro ρ hρ x _
  simp only [xtop, List.mem_map] at hρ
  obtain ⟨g, hg, rfl⟩ := hρ
  simp only [XInterp.satS_pos, XInterp.sat]
  by_cases h : I.sat g.lhs x
  · exact Or.inr (hO.1 g hg x h)
  · exact Or.inl h

end ContextCalculus.KoncludeHT
