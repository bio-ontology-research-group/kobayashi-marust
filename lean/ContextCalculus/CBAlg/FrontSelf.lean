import ContextCalculus.CBAlg.Rename

/-!
# Self, reflexive and irreflexive roles: the self-loop atom `R(x, x)`

KM's normaliser writes `∃R.Self` as the atom `R(x, x)` (normalise.rs
`Concept::HasSelf`: `q(x) → R(x, x)` at positive, `R(x, x) → q(x)` at
negative occurrences, a proxy `p(x) ↔ R(x, x)` under a complement),
`ReflexiveObjectProperty(R)` as `→ R(x, x)` and
`IrreflexiveObjectProperty(R)` as `R(x, x) → ⊥`.  The engine's Hyper
unifies a body atom `R(x, z)` or `R(z, x)` with `R(x, x)` by `z ↦ x`
(engine.rs, the self-loop instance of a two-atom body).

The clause language of the CB proof has no such atom.  This module shows
that it needs none: a clause set with self-loop atoms (`SClause`) has
exactly the answers of the self-free clause set `elimS O` that

* names the loop `R(x, x)` by the fresh concept symbol `.inr R`, and
* adds, for every clause and every set `T` of its neighbour variables, the
  instance with `z_j ↦ x` for `j ∈ T` (`instS`); a role atom over a
  variable of `T` becomes the loop atom.

These instances are exactly the clauses that the engine's Hyper with
`z ↦ x` produces.  `elimS O` is guarded whenever `O` is, so every CB
theorem applies to it.

* **`elimS_entails_iff`**, **`elimS_unsat_iff`**, **`elimS_consistent_iff`**:
  the answers of `O` and `elimS O` coincide (one direction: the loop symbol
  denotes the loops; the other: a two-copy model in which Skolem successors
  are never their own source, and loops are read off the loop symbol).
* **`elimS_guarded`**: guardedness is kept.
* **`trX_entails_iff`**, `_unsat_iff`, `_consistent_iff`: an ALCHI ontology
  with Self axioms (`A ⊑ ∃R.Self`, `∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`,
  `Reflexive(R)`, `Irreflexive(R)`, for named and inverse `R`) has exactly
  the answers of KM's clausification with the loop atoms.
* **`km_self_entails_iff`**, **`km_self_unsat_iff`**,
  **`km_self_consistent_iff`**: end to end, KM's readouts on the saturated
  self-free clause set are exactly the DL answers.

A Self occurrence inside a complex concept is reached through KM's definer
for it (`q ⊑ ∃R.Self` with `q` a definer); here Self axioms are over class
names, which a conservative naming step gives.  Number restrictions on a
role with loops need `x ≈ z` instances (the `x ≈ y` predecessor trigger);
they are not covered here.
-/

namespace ContextCalculus.CBAlg.FrontSelf

open ContextCalculus.PropRes ContextCalculus.CBAlg

set_option linter.unusedSectionVars false

/-! ## Clauses with self-loop atoms -/

section Generic

variable {F Con Rol : Type}

/-- An atom of an ontology clause, or the self-loop atom `R(x, x)`. -/
inductive SAt (F Con Rol : Type) where
  | o : OA F Con Rol → SAt F Con Rol
  | self : Rol → SAt F Con Rol

structure SClause (F Con Rol : Type) where
  body : List (SAt F Con Rol)
  head : List (SAt F Con Rol)

namespace SAt

/-- The neighbour variable of an atom, if any. -/
def var? : SAt F Con Rol → Option ℕ
  | .o a => match a.term? with
    | some (.z j) => some j
    | _ => none
  | .self _ => none

def hasF : SAt F Con Rol → Bool
  | .o a => a.hasF
  | .self _ => false

def guards (j : ℕ) : SAt F Con Rol → Prop
  | .o a => a.guards j
  | .self _ => False

end SAt

/-- Guarded clauses with loops: bodies have no Skolem terms, every
neighbour variable is joined to `x` by a body role atom. -/
def SClause.Guarded (oc : SClause F Con Rol) : Prop :=
  (∀ a ∈ oc.body, a.hasF = false) ∧
    ∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → ∃ g ∈ oc.body, g.guards j

section Sem

variable {D : Type} (I : Interp F Con Rol D)

def holdsS (d : D) (e : ℕ → D) : SAt F Con Rol → Prop
  | .o a => holdsO I d e a
  | .self R => I.role R d d

def SModel (O : List (SClause F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ (d : D) (e : ℕ → D),
    (∀ a ∈ oc.body, holdsS I d e a) → ∃ a ∈ oc.head, holdsS I d e a

end Sem

def SEntails (O : List (SClause F Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), SModel I O → ∀ d, I.conc A d → I.conc B d

def SUnsat (O : List (SClause F Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), SModel I O → ∀ d, ¬ I.conc A d

def SConsistent (O : List (SClause F Con Rol)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D), Nonempty D ∧ SModel I O

/-! ## Elimination of the loop atom -/

/-- The atom after `z_j ↦ x` for `j ∈ T`, with the loop `R(x, x)` named by
the concept symbol `.inr R`. -/
def tA (T : List ℕ) : SAt F Con Rol → OA F (Con ⊕ Rol) Rol
  | .self R => .cx (.inr R)
  | .o (.cx B) => .cx (.inl B)
  | .o (.cn B (.z j)) => if j ∈ T then .cx (.inl B) else .cn (.inl B) (.z j)
  | .o (.cn B (.f i)) => .cn (.inl B) (.f i)
  | .o (.out R (.z j)) => if j ∈ T then .cx (.inr R) else .out R (.z j)
  | .o (.out R (.f i)) => .out R (.f i)
  | .o (.inn R (.z j)) => if j ∈ T then .cx (.inr R) else .inn R (.z j)
  | .o (.inn R (.f i)) => .inn R (.f i)

/-- The neighbour variables of a clause. -/
def svars (oc : SClause F Con Rol) : List ℕ := (oc.body ++ oc.head).filterMap SAt.var?

def instS (T : List ℕ) (oc : SClause F Con Rol) : OClause F (Con ⊕ Rol) Rol :=
  ⟨oc.body.map (tA T), oc.head.map (tA T)⟩

/-- **The self-free clause set**: every instance of every clause with a
subset of its neighbour variables sent to `x`. -/
def elimS (O : List (SClause F Con Rol)) : List (OClause F (Con ⊕ Rol) Rol) :=
  O.flatMap (fun oc => (svars oc).sublists.map (fun T => instS T oc))

variable {D : Type}

/-- The loop symbol denotes the loops. -/
def selfI (I : Interp F Con Rol D) : Interp F (Con ⊕ Rol) Rol D :=
  ⟨Sum.elim I.conc (fun R d => I.role R d d), I.role, I.fn⟩

theorem holds_selfI (I : Interp F Con Rol D) (T : List ℕ) (d : D) (e : ℕ → D)
    (a : SAt F Con Rol) :
    holdsO (selfI I) d e (tA T a) ↔ holdsS I d (fun j => if j ∈ T then d else e j) a := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
    simp only [tA, holdsS, holdsO, evalO] <;> (try split_ifs) <;> simp_all [selfI]

/-- Two copies of the domain; Skolem successors change the copy, so they
are never their own source; loops are read off the loop symbol. -/
def unS (J : Interp F (Con ⊕ Rol) Rol D) : Interp F Con Rol (D × Bool) :=
  ⟨fun B p => J.conc (.inl B) p.1,
    fun R p q => (p = q ∧ J.conc (.inr R) p.1) ∨ (p ≠ q ∧ J.role R p.1 q.1),
    fun i p => (J.fn i p.1, !p.2)⟩

theorem fn_ne (J : Interp F (Con ⊕ Rol) Rol D) (i : F) (p : D × Bool) :
    (unS J).fn i p ≠ p := by
  intro h
  have := congrArg Prod.snd h
  cases hp : p.2 <;> simp [unS, hp] at this

theorem holds_unS [DecidableEq D] (J : Interp F (Con ⊕ Rol) Rol D) (S : List ℕ) (p : D × Bool)
    (e : ℕ → D × Bool) (a : SAt F Con Rol) (ha : ∀ j, a.var? = some j → j ∈ S) :
    holdsS (unS J) p e a ↔ holdsO J p.1 (fun j => (e j).1) (tA (S.filter (fun j => e j = p)) a) := by
  have hT : ∀ j, a.var? = some j → (j ∈ S.filter (fun j => e j = p) ↔ e j = p) := by
    intro j hj; simp [List.mem_filter, ha j hj]
  have hf := fn_ne J
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · simp [holdsS, holdsO, tA, unS]
  · have h := hT j rfl
    by_cases hj : e j = p
    · simp [holdsS, holdsO, tA, unS, evalO, h.2 hj, hj]
    · simp [holdsS, holdsO, tA, unS, evalO, show j ∉ _ from fun h' => hj (h.1 h')]
  · simp [holdsS, holdsO, tA, unS, evalO]
  · have h := hT j rfl
    by_cases hj : e j = p
    · simp [holdsS, holdsO, tA, unS, evalO, h.2 hj, hj]
    · have hj' : p ≠ e j := fun h' => hj h'.symm
      simp [holdsS, holdsO, tA, unS, evalO, show j ∉ _ from fun h' => hj (h.1 h'), hj']
  · have h1 := hf i p
    have h1' : p ≠ (unS J).fn i p := fun h => h1 h.symm
    simp only [holdsS, holdsO, tA, evalO]
    simp only [unS] at h1' ⊢
    simp [h1']
  · have h := hT j rfl
    by_cases hj : e j = p
    · simp [holdsS, holdsO, tA, unS, evalO, h.2 hj, hj]
    · simp [holdsS, holdsO, tA, unS, evalO, show j ∉ _ from fun h' => hj (h.1 h'), hj]
  · have h1 := hf i p
    simp only [holdsS, holdsO, tA, evalO]
    simp only [unS] at h1 ⊢
    simp [h1]
  · simp [holdsS, holdsO, tA, unS]

theorem var_mem {oc : SClause F Con Rol} {a : SAt F Con Rol} (ha : a ∈ oc.body ++ oc.head) :
    ∀ j, a.var? = some j → j ∈ svars oc := fun j hj =>
  List.mem_filterMap.2 ⟨a, ha, hj⟩

theorem selfI_model {I : Interp F Con Rol D} {O : List (SClause F Con Rol)} (hI : SModel I O) :
    Model (selfI I) (elimS O) := by
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc'
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
  obtain ⟨a, ha, hh⟩ := hI oc hoc d _ (fun a ha =>
    (holds_selfI I T d e a).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
  exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (holds_selfI I T d e a).2 hh⟩

theorem unS_model {J : Interp F (Con ⊕ Rol) Rol D} {O : List (SClause F Con Rol)}
    (hJ : Model J (elimS O)) : SModel (unS J) O := by
  classical
  intro oc hoc p e hb
  set T := (svars oc).filter (fun j => e j = p)
  have hmem : instS T oc ∈ elimS O :=
    List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2 ⟨T, List.mem_sublists.2 (List.filter_sublist), rfl⟩⟩
  obtain ⟨a', ha', hh⟩ := hJ _ hmem p.1 (fun j => (e j).1) (fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (holds_unS J _ p e a (var_mem (List.mem_append_left _ ha))).1 (hb a ha))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  exact ⟨a, ha, (holds_unS J _ p e a (var_mem (List.mem_append_right _ ha))).2 hh⟩

/-- **Loops eliminated: subsumption.** -/
theorem elimS_entails_iff (O : List (SClause F Con Rol)) (A B : Con) :
    SEntails O A B ↔ Entails (elimS O) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (unS J) (unS_model hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfI I) (selfI_model hI) d hA

/-- **Loops eliminated: unsatisfiability.** -/
theorem elimS_unsat_iff (O : List (SClause F Con Rol)) (A : Con) :
    SUnsat O A ↔ Unsat (elimS O) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (unS J) (unS_model hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfI I) (selfI_model hI) d hA

/-- **Loops eliminated: consistency.** -/
theorem elimS_consistent_iff (O : List (SClause F Con Rol)) :
    SConsistent O ↔ Consistent (elimS O) := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, selfI I, hne, selfI_model hI⟩
  · rintro ⟨D, J, ⟨d⟩, hJ⟩
    exact ⟨D × Bool, unS J, ⟨(d, false)⟩, unS_model hJ⟩

theorem tA_hasF (T : List ℕ) (a : SAt F Con Rol) (h : a.hasF = false) : (tA T a).hasF = false := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
    simp_all [tA, SAt.hasF, OA.hasF, OA.term?] <;> split_ifs <;> rfl

theorem tA_term (T : List ℕ) (a : SAt F Con Rol) (j : ℕ) (h : (tA T a).term? = some (.z j)) :
    j ∉ T ∧ a.var? = some j := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
    simp only [tA] at h <;> (try split_ifs at h) <;>
    simp_all [OA.term?, SAt.var?]

theorem tA_guards (T : List ℕ) (g : SAt F Con Rol) (j : ℕ) (hj : j ∉ T) (h : g.guards j) :
    (tA T g).guards j := by
  rcases g with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
    simp_all [SAt.guards, OA.guards, tA]

/-- **Guardedness is kept.** -/
theorem elimS_guarded {O : List (SClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded) :
    ∀ oc ∈ elimS O, oc.Guarded := by
  intro oc' hoc'
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc'
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
  obtain ⟨h1, h2⟩ := hg oc hoc
  refine ⟨fun a' ha' => ?_, fun a ha j hj => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact tA_hasF T a (h1 a ha)
  · have ha' : a ∈ (oc.body ++ oc.head).map (tA T) := by simpa [instS] using ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨hjT, hv⟩ := tA_term T a0 j hj
    obtain ⟨g, hg, hgj⟩ := h2 a0 ha0 j hv
    exact ⟨tA T g, List.mem_map.2 ⟨g, hg, rfl⟩, tA_guards T g j hjT hgj⟩

/-- Ordinary clauses as clauses with loops. -/
def liftS (oc : OClause F Con Rol) : SClause F Con Rol := ⟨oc.body.map .o, oc.head.map .o⟩

theorem sModel_liftS {I : Interp F Con Rol D} {L : List (OClause F Con Rol)} :
    SModel I (L.map liftS) ↔ Model I L := by
  constructor
  · intro h oc hoc d e hb
    obtain ⟨a', ha', hh⟩ := h (liftS oc) (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'; exact hb a ha)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact ⟨a, ha, hh⟩
  · intro h oc' hoc' d e hb
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    obtain ⟨a, ha, hh⟩ := h oc hoc d e (fun a ha => hb (.o a) (List.mem_map.2 ⟨a, ha, rfl⟩))
    exact ⟨.o a, List.mem_map.2 ⟨a, ha, rfl⟩, hh⟩

theorem liftS_guarded {oc : OClause F Con Rol} (h : oc.Guarded) : (liftS oc).Guarded := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a' ha' => ?_, fun a ha j hj => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'; exact h1 a ha
  · have ha' : a ∈ (oc.body ++ oc.head).map SAt.o := by simpa [liftS] using ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
    have : a0.term? = some (.z j) := by
      simp only [SAt.var?] at hj; split at hj <;> simp_all
    obtain ⟨g, hg, hgj⟩ := h2 a0 ha0 j this
    exact ⟨.o g, List.mem_map.2 ⟨g, hg, rfl⟩, hgj⟩

end Generic

/-! ## ALCHI with Self axioms -/

section Source

open Front

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

/-- Self axioms in KM's normal form (class names; `R` named or inverse). -/
inductive SelfAx (CN RN : Type) where
  /-- `A ⊑ ∃R.Self` -/
  | sub : CN → Role RN → SelfAx CN RN
  /-- `∃R.Self ⊑ A` -/
  | sup : Role RN → CN → SelfAx CN RN
  /-- `A ⊑ ¬∃R.Self` -/
  | neg : CN → Role RN → SelfAx CN RN
  /-- `ReflexiveObjectProperty(R)` -/
  | refl : Role RN → SelfAx CN RN
  /-- `IrreflexiveObjectProperty(R)` -/
  | irr : Role RN → SelfAx CN RN

def SelfAx.role : SelfAx CN RN → Role RN
  | .sub _ R | .sup R _ | .neg _ R | .refl R | .irr R => R

def SelfHolds {D : Type} (I : DInterp CN RN D) : SelfAx CN RN → Prop
  | .sub A R => ∀ d, I.conc A d → evalR I R d d
  | .sup R A => ∀ d, evalR I R d d → I.conc A d
  | .neg A R => ∀ d, I.conc A d → ¬ evalR I R d d
  | .refl R => ∀ d, evalR I R d d
  | .irr R => ∀ d, ¬ evalR I R d d

def DModelX {D : Type} (I : DInterp CN RN D) (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) :
    Prop :=
  DModel I O ∧ ∀ x ∈ X, SelfHolds I x

def DEntailsX (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), DModelX I O X → ∀ d, I.conc A d → I.conc B d

def DUnsatX (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), DModelX I O X → ∀ d, ¬ I.conc A d

def DConsistentX (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ DModelX I O X

local notation "SC" => SClause (FSym CN RN) (CSym CN RN) (RSym RN)

/-- KM's clause of a Self axiom. -/
def selfCl : SelfAx CN RN → SC
  | .sub A R => ⟨[.o (.cx (.inl A))], [.self (rsym R)]⟩
  | .sup R A => ⟨[.self (rsym R)], [.o (.cx (.inl A))]⟩
  | .neg A R => ⟨[.o (.cx (.inl A)), .self (rsym R)], []⟩
  | .refl R => ⟨[], [.self (rsym R)]⟩
  | .irr R => ⟨[.self (rsym R)], []⟩

variable (intro : Concept CN RN → Bool)

/-- KM's clausification with Self axioms. -/
def trX (O : List (Axiom CN RN)) (rs : List RN) (X : List (SelfAx CN RN)) : List SC :=
  (Front.tr intro O rs).map liftS ++ X.map selfCl

variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (SelfAx CN RN)}

theorem selfHolds_sk {D : Type} (I : DInterp CN RN D) (x : SelfAx CN RN) (h : SelfHolds I x) :
    ∀ (d : D) (e : ℕ → D), (∀ a ∈ (selfCl x).body, holdsS (sk I) d e a) →
      ∃ a ∈ (selfCl x).head, holdsS (sk I) d e a := by
  intro d e hb
  cases x with
  | sub A R =>
    exact ⟨_, List.mem_singleton_self _, (sk_role I R d d).2
      (h d (by simpa [selfCl, holdsS, holdsO, sk, skConc] using hb))⟩
  | sup R A =>
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := (sk_role I R d d).1 (by simpa [selfCl, holdsS] using hb)
    simpa [selfCl, holdsS, holdsO, sk, skConc] using h d this
  | neg A R =>
    exfalso
    have h1 := hb (.o (.cx (.inl A))) (by simp [selfCl])
    have h2 := hb (.self (rsym R)) (by simp [selfCl])
    exact h d (by simpa [holdsS, holdsO, sk, skConc] using h1) ((sk_role I R d d).1 h2)
  | refl R => exact ⟨_, List.mem_singleton_self _, (sk_role I R d d).2 (h d)⟩
  | irr R =>
    exact absurd ((sk_role I R d d).1 (hb _ (List.mem_singleton_self _))) (h d)

theorem sk_modelX {D : Type} {I : DInterp CN RN D} (hI : DModelX I O X) :
    SModel (sk I) (trX intro O rs X) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact sModel_liftS.2 (sk_model intro I hI.1 rs) oc h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact selfHolds_sk I x (hI.2 x hx)

theorem red_modelX (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) {D : Type}
    {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} (hJ : SModel J (trX intro O rs X)) :
    DModelX (red J) O X := by
  have hT : Model J (Front.tr intro O rs) :=
    sModel_liftS.1 (fun oc hoc => hJ oc (List.mem_append_left _ hoc))
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC J oc := fun r hr oc hoc =>
    hT oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  refine ⟨red_model intro hcov hneg hT, fun x hx => ?_⟩
  have hc := hJ (selfCl x) (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  have hR := evalR_red hb (hX x hx)
  cases x with
  | sub A R =>
    intro d hA
    obtain ⟨a, ha, hh⟩ := hc d (fun _ => d) (by simpa [selfCl, holdsS, holdsO, red] using hA)
    simp only [selfCl, List.mem_singleton] at ha; subst ha
    exact (hR d d).2 hh
  | sup R A =>
    intro d hR'
    obtain ⟨a, ha, hh⟩ := hc d (fun _ => d) (by simpa [selfCl, holdsS] using (hR d d).1 hR')
    simp only [selfCl, List.mem_singleton] at ha; subst ha
    simpa [holdsS, holdsO, red] using hh
  | neg A R =>
    intro d hA hR'
    obtain ⟨a, ha, -⟩ := hc d (fun _ => d) (by
      intro a ha
      simp only [selfCl, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simpa [holdsS, holdsO, red] using hA
      · exact (hR d d).1 hR')
    simp [selfCl] at ha
  | refl R =>
    intro d
    obtain ⟨a, ha, hh⟩ := hc d (fun _ => d) (by simp [selfCl])
    simp only [selfCl, List.mem_singleton] at ha; subst ha
    exact (hR d d).2 hh
  | irr R =>
    intro d hR'
    obtain ⟨a, ha, -⟩ := hc d (fun _ => d) (by simpa [selfCl, holdsS] using (hR d d).1 hR')
    simp [selfCl] at ha

/-- **KM's clausification with loop atoms has the DL answers: subsumption.** -/
theorem trX_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) (A B : CN) :
    DEntailsX O X A B ↔ SEntails (trX intro O rs X) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red J) (red_modelX intro hcov hneg hX hJ) d hA
  · intro h D I hI d hA
    exact h D (sk I) (sk_modelX intro hI) d hA

theorem trX_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) (A : CN) :
    DUnsatX O X A ↔ SUnsat (trX intro O rs X) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red J) (red_modelX intro hcov hneg hX hJ) d hA
  · intro h D I hI d hA
    exact h D (sk I) (sk_modelX intro hI) d hA

theorem trX_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) :
    DConsistentX O X ↔ SConsistent (trX intro O rs X) := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, sk I, hne, sk_modelX intro hI⟩
  · rintro ⟨D, J, hne, hJ⟩
    exact ⟨D, red J, hne, red_modelX intro hcov hneg hX hJ⟩

theorem selfCl_guarded (x : SelfAx CN RN) : (selfCl x).Guarded := by
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_⟩ <;> cases x <;>
    simp [selfCl] at ha <;> (try rcases ha with rfl | rfl) <;>
    simp_all [SAt.hasF, OA.hasF, OA.term?, SAt.var?]

theorem trX_guarded (O : List (Axiom CN RN)) (rs : List RN) (X : List (SelfAx CN RN)) :
    ∀ oc ∈ trX intro O rs X, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact liftS_guarded (tr_guarded intro O rs oc0 h0)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact selfCl_guarded x

end Source

/-! ## End to end -/

section EndToEnd

open Front

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable (intro : Front.Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)
  (X : List (SelfAx CN RN))

/-- Instance search does not find this one through `Option` of a subtype
unaided. -/
instance instDecSymX : DecidableEq (CSym CN RN ⊕ RSym RN) := inferInstance

/-- The self-free clause set. -/
abbrev elimX := elimS (trX intro O rs X)

def symsAllX : Finset (CSym CN RN ⊕ RSym RN) :=
  symsC (elimX intro O rs X) ∪ Finset.univ.image (fun A => Sum.inl (Sum.inl A))

/-- The interned self-free clause set KM's run stands for. -/
def kmClausesX := finL (elimX intro O rs X) (symsAllX intro O rs X)

variable (fr : FinOf (symsF (elimX intro O rs X)) → ℕ) (rr : FinOf (symsR (elimX intro O rs X)) → ℕ)
  (bwd fwd : FinOf (symsR (elimX intro O rs X)) → Bool)

variable {intro O rs X}


theorem symsCX_sub : symsC (elimX intro O rs X) ⊆ symsAllX intro O rs X :=
  Finset.subset_union_left

theorem mem_symsAllX (A : CN) : (Sum.inl (Sum.inl A) : CSym CN RN ⊕ RSym RN) ∈ symsAllX intro O rs X :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem elimX_guarded : ∀ oc ∈ elimX intro O rs X, oc.Guarded :=
  elimS_guarded (trX_guarded intro O rs X)

/-- **End to end with Self, reflexive and irreflexive roles: subsumption.**
For an ALCHI ontology with Self axioms, KM's readout on the saturated query
context of `A` (default order, central strategy) over the self-free clause
set is exactly DL subsumption. -/
theorem km_self_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) (A B : CN) :
    (PClause.bot ∈ kmRun (kmClausesX intro O rs X) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllX intro O rs X) (.inl (.inl A))))) ∨
      unitC (.cx (pull (symsAllX intro O rs X) (.inl (.inl B)))) ∈
        kmRun (kmClausesX intro O rs X) fr rr bwd fwd incomparable
          (.inl (some (pull (symsAllX intro O rs X) (.inl (.inl A)))))) ↔ DEntailsX O X A B := by
  unfold kmClausesX
  rw [km_default_entails_iff (finL_guarded _ elimX_guarded),
    entails_finL symsCX_sub (mem_symsAllX A) (mem_symsAllX B),
    ← elimS_entails_iff, trX_entails_iff intro hcov hneg hX]

/-- **End to end with Self: unsatisfiable classes.** -/
theorem km_self_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) (A : CN) :
    PClause.bot ∈ kmRun (kmClausesX intro O rs X) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllX intro O rs X) (.inl (.inl A))))) ↔ DUnsatX O X A := by
  unfold kmClausesX
  rw [km_unsat_iff (finL_guarded _ elimX_guarded) (fun _ h => h) (fun _ _ _ h _ => h),
    unsat_finL symsCX_sub (mem_symsAllX A), ← elimS_unsat_iff, trX_unsat_iff intro hcov hneg hX]

/-- **End to end with Self: consistency.** -/
theorem km_self_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hX : ∀ x ∈ X, RoleOK rs x.role) :
    PClause.bot ∉ kmRun (kmClausesX intro O rs X) fr rr bwd fwd incomparable (.inl none) ↔
      DConsistentX O X := by
  unfold kmClausesX
  rw [km_consistent_iff (finL_guarded _ elimX_guarded) (fun _ h => h) (fun _ _ _ h _ => h),
    consistent_finL symsCX_sub, ← elimS_consistent_iff, trX_consistent_iff intro hcov hneg hX]

end EndToEnd

end ContextCalculus.CBAlg.FrontSelf
