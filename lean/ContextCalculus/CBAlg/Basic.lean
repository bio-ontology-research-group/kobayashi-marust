import ContextCalculus.CompletenessExchange

/-!
# The CB algorithm of KM: syntax, semantics and closure conditions

This file starts the algorithm-level model of KM's consequence-based engine
(`engine/src/calc.rs`, `clause.rs`, `engine.rs`; a port of the Sequoia
disjunctive context calculus).  It covers the equality-free, nominal-free
part of the calculus: the rules Core, Hyper, Succ, the predecessor-label
offer that the engine calls r-Succ (`rsucc_pool_eligible`), Pred, and
redundancy elimination by subsumption.  See `docs/CB-ALGORITHM-PROOF.md` for
the correspondence with the Rust code.

Terms.  Inside a context the engine uses the predecessor `y`, the central
variable `x`, and successor terms `f(x)` (calc.rs `Y`, `X`, `fterm`).  Every
role atom of an equality-free, Self-free clause joins `x` with one of the
other two kinds of terms, so a local atom is one of

* `cx B`      : `B(x)`
* `cn B n`    : `B(n)` for a neighbour term `n ∈ {y, f(x)}`
* `out R n`   : `R(x, n)`
* `inn R n`   : `R(n, x)`.

Ontology clauses (`OntologyClause`) use `x`, neighbour variables `z_j`
(the frontend's `y` is one of them, see reasoner.rs `term`), and Skolem terms
`f(x)` in heads.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

/-! ## Local terms and atoms -/

/-- Neighbour terms of a context: the predecessor `y` and the successors
`f(x)`. -/
inductive NT (F : Type) where
  | y : NT F
  | f : F → NT F
deriving DecidableEq, Fintype

/-- Atoms of a context clause. -/
inductive LA (F Con Rol : Type) where
  | cx : Con → LA F Con Rol
  | cn : Con → NT F → LA F Con Rol
  | out : Rol → NT F → LA F Con Rol
  | inn : Rol → NT F → LA F Con Rol
deriving DecidableEq, Fintype

variable {F Con Rol : Type}

namespace LA

/-- Interface atoms of a successor context: atoms over `x` and `y` only.
Their values are fixed by the predecessor (calc.rs: function-free atoms). -/
def isV : LA F Con Rol → Bool
  | cx _ => true
  | cn _ .y => true
  | out _ .y => true
  | inn _ .y => true
  | _ => false

/-- Atoms that mention the predecessor `y`. -/
def isY : LA F Con Rol → Bool
  | cn _ .y => true
  | out _ .y => true
  | inn _ .y => true
  | _ => false

variable [DecidableEq F]

/-- Atoms that mention the successor term `f_i(x)` (calc.rs
`Pred::is_succ_trigger` on an `f(x)` term). -/
def isF (i : F) : LA F Con Rol → Bool
  | cn _ (.f j) => decide (j = i)
  | out _ (.f j) => decide (j = i)
  | inn _ (.f j) => decide (j = i)
  | _ => false

end LA

/-- The Pred substitution `{y ↦ x, x ↦ f_i(x)}` on interface atoms of the
successor (engine.rs `backwards`). Non-interface atoms are left unchanged;
they never cross an edge. -/
def up (i : F) : LA F Con Rol → LA F Con Rol
  | .cx B => .cn B (.f i)
  | .cn B .y => .cx B
  | .out R .y => .inn R (.f i)
  | .inn R .y => .out R (.f i)
  | a => a

/-- The Succ substitution `{f(x) ↦ x, x ↦ y}` on successor atoms of the
predecessor (engine.rs `forwards`). -/
def down : LA F Con Rol → LA F Con Rol
  | .cn B (.f _) => .cx B
  | .out R (.f _) => .inn R .y
  | .inn R (.f _) => .out R .y
  | a => a

theorem up_down [DecidableEq F] {i : F} {a : LA F Con Rol} (h : a.isF i = true) :
    up i (down a) = a := by
  cases a with
  | cx B => simp [LA.isF] at h
  | cn B n => cases n with
    | y => simp [LA.isF] at h
    | f j => simp [LA.isF] at h; subst h; rfl
  | out R n => cases n with
    | y => simp [LA.isF] at h
    | f j => simp [LA.isF] at h; subst h; rfl
  | inn R n => cases n with
    | y => simp [LA.isF] at h
    | f j => simp [LA.isF] at h; subst h; rfl

theorem down_isV [DecidableEq F] {i : F} {a : LA F Con Rol} (h : a.isF i = true) :
    (down a).isV = true := by
  cases a with
  | cx B => simp [LA.isF] at h
  | cn B n => cases n <;> simp_all [LA.isF, down, LA.isV]
  | out R n => cases n <;> simp_all [LA.isF, down, LA.isV]
  | inn R n => cases n <;> simp_all [LA.isF, down, LA.isV]

theorem up_injOn (i : F) {a b : LA F Con Rol} (ha : a.isV = true) (hb : b.isV = true)
    (h : up i a = up i b) : a = b := by
  cases a with
  | cx B => cases b with
    | cx C => simpa [up] using h
    | cn C n => cases n <;> simp_all [up, LA.isV]
    | out R n => cases n <;> simp_all [up, LA.isV]
    | inn R n => cases n <;> simp_all [up, LA.isV]
  | cn B n => cases n with
    | f _ => simp [LA.isV] at ha
    | y => cases b with
      | cx C => simp_all [up]
      | cn C m => cases m <;> simp_all [up, LA.isV]
      | out R m => cases m <;> simp_all [up, LA.isV]
      | inn R m => cases m <;> simp_all [up, LA.isV]
  | out R n => cases n with
    | f _ => simp [LA.isV] at ha
    | y => cases b with
      | cx C => simp_all [up]
      | cn C m => cases m <;> simp_all [up, LA.isV]
      | out S m => cases m <;> simp_all [up, LA.isV]
      | inn S m => cases m <;> simp_all [up, LA.isV]
  | inn R n => cases n with
    | f _ => simp [LA.isV] at ha
    | y => cases b with
      | cx C => simp_all [up]
      | cn C m => cases m <;> simp_all [up, LA.isV]
      | out S m => cases m <;> simp_all [up, LA.isV]
      | inn S m => cases m <;> simp_all [up, LA.isV]

/-- `up` never produces an atom about the predecessor. -/
theorem up_not_isY (i : F) {a : LA F Con Rol} (ha : a.isV = true) : (up i a).isY = false := by
  cases a with
  | cx B => rfl
  | cn B n => cases n <;> simp_all [up, LA.isV, LA.isY]
  | out R n => cases n <;> simp_all [up, LA.isV, LA.isY]
  | inn R n => cases n <;> simp_all [up, LA.isV, LA.isY]

/-! ## Ontology clauses -/

/-- Terms of ontology clauses other than `x`: neighbour variables and Skolem
terms `f_i(x)`. -/
inductive OT (F : Type) where
  | z : ℕ → OT F
  | f : F → OT F
deriving DecidableEq

/-- Atoms of ontology clauses. -/
inductive OA (F Con Rol : Type) where
  | cx : Con → OA F Con Rol
  | cn : Con → OT F → OA F Con Rol
  | out : Rol → OT F → OA F Con Rol
  | inn : Rol → OT F → OA F Con Rol
deriving DecidableEq

/-- A normalised ontology clause `body → head` (clause.rs `OntologyClause`). -/
structure OClause (F Con Rol : Type) where
  body : List (OA F Con Rol)
  head : List (OA F Con Rol)

namespace OA

/-- The term of an atom other than `x`, if any. -/
def term? : OA F Con Rol → Option (OT F)
  | cx _ => none
  | cn _ t => some t
  | out _ t => some t
  | inn _ t => some t

/-- The atom mentions a Skolem term. -/
def hasF (a : OA F Con Rol) : Bool :=
  match a.term? with
  | some (.f _) => true
  | _ => false

/-- The atom is a role atom joining `x` with `z_j`. -/
def guards (j : ℕ) : OA F Con Rol → Prop
  | out _ (.z k) => k = j
  | inn _ (.z k) => k = j
  | _ => False

end OA

/-- Guarded clauses: bodies have no Skolem terms and every neighbour variable
is joined to `x` by a body role atom.  Every clause the Rust normaliser emits
for the equality-free fragment has this shape (`define` in
frontend/normalise.rs; role inclusions and inverse bridges included). -/
def OClause.Guarded (oc : OClause F Con Rol) : Prop :=
  (∀ a ∈ oc.body, a.hasF = false) ∧
    ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → ∃ g ∈ oc.body, g.guards j

/-- Instantiation of an ontology term with `σ(x) = x` (engine.rs `unify`). -/
def instT (σ : ℕ → NT F) : OT F → NT F
  | .z j => σ j
  | .f i => .f i

def inst (σ : ℕ → NT F) : OA F Con Rol → LA F Con Rol
  | .cx B => .cx B
  | .cn B t => .cn B (instT σ t)
  | .out R t => .out R (instT σ t)
  | .inn R t => .inn R (instT σ t)

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

def instBody (σ : ℕ → NT F) (oc : OClause F Con Rol) : Finset (LA F Con Rol) :=
  (oc.body.map (inst σ)).toFinset

def instHead (σ : ℕ → NT F) (oc : OClause F Con Rol) : Finset (LA F Con Rol) :=
  (oc.head.map (inst σ)).toFinset

/-! ## Semantics -/

/-- A first-order interpretation with Skolem functions. -/
structure Interp (F Con Rol D : Type) where
  conc : Con → D → Prop
  role : Rol → D → D → Prop
  fn : F → D → D

section Semantics

variable {D : Type} (I : Interp F Con Rol D)

def evalO (d : D) (e : ℕ → D) : OT F → D
  | .z j => e j
  | .f i => I.fn i d

def holdsO (d : D) (e : ℕ → D) : OA F Con Rol → Prop
  | .cx B => I.conc B d
  | .cn B t => I.conc B (evalO I d e t)
  | .out R t => I.role R d (evalO I d e t)
  | .inn R t => I.role R (evalO I d e t) d

/-- `I` is a model of the clause list `O`: every clause holds for every value
of `x` and of the neighbour variables. -/
def Model (O : List (OClause F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ (d : D) (e : ℕ → D),
    (∀ a ∈ oc.body, holdsO I d e a) → ∃ a ∈ oc.head, holdsO I d e a

def evalN (p d : D) : NT F → D
  | .y => p
  | .f i => I.fn i d

/-- Value of a local atom when `y` denotes `p` and `x` denotes `d`. -/
def holdsL (p d : D) : LA F Con Rol → Prop
  | .cx B => I.conc B d
  | .cn B n => I.conc B (evalN I p d n)
  | .out R n => I.role R d (evalN I p d n)
  | .inn R n => I.role R (evalN I p d n) d

end Semantics

/-- A context clause is valid for the core `K` when it holds in every model
of `O` at every pair `(y, x)` at which the core holds. -/
def Valid (O : List (OClause F Con Rol)) (K : Finset (LA F Con Rol))
    (c : PClause (LA F Con Rol)) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), Model I O →
    ∀ p d : D, (∀ a ∈ K, holdsL I p d a) → c.sat (holdsL I p d)

/-- `O ⊨ A ⊑ B`. -/
def Entails (O : List (OClause F Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), Model I O → ∀ d, I.conc A d → I.conc B d

/-- `O ⊨ A ⊑ ⊥`. -/
def Unsat (O : List (OClause F Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), Model I O → ∀ d, ¬ I.conc A d

/-- `O` has a model with a nonempty domain. -/
def Consistent (O : List (OClause F Con Rol)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D), Nonempty D ∧ Model I O

/-! ## Context structures and closure conditions -/

/-- A context structure: clause sets, the current successor of each context
for each function symbol (engine.rs `successors`), and the cores. -/
structure CState (F Con Rol Ctx : Type) where
  S : Ctx → Finset (PClause (LA F Con Rol))
  succ : Ctx → F → Option Ctx
  core : Ctx → Finset (LA F Con Rol)

/-- `c` is subsumed in `S` (engine.rs `fwd_subsumed`; Elim). -/
def Subsumed (c : PClause (LA F Con Rol)) (S : Finset (PClause (LA F Con Rol))) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- `a` is a maximal head literal of `c` (clause.rs `max_head_mask`). -/
def MaxIn (lt : LA F Con Rol → LA F Con Rol → Prop) (c : PClause (LA F Con Rol))
    (a : LA F Con Rol) : Prop :=
  a ∈ c.pos ∧ ∀ b ∈ c.pos, ¬ lt a b

/-- The Succ hypothesis `a → a` (engine.rs `apply_succ`). -/
def hyp (a : LA F Con Rol) : PClause (LA F Con Rol) := ⟨{a}, {a}⟩

/-- A unit clause `→ a`. -/
def unitC (a : LA F Con Rol) : PClause (LA F Con Rol) := ⟨∅, {a}⟩

/-- The Hyper resolvent: premise `prem a` resolves the instantiated body atom
`a` (engine.rs `build_hyper_resolvent`). -/
def hyperRes (σ : ℕ → NT F) (oc : OClause F Con Rol)
    (prem : LA F Con Rol → PClause (LA F Con Rol)) : PClause (LA F Con Rol) :=
  ⟨(instBody σ oc).biUnion (fun a => (prem a).neg),
    (instBody σ oc).biUnion (fun a => (prem a).pos.erase a) ∪ instHead σ oc⟩

/-- The Pred resolvent of a function-free successor clause `c` over the edge
labelled `f_i`: the body and the successor core are resolved against
predecessor clauses (engine.rs `pred_payload`, `apply_pred_payload`). -/
def predRes (i : F) (c : PClause (LA F Con Rol)) (K : Finset (LA F Con Rol))
    (prem : LA F Con Rol → PClause (LA F Con Rol)) : PClause (LA F Con Rol) :=
  ⟨(c.neg ∪ K).biUnion (fun a => (prem a).neg),
    (c.neg ∪ K).biUnion (fun a => (prem a).pos.erase (up i a)) ∪ c.pos.image (up i)⟩

/-- Closure of a context structure under the rules, modulo subsumption.
Premise maps are required to be injective, which matches the Rust join
(a clause is not paired with itself outside the nominal ground context). -/
structure Closed {Ctx : Type} (O : List (OClause F Con Rol))
    (st : CState F Con Rol Ctx) (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, Subsumed (unitC a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
    (∀ a ∈ instBody σ oc, prem a ∈ st.S v ∧ MaxIn (ord v) (prem a) a) →
    Set.InjOn prem ↑(instBody σ oc) →
    Subsumed (hyperRes σ oc prem) (st.S v)
  succ : ∀ u, ∀ c ∈ st.S u, ∀ (i : F) (a : LA F Con Rol), a.isF i = true → MaxIn (ord u) c a →
    ∃ v, st.succ u i = some v ∧ Subsumed (hyp (down a)) (st.S v)
  rsucc : ∀ u, ∀ c ∈ st.S u, ∀ B, MaxIn (ord u) c (.cx B) → ∀ i v, st.succ u i = some v →
    Subsumed (hyp (.cn B .y)) (st.S v)
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v,
    (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) →
    Subsumed (predRes i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v, Subsumed (unitC (up i a)) (st.S u)

/-! ## Generalised Succ: covering clauses

The engine does not always send the hypothesis `down a → down a` for a
maximal successor atom `a`: it skips a concept the successor already derives
(trigger skip), drops a conditional trigger implied by a kept one
(class-hypothesis dropping), and never pushes reachability concepts without
the label offer.  What the model construction needs from Succ is only that
the child supports `down a` whenever the parent's clause `c` produces `a`.
`SuccCovers` is a syntactic sufficient condition for that: a clause `d` of the
successor whose body atoms are forced at the parent by clauses that `c`
subsumes, and whose other head atoms are other head atoms of `c`. -/

/-- `d`, a clause of the successor `v` of `u` along `f_i`, covers the atom
`a` of the clause `c` of `u`. -/
def SuccCovers {Ctx : Type} (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (st : CState F Con Rol Ctx) (u : Ctx) (i : F) (v : Ctx)
    (c : PClause (LA F Con Rol)) (a : LA F Con Rol) (d : PClause (LA F Con Rol)) : Prop :=
  (∀ b ∈ d.neg, b.isV = true ∧ ∃ e ∈ st.S u, MaxIn (ord u) e (up i b) ∧ e.neg ⊆ c.neg ∧
      e.pos.erase (up i b) ⊆ c.pos.erase a) ∧
  (∀ b ∈ d.pos, b ≠ down a → b.isV = true ∧ up i b ∈ c.pos.erase a) ∧
  (∀ b ∈ d.pos, b ≠ down a → ¬ ord v (down a) b)

/-- The generalised Succ condition: the current successor holds a covering
clause. -/
def SuccCov {Ctx : Type} (st : CState F Con Rol Ctx)
    (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) : Prop :=
  ∀ u, ∀ c ∈ st.S u, ∀ (i : F) (a : LA F Con Rol), a.isF i = true → MaxIn (ord u) c a →
    ∃ v, st.succ u i = some v ∧ ∃ d ∈ st.S v, SuccCovers ord st u i v c a d

/-- Closure with the generalised Succ condition. -/
structure ClosedG {Ctx : Type} (O : List (OClause F Con Rol))
    (st : CState F Con Rol Ctx) (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, Subsumed (unitC a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
    (∀ a ∈ instBody σ oc, prem a ∈ st.S v ∧ MaxIn (ord v) (prem a) a) →
    Set.InjOn prem ↑(instBody σ oc) →
    Subsumed (hyperRes σ oc prem) (st.S v)
  succ : SuccCov st ord
  rsucc : ∀ u, ∀ c ∈ st.S u, ∀ B, MaxIn (ord u) c (.cx B) → ∀ i v, st.succ u i = some v →
    Subsumed (hyp (.cn B .y)) (st.S v)
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v,
    (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) →
    Subsumed (predRes i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v, Subsumed (unitC (up i a)) (st.S u)

/-- A subsumed hypothesis covers. -/
theorem covers_of_hyp {Ctx : Type} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    {st : CState F Con Rol Ctx} {u v : Ctx} {i : F} {c : PClause (LA F Con Rol)}
    {a : LA F Con Rol} (hc : c ∈ st.S u) (ha : a.isF i = true) (hmax : MaxIn (ord u) c a)
    (hsub : Subsumed (hyp (down a)) (st.S v)) : ∃ d ∈ st.S v, SuccCovers ord st u i v c a d := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  refine ⟨d, hd, fun b hb => ?_, fun b hb hne => ?_, fun b hb hne => ?_⟩
  · have hb' : b = down a := by simpa [hyp] using hdn hb
    subst hb'
    refine ⟨down_isV ha, c, hc, ?_, subset_rfl, ?_⟩
    · rw [up_down ha]; exact hmax
    · rw [up_down ha]
  · exact absurd (by simpa [hyp] using hdp hb) hne
  · exact absurd (by simpa [hyp] using hdp hb) hne

/-- The model's closure gives the generalised one. -/
theorem Closed.toG {Ctx : Type} {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
    {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} (h : Closed O st ord) : ClosedG O st ord :=
  ⟨h.core, h.hyper, fun u c hc i a ha hmax => by
    obtain ⟨v, hv, hsub⟩ := h.succ u c hc i a ha hmax
    exact ⟨v, hv, covers_of_hyp hc ha hmax hsub⟩, h.rsucc, h.pred, h.coreFact⟩

/-- **Trigger skip.**  A unit `→ down a` in the successor covers `a`. -/
theorem covers_unit {Ctx : Type} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    {st : CState F Con Rol Ctx} {u v : Ctx} {i : F} {c : PClause (LA F Con Rol)}
    {a : LA F Con Rol} (hsub : Subsumed (unitC (down a)) (st.S v)) :
    ∃ d ∈ st.S v, SuccCovers ord st u i v c a d := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  refine ⟨d, hd, fun b hb => ?_, fun b hb hne => ?_, fun b hb hne => ?_⟩
  · simpa [unitC] using hdn hb
  · exact absurd (by simpa [unitC] using hdp hb) hne
  · exact absurd (by simpa [unitC] using hdp hb) hne

/-- **Class-hypothesis dropping.**  A partner trigger `p` over the same
`f_i` whose hypothesis reached the successor, a successor clause `down p →
down a` (from a one-premise ontology clause), and a clause `e` of the
predecessor that has `p` maximal under the condition of `c` together cover
`a`. -/
theorem covers_partner {Ctx : Type} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    {st : CState F Con Rol Ctx} {u v : Ctx} {i : F} {c e : PClause (LA F Con Rol)}
    {a p : LA F Con Rol} (hp : p.isF i = true)
    (himp : Subsumed ⟨{down p}, {down a}⟩ (st.S v))
    (he : e ∈ st.S u) (hemax : MaxIn (ord u) e p) (hen : e.neg ⊆ c.neg)
    (hep : e.pos.erase p ⊆ c.pos.erase a) :
    ∃ d ∈ st.S v, SuccCovers ord st u i v c a d := by
  obtain ⟨d, hd, hdn, hdp⟩ := himp
  refine ⟨d, hd, fun b hb => ?_, fun b hb hne => ?_, fun b hb hne => ?_⟩
  · have hb' : b = down p := by simpa using hdn hb
    subst hb'
    refine ⟨down_isV hp, e, he, ?_, hen, ?_⟩
    · rw [up_down hp]; exact hemax
    · rw [up_down hp]; exact hep
  · exact absurd (by simpa using hdp hb) hne
  · exact absurd (by simpa using hdp hb) hne

/-- **Class-hypothesis dropping with one condition per trigger** (the engine
since `cond_mixed`): the dropped trigger `p` and its kept partner `q` share
the recorded condition `(Γ, Δ)` (`e` is the partner's first clause), and
every clause `c` with `p` maximal has that condition.  Then every such `c` is
covered by the partner's hypothesis and the successor clause `down q →
down p`. -/
theorem covers_class_drop {Ctx : Type} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    {st : CState F Con Rol Ctx} {u v : Ctx} {i : F} {e : PClause (LA F Con Rol)}
    {p q : LA F Con Rol} {Γ Δ : Finset (LA F Con Rol)} (hq : q.isF i = true)
    (himp : Subsumed ⟨{down q}, {down p}⟩ (st.S v))
    (he : e ∈ st.S u) (hemax : MaxIn (ord u) e q) (hen : e.neg = Γ) (hep : e.pos.erase q = Δ)
    (c : PClause (LA F Con Rol)) (hcn : c.neg = Γ) (hcp : c.pos.erase p = Δ) :
    ∃ d ∈ st.S v, SuccCovers ord st u i v c p d :=
  covers_partner hq himp he hemax (by rw [hen, hcn]) (by rw [hep, hcp])

/-- **Unpushed successor atoms answered by Pred.**  A function-free clause
`d` of the successor whose Pred image (body and successor core resolved by
`prem`) is contained in `c`, with `down a` maximal in `d` and no premise
holding `a` besides its resolved atom, covers `a`.  This is the situation of
a reachability concept `P(f(x))` that comes back from the successor. -/
theorem covers_pred {Ctx : Type} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    {st : CState F Con Rol Ctx} {u v : Ctx} {i : F} {c d : PClause (LA F Con Rol)}
    {a : LA F Con Rol} (prem : LA F Con Rol → PClause (LA F Con Rol)) (hd : d ∈ st.S v)
    (hneg : ∀ b ∈ d.neg, b.isV = true) (hpos : ∀ b ∈ d.pos, b.isV = true)
    (hprem : ∀ b ∈ d.neg, prem b ∈ st.S u ∧ MaxIn (ord u) (prem b) (up i b))
    (hsubN : (predRes i d (st.core v) prem).neg ⊆ c.neg)
    (hsubP : (predRes i d (st.core v) prem).pos ⊆ c.pos)
    (hnoA : ∀ b ∈ d.neg, a ∉ (prem b).pos.erase (up i b))
    (hnoA' : ∀ b ∈ d.pos, b ≠ down a → up i b ≠ a)
    (hmaxd : ∀ b ∈ d.pos, b ≠ down a → ¬ ord v (down a) b) :
    ∃ d' ∈ st.S v, SuccCovers ord st u i v c a d' := by
  refine ⟨d, hd, fun b hb => ⟨hneg b hb, prem b, (hprem b hb).1, (hprem b hb).2, ?_, ?_⟩,
    fun b hb hne => ⟨hpos b hb, ?_⟩, hmaxd⟩
  · intro x hx
    exact hsubN (Finset.mem_biUnion.2 ⟨b, Finset.mem_union_left _ hb, hx⟩)
  · intro x hx
    refine Finset.mem_erase.2 ⟨fun h => hnoA b hb (h ▸ hx), ?_⟩
    exact hsubP (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_union_left _ hb, hx⟩))
  · refine Finset.mem_erase.2 ⟨hnoA' b hb hne, ?_⟩
    exact hsubP (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

end ContextCalculus.CBAlg
