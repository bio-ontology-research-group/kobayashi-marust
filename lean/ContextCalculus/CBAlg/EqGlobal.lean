import ContextCalculus.CBAlg.EqPred
import ContextCalculus.CBAlg.Equality

/-!
# Completeness with equality: the unfolding with merged successors

Step 1 of the equality completeness (docs/CB-ALGORITHM-PROOF.md section
4.10), global part.  Context clauses are ground clauses over the local terms
`x` (`none`), `y` and `f_i(x)` (`LT F`), with predicate atoms over one term
(`B(t)`, `R(x,t)`, `R(t,x)`; `B(x)` has the term `x`) and equality atoms
between neighbour terms (`EqPred.MA`).  Every context gets the model of
`EqPred.pred_model`, over the interface values its parent gives to the atoms
over `x` and `y`.  A node's successor along `f_i` exists when `f_i(x)` is
irreducible and some atom over it is true; a Skolem term whose normal form is
`y` or another `f_j(x)` denotes the parent or the child along `f_j`
(`gden`).  `completenessE`: a context structure closed under Hyper (with
equality heads), Eq, Factor, Succ, the predecessor-label offer and Pred,
whose root does not contain the empty clause, has a model of the ontology
(`ModelE`, equality read as identity) in which the root's core holds; a
concept that is least among the root's head atoms over `x` is false there
unless the root holds the unit.  The ontology side condition `IneqOK`: every
head inequation `f_i ≉ f_j` comes with clauses that create `f_i` and `f_j`
under (a part of) the same body, as KM's clauses for `≥ n R.C` do.
-/

namespace ContextCalculus.CBAlg.EqGlobal

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Local terms: `x` is `none`. -/
abbrev LT (F : Type) := Option (NT F)

/-- Predicate symbols: a concept, an outgoing role `R(x,·)`, an incoming
role `R(·,x)`. -/
inductive PS (Con Rol : Type) where
  | c : Con → PS Con Rol
  | o : Rol → PS Con Rol
  | i : Rol → PS Con Rol
deriving DecidableEq

abbrev GA (F Con Rol : Type) := MA (LT F) (PS Con Rol)
abbrev GC (F Con Rol : Type) := MC (LT F) (PS Con Rol)

/-- The engine's term order: `y < x < f(x)` (calc.rs term ids). -/
def trk (fr : F → ℕ) : LT F → ℕ
  | none => 1
  | some .y => 0
  | some (.f i) => fr i + 2

theorem trk_inj {fr : F → ℕ} (h : Function.Injective fr) : Function.Injective (trk fr) := by
  intro a b hab
  rcases a with _ | _ | i <;> rcases b with _ | _ | j <;> simp only [trk] at hab
  all_goals first
    | rfl
    | omega
    | rw [h (by omega : fr i = fr j)]

/-- Interface atoms: predicate atoms over `x` or `y`. -/
def IsI : GA F Con Rol → Prop
  | .p _ none => True
  | .p _ (some .y) => True
  | _ => False

/-- Atoms `R(x,x)` (not in the Self-free fragment). -/
def SelfP : PS Con Rol → LT F → Prop
  | .o _, none => True
  | .i _, none => True
  | _, _ => False

/-- The atom mentions `y`. -/
def MentionsY : GA F Con Rol → Prop
  | .e s t => s = some .y ∨ t = some .y
  | .p _ t => t = some .y

/-- Parent view of a child interface atom along `f_i` (calc.rs `up`). -/
def upA (i : F) : GA F Con Rol → GA F Con Rol
  | .p (.c B) none => .p (.c B) (some (.f i))
  | .p (.c B) (some .y) => .p (.c B) none
  | .p (.o R) (some .y) => .p (.i R) (some (.f i))
  | .p (.i R) (some .y) => .p (.o R) (some (.f i))
  | a => a

/-- Child view of a parent atom over `f_i(x)` (calc.rs `down`). -/
def downA : GA F Con Rol → GA F Con Rol
  | .p (.c B) (some (.f _)) => .p (.c B) none
  | .p (.c B) none => .p (.c B) (some .y)
  | .p (.o R) (some (.f _)) => .p (.i R) (some .y)
  | .p (.i R) (some (.f _)) => .p (.o R) (some .y)
  | a => a

/-! ## Context structures and closure -/

structure CS (F Con Rol Ctx : Type) where
  S : Ctx → Finset (GC F Con Rol)
  succ : Ctx → F → Option Ctx
  core : Ctx → Finset (GA F Con Rol)

/-- `a` is a maximal head literal of `c` for the rank (above the other head
atoms and the head inequations, which sit in the negative part). -/
def PMax (lr : Bool × GA F Con Rol → ℕ) (c : GC F Con Rol) (a : GA F Con Rol) : Prop :=
  a ∈ c.pos ∧ (∀ b ∈ c.pos, b ≠ a → rk lr b < rk lr a) ∧
    ∀ s t, MA.e s t ∈ c.neg → lr (false, .e s t) < lr (true, a)

def hypC (a : GA F Con Rol) : GC F Con Rol := ⟨{a}, {a}⟩
def unitG (a : GA F Con Rol) : GC F Con Rol := ⟨∅, {a}⟩

/-- Instantiation of an ontology atom with `σ(x) = x`. -/
def instA (σ : ℕ → NT F) : OA F Con Rol → GA F Con Rol
  | .cx B => .p (.c B) none
  | .cn B t => .p (.c B) (some (instT σ t))
  | .out R t => .p (.o R) (some (instT σ t))
  | .inn R t => .p (.i R) (some (instT σ t))

def instQ (σ : ℕ → NT F) (q : OT F × OT F) : GA F Con Rol :=
  .e (some (instT σ q.1)) (some (instT σ q.2))

def bodyA (σ : ℕ → NT F) (oc : OClauseE F Con Rol) : Finset (GA F Con Rol) :=
  (oc.body.map (instA σ)).toFinset

/-- Hyper with an ontology clause with equality (engine.rs
`build_hyper_resolvent`): head inequations enter the negative part. -/
def hyperG (σ : ℕ → NT F) (oc : OClauseE F Con Rol) (prem : GA F Con Rol → GC F Con Rol) :
    GC F Con Rol :=
  ⟨(bodyA σ oc).biUnion (fun a => (prem a).neg) ∪ (oc.hne.map (instQ σ)).toFinset,
    (bodyA σ oc).biUnion (fun a => (prem a).pos.erase a) ∪ (oc.head.map (instA σ)).toFinset ∪
      (oc.heq.map (instQ σ)).toFinset⟩

/-- Pred along `f_i`. -/
def predG (i : F) (c : GC F Con Rol) (K : Finset (GA F Con Rol))
    (prem : GA F Con Rol → GC F Con Rol) : GC F Con Rol :=
  ⟨(c.neg ∪ K).biUnion (fun a => (prem a).neg),
    (c.neg ∪ K).biUnion (fun a => (prem a).pos.erase (upA i a)) ∪ c.pos.image (upA i)⟩

/-- Closure of a context structure with equality, modulo subsumption. -/
structure ClosedE (O : List (OClauseE F Con Rol)) (st : CS F Con Rol Ctx) (fr : F → ℕ)
    (lr : Ctx → Bool × GA F Con Rol → ℕ) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, EqPred.Subsumed (unitG a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
    (∀ a ∈ bodyA σ oc, prem a ∈ st.S v ∧ PMax (lr v) (prem a) a) →
    Set.InjOn prem ↑(bodyA σ oc) → EqPred.Subsumed (hyperG σ oc prem) (st.S v)
  eq : ∀ v, EqPred.Closed (trk fr) (lr v) (st.S v)
  succ : ∀ u, ∀ c ∈ st.S u, ∀ i q, PMax (lr u) c (.p q (some (.f i))) →
    ∃ v, st.succ u i = some v ∧ EqPred.Subsumed (hypC (downA (.p q (some (.f i))))) (st.S v)
  rsucc : ∀ u, ∀ c ∈ st.S u, ∀ B, PMax (lr u) c (.p (.c B) none) → ∀ i v, st.succ u i = some v →
    EqPred.Subsumed (hypC (.p (.c B) (some .y))) (st.S v)
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, IsI a) →
    ∀ prem : GA F Con Rol → GC F Con Rol,
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ PMax (lr u) (prem a) (upA i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) → EqPred.Subsumed (predG i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v,
    EqPred.Subsumed (unitG (upA i a)) (st.S u)

/-- The shape of the structure. -/
structure ShapeE (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ)
    (q : Ctx) : Prop where
  frInj : Function.Injective fr
  ord : ∀ v, OrdOK (trk fr) (lr v)
  notTarget : ∀ u i, st.succ u i ≠ some q
  noBot : PClause.bot ∉ st.S q
  rootBody : ∀ c ∈ st.S q, ∀ q' t, MA.p q' t ∉ c.neg
  rootNoY : ∀ c ∈ st.S q, ∀ a ∈ c.neg ∪ c.pos, ¬ MentionsY a
  bodyI : ∀ v, v ≠ q → ∀ c ∈ st.S v, ∀ q' t, MA.p q' t ∈ c.neg → IsI (.p q' t)
  coreI : ∀ v, v ≠ q → ∀ a ∈ st.core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t
  eqF : ∀ v, ∀ c ∈ st.S v, ∀ s t, MA.e s t ∈ c.neg ∪ c.pos →
    s ≠ none ∧ t ≠ none ∧ trk fr t < trk fr s
  noSelf : ∀ v, ∀ c ∈ st.S v, ∀ q' t, MA.p q' t ∈ c.neg ∪ c.pos → ¬ SelfP q' t

/-! ## Local models -/

section Local

variable (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ)

/-- The conclusion of `pred_model` for the context `v`. -/
def LocalOK (v : Ctx) (k₀ : ℕ) (J₀ : PS Con Rol → LT F → Prop) (nf : LT F → LT F)
    (J : PS Con Rol → LT F → Prop) : Prop :=
  (∀ u, nf (nf u) = nf u) ∧ (∀ u, trk fr (nf u) ≤ trk fr u) ∧
    (∀ u, trk fr u < k₀ → nf u = u) ∧ (∀ q' u, trk fr u < k₀ → (J q' u ↔ J₀ q' u)) ∧
    (∀ c ∈ st.S v, c.sat (val nf J)) ∧
    (∀ q' u, k₀ ≤ trk fr u → nf u = u → J q' u → EqPred.Supp (lr v) (st.S v) nf J q' u) ∧
    ∀ u, nf u = u ∨ ∃ c ∈ st.S v, ∃ a, MA.e a (nf u) ∈ c.neg ∪ c.pos

open Classical in
noncomputable def localM (v : Ctx) (k₀ : ℕ) (J₀ : PS Con Rol → LT F → Prop) :
    (LT F → LT F) × (PS Con Rol → LT F → Prop) :=
  if h : ∃ nf J, LocalOK st fr lr v k₀ J₀ nf J then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (id, J₀)

theorem localM_spec {v : Ctx} {k₀ : ℕ} {J₀ : PS Con Rol → LT F → Prop}
    (h : ∃ nf J, LocalOK st fr lr v k₀ J₀ nf J) :
    LocalOK st fr lr v k₀ J₀ (localM st fr lr v k₀ J₀).1 (localM st fr lr v k₀ J₀).2 := by
  classical
  unfold localM
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Interface values of the child along `f_i`. -/
def childJ (i : F) (nf : LT F → LT F) (J : PS Con Rol → LT F → Prop) :
    PS Con Rol → LT F → Prop := fun q' t => val nf J (upA i (.p q' t))

abbrev Node (F Con Rol Ctx : Type) := Ctx × (LT F → LT F) × (PS Con Rol → LT F → Prop)

variable (q : Ctx)

open Classical in
/-- The node at a path (head = last step). -/
noncomputable def nodeOf : List F → Option (Node F Con Rol Ctx)
  | [] => some (q, localM st fr lr q 0 (fun _ _ => False))
  | i :: w =>
    match nodeOf w with
    | none => none
    | some (u, nf, J) =>
      if nf (some (.f i)) = some (.f i) ∧ ∃ q', J q' (some (.f i)) then
        match st.succ u i with
        | some v => some (v, localM st fr lr v 2 (childJ i nf J))
        | none => none
      else none

theorem nodeOf_cons_eq {i : F} {w : List F} {v : Ctx} {nf : LT F → LT F}
    {J : PS Con Rol → LT F → Prop} (h : nodeOf st fr lr q (i :: w) = some (v, nf, J)) :
    ∃ u nfp Jp, nodeOf st fr lr q w = some (u, nfp, Jp) ∧ nfp (some (.f i)) = some (.f i) ∧
      (∃ q', Jp q' (some (.f i))) ∧ st.succ u i = some v ∧
      (nf, J) = localM st fr lr v 2 (childJ i nfp Jp) := by
  classical
  simp only [nodeOf] at h
  rcases hw : nodeOf st fr lr q w with _ | ⟨u, nfp, Jp⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only at h
    by_cases hex : nfp (some (.f i)) = some (.f i) ∧ ∃ q', Jp q' (some (.f i))
    · rw [if_pos hex] at h
      rcases hs : st.succ u i with _ | v'
      · rw [hs] at h; simp at h
      · rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact ⟨u, nfp, Jp, rfl, hex.1, hex.2, hs, h2.symm⟩
    · rw [if_neg hex] at h; simp at h

end Local

/-! ## The local Hyper lemma -/

/-- A support: a clause with `a` maximal in the head, true body, every other
head atom false. -/
def SuppP (lr : Bool × GA F Con Rol → ℕ) (S : Finset (GC F Con Rol)) (V : GA F Con Rol → Prop)
    (a : GA F Con Rol) : Prop :=
  ∃ c ∈ S, PMax lr c a ∧ (∀ b ∈ c.neg, V b) ∧ ∀ b ∈ c.pos, b ≠ a → ¬ V b

theorem hyper_local {O : List (OClauseE F Con Rol)} {lr : Bool × GA F Con Rol → ℕ}
    {S : Finset (GC F Con Rol)} {V : GA F Con Rol → Prop}
    (hhyper : ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
      (∀ a ∈ bodyA σ oc, prem a ∈ S ∧ PMax lr (prem a) a) →
      Set.InjOn prem ↑(bodyA σ oc) → EqPred.Subsumed (hyperG σ oc prem) S)
    (hsat : ∀ c ∈ S, c.sat V) {oc : OClauseE F Con Rol} (hoc : oc ∈ O) (σ : ℕ → NT F)
    (hsupp : ∀ a ∈ bodyA σ oc, SuppP lr S V a) (hbody : ∀ a ∈ bodyA σ oc, V a) :
    (∃ a ∈ oc.head, V (instA σ a)) ∨ (∃ p ∈ oc.heq, V (instQ σ p)) ∨
      (∃ p ∈ oc.hne, ¬ V (instQ σ p)) := by
  classical
  let prem : GA F Con Rol → GC F Con Rol := fun a =>
    if h : SuppP lr S V a then Classical.choose h else PClause.bot
  have hprem : ∀ a, (h : SuppP lr S V a) → prem a ∈ S ∧ PMax lr (prem a) a ∧
      (∀ b ∈ (prem a).neg, V b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ V b := by
    intro a h
    have := Classical.choose_spec h
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(bodyA σ oc) := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hprem a (hsupp a ha)
    have h2 := hprem b (hsupp b hb)
    rw [hab] at h1
    exact h2.2.2.2 a h1.2.1.1 hne (hbody a ha)
  obtain ⟨d, hd, hdn, hdp⟩ := hhyper oc hoc σ prem
    (fun a ha => ⟨(hprem a (hsupp a ha)).1, (hprem a (hsupp a ha)).2.1⟩) hinj
  by_cases hne : ∃ p ∈ oc.hne, ¬ V (instQ σ p)
  · exact Or.inr (Or.inr hne)
  push Not at hne
  obtain ⟨x, hx, hVx⟩ := hsat d hd (by
    intro b hb
    rcases Finset.mem_union.1 (hdn hb) with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
      exact (hprem a (hsupp a ha)).2.2.1 b hba
    · simp only [List.mem_toFinset, List.mem_map] at h
      obtain ⟨p, hp, rfl⟩ := h
      exact hne p hp)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_erase] at hxa
      exact absurd hVx ((hprem a (hsupp a ha)).2.2.2 x hxa.2 hxa.1)
    · simp only [List.mem_toFinset, List.mem_map] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact Or.inl ⟨a, ha, hVx⟩
  · simp only [List.mem_toFinset, List.mem_map] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact Or.inr (Or.inl ⟨p, hp, hVx⟩)

end ContextCalculus.CBAlg.EqGlobal
