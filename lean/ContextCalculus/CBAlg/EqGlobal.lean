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
deriving DecidableEq, Fintype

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

/-- Instantiation of an ontology equation, oriented with the larger side
first (calc.rs `Lit::eq` orients by term id). -/
def instQ (fr : F → ℕ) (σ : ℕ → NT F) (q : OT F × OT F) : GA F Con Rol :=
  .e (EqFlat.ori (trk fr) (some (instT σ q.1)) (some (instT σ q.2))).1
    (EqFlat.ori (trk fr) (some (instT σ q.1)) (some (instT σ q.2))).2

/-- An instantiated equation is trivial (`t ≈ t`). -/
def Triv (σ : ℕ → NT F) (q : OT F × OT F) : Prop := instT σ q.1 = instT σ q.2

instance (σ : ℕ → NT F) (q : OT F × OT F) : Decidable (Triv σ q) :=
  inferInstanceAs (Decidable (instT σ q.1 = instT σ q.2))

theorem instQ_triv (fr : F → ℕ) {σ : ℕ → NT F} {q : OT F × OT F} (h : Triv σ q) :
    instQ (Con := Con) (Rol := Rol) fr σ q = .e (some (instT σ q.1)) (some (instT σ q.1)) := by
  simp only [instQ, EqFlat.ori, Triv] at *
  rw [h]; split_ifs <;> rfl

def bodyA (σ : ℕ → NT F) (oc : OClauseE F Con Rol) : Finset (GA F Con Rol) :=
  (oc.body.map (instA σ)).toFinset

/-- Hyper with an ontology clause with equality (engine.rs
`build_hyper_resolvent`): head inequations enter the negative part. -/
def hyperG (fr : F → ℕ) (σ : ℕ → NT F) (oc : OClauseE F Con Rol)
    (prem : GA F Con Rol → GC F Con Rol) : GC F Con Rol :=
  ⟨(bodyA σ oc).biUnion (fun a => (prem a).neg) ∪
      ((oc.hne.filter (fun p => ¬ Triv σ p)).map (instQ fr σ)).toFinset,
    (bodyA σ oc).biUnion (fun a => (prem a).pos.erase a) ∪ (oc.head.map (instA σ)).toFinset ∪
      (oc.heq.map (instQ fr σ)).toFinset⟩

/-- Pred along `f_i`. -/
def predG (i : F) (c : GC F Con Rol) (K : Finset (GA F Con Rol))
    (prem : GA F Con Rol → GC F Con Rol) : GC F Con Rol :=
  ⟨(c.neg ∪ K).biUnion (fun a => (prem a).neg),
    (c.neg ∪ K).biUnion (fun a => (prem a).pos.erase (upA i a)) ∪ c.pos.image (upA i)⟩

/-- A clause `d` of the successor along `f_i` that covers the Succ obligation
for the maximal head atom `a` of the parent clause `c` in place of the
hypothesis `down a → down a` (the engine keeps clauses derived from the
hypothesis, not always the hypothesis itself): `down a` is in its head; each
body atom is an interface atom whose parent view follows from the body of
`c` and the other head atoms of `c` (a parent clause `e`); each other head
atom is an interface atom ranked below `down a` whose parent view is another
head atom of `c`. -/
def CoversE (Su : Finset (GC F Con Rol)) (lrv : Bool × GA F Con Rol → ℕ) (i : F)
    (c : GC F Con Rol) (a : GA F Con Rol) (d : GC F Con Rol) : Prop :=
  downA a ∈ d.pos ∧
  (∀ b ∈ d.neg, IsI b ∧ ∃ e ∈ Su, e.neg ⊆ c.neg ∧ e.pos.erase (upA i b) ⊆ c.pos.erase a) ∧
  ∀ b ∈ d.pos, b ≠ downA a → IsI b ∧ upA i b ∈ c.pos.erase a ∧ rk lrv b < rk lrv (downA a)

/-- Closure of a context structure with equality, modulo subsumption. -/
structure ClosedE (O : List (OClauseE F Con Rol)) (st : CS F Con Rol Ctx) (fr : F → ℕ)
    (lr : Ctx → Bool × GA F Con Rol → ℕ) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, EqPred.Subsumed (unitG a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
    (∀ a ∈ bodyA σ oc, prem a ∈ st.S v ∧ PMax (lr v) (prem a) a) →
    Set.InjOn prem ↑(bodyA σ oc) → (∀ p ∈ oc.heq, ¬ Triv σ p) →
    EqPred.Subsumed (hyperG fr σ oc prem) (st.S v)
  eq : ∀ v, EqPred.Closed (trk fr) (lr v) (st.S v)
  succ : ∀ u, ∀ c ∈ st.S u, ∀ i q, PMax (lr u) c (.p q (some (.f i))) →
    ∃ v, st.succ u i = some v ∧ (EqPred.Subsumed (hypC (downA (.p q (some (.f i))))) (st.S v) ∨
      ∃ d ∈ st.S v, CoversE (st.S u) (lr v) i c (.p q (some (.f i))) d)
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

theorem hyper_local {O : List (OClauseE F Con Rol)} {lr : Bool × GA F Con Rol → ℕ} {fr : F → ℕ}
    {S : Finset (GC F Con Rol)} {V : GA F Con Rol → Prop}
    (hhyper : ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : GA F Con Rol → GC F Con Rol),
      (∀ a ∈ bodyA σ oc, prem a ∈ S ∧ PMax lr (prem a) a) →
      Set.InjOn prem ↑(bodyA σ oc) → (∀ p ∈ oc.heq, ¬ Triv σ p) →
      EqPred.Subsumed (hyperG fr σ oc prem) S)
    (hrefl : ∀ a, V (.e a a))
    (hsat : ∀ c ∈ S, c.sat V) {oc : OClauseE F Con Rol} (hoc : oc ∈ O) (σ : ℕ → NT F)
    (hsupp : ∀ a ∈ bodyA σ oc, SuppP lr S V a) (hbody : ∀ a ∈ bodyA σ oc, V a) :
    (∃ a ∈ oc.head, V (instA σ a)) ∨ (∃ p ∈ oc.heq, V (instQ fr σ p)) ∨
      (∃ p ∈ oc.hne, ¬ V (instQ fr σ p)) := by
  classical
  by_cases htr : ∃ p ∈ oc.heq, Triv σ p
  · obtain ⟨p, hp, ht⟩ := htr
    exact Or.inr (Or.inl ⟨p, hp, by rw [instQ_triv fr ht]; exact hrefl _⟩)
  push Not at htr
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
    (fun a ha => ⟨(hprem a (hsupp a ha)).1, (hprem a (hsupp a ha)).2.1⟩) hinj htr
  by_cases hne : ∃ p ∈ oc.hne, ¬ V (instQ fr σ p)
  · exact Or.inr (Or.inr hne)
  push Not at hne
  obtain ⟨x, hx, hVx⟩ := hsat d hd (by
    intro b hb
    rcases Finset.mem_union.1 (hdn hb) with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
      exact (hprem a (hsupp a ha)).2.2.1 b hba
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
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

/-! ## Facts at every node -/

/-- Every true predicate atom over a normal form has a support. -/
def AllSupp (st : CS F Con Rol Ctx) (lr : Ctx → Bool × GA F Con Rol → ℕ) (v : Ctx)
    (nf : LT F → LT F) (J : PS Con Rol → LT F → Prop) : Prop :=
  ∀ q' t, nf t = t → ¬ SelfP q' t → J q' t → SuppP (lr v) (st.S v) (val nf J) (.p q' t)

structure Facts (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ)
    (q : Ctx) (w : List F) (v : Ctx) (nf : LT F → LT F) (J : PS Con Rol → LT F → Prop) :
    Prop where
  sat : ∀ c ∈ st.S v, c.sat (val nf J)
  supp : AllSupp st lr v nf J
  idem : ∀ u, nf (nf u) = nf u
  nfx : nf none = none
  nfy : nf (some .y) = some .y
  nfF : ∀ i, nf (some (.f i)) ≠ none
  root : w = [] → v = q ∧ (∀ i, nf (some (.f i)) ≠ some .y) ∧
    ∀ q' u, nf u = u → J q' u → EqPred.Supp (lr v) (st.S v) nf J q' u
  nonroot : w ≠ [] → v ≠ q
  iface : ∀ i p, w = i :: p → ∀ u nfp Jp, nodeOf st fr lr q p = some (u, nfp, Jp) →
    ∀ q' t, trk fr t < 2 → (J q' t ↔ childJ i nfp Jp q' t)

theorem supp_to_suppP {lr : Bool × GA F Con Rol → ℕ} {fr : F → ℕ} (hord : OrdOK (trk fr) lr)
    {S : Finset (GC F Con Rol)} {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    {q' : PS Con Rol} {u : LT F} (h : EqPred.Supp lr S nf J q' u) :
    SuppP lr S (val nf J) (.p q' u) := by
  obtain ⟨c, hc, hsm, hneg, hpos⟩ := h
  refine ⟨c, hc, ⟨hsm.1, fun b hb hne => hsm.2.2 b (mem_lits.2 (Or.inr hb)) hne,
    fun s t hst => ?_⟩, hneg, hpos⟩
  have := lev_le_of_smax hord hsm (.e s t) (Finset.mem_union_left _ hst)
  exact hord.ep false true s t q' u this

theorem supp_of_hyp {lr : Bool × GA F Con Rol → ℕ} {S : Finset (GC F Con Rol)}
    {V : GA F Con Rol → Prop} (hsat : ∀ c ∈ S, c.sat V) {q' : PS Con Rol} {t : LT F}
    (hV : V (.p q' t)) (hsub : EqPred.Subsumed (hypC (.p q' t)) S) : SuppP lr S V (.p q' t) := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  have hdn' : ∀ b ∈ d.neg, b = .p q' t := fun b hb => by simpa [hypC] using hdn hb
  have hdp' : ∀ b ∈ d.pos, b = .p q' t := fun b hb => by simpa [hypC] using hdp hb
  obtain ⟨x, hx, -⟩ := hsat d hd (fun b hb => by rw [hdn' b hb]; exact hV)
  have hmem : MA.p q' t ∈ d.pos := hdp' x hx ▸ hx
  refine ⟨d, hd, ⟨hmem, fun b hb hne => absurd (hdp' b hb) hne, fun s t' h => ?_⟩,
    fun b hb => by rw [hdn' b hb]; exact hV, fun b hb hne => absurd (hdp' b hb) hne⟩
  exact absurd (hdn' _ h) (by simp)

/-- A covering clause gives a support in the child. -/
theorem supp_of_cover {lr : Bool × GA F Con Rol → ℕ} {S Su : Finset (GC F Con Rol)}
    {V Vp : GA F Con Rol → Prop} (hsatU : ∀ e ∈ Su, e.sat Vp) {c : GC F Con Rol} {a : GA F Con Rol}
    (hneg : ∀ b ∈ c.neg, Vp b) (hpos : ∀ b ∈ c.pos, b ≠ a → ¬ Vp b) {i : F}
    (htr : ∀ b, IsI b → (V b ↔ Vp (upA i b))) (hV : V (downA a)) {d : GC F Con Rol} (hd : d ∈ S)
    (hcov : CoversE Su lr i c a d) : SuppP lr S V (downA a) := by
  obtain ⟨hda, hdn, hdp⟩ := hcov
  refine ⟨d, hd, ⟨hda, fun b hb hne => (hdp b hb hne).2.2, fun s t hst => ?_⟩, fun b hb => ?_,
    fun b hb hne => ?_⟩
  · exact absurd (hdn _ hst).1 (by simp [IsI])
  · obtain ⟨hI, e, he, hen, hep⟩ := hdn b hb
    rw [htr b hI]
    obtain ⟨x, hx, hVx⟩ := hsatU e he (fun z hz => hneg z (hen hz))
    by_contra hno
    have hxb : x ≠ upA i b := fun h => hno (h ▸ hVx)
    obtain ⟨hxa, hxc⟩ := Finset.mem_erase.1 (hep (Finset.mem_erase.2 ⟨hxb, hx⟩))
    exact hpos x hxc hxa hVx
  · obtain ⟨hI, hup, -⟩ := hdp b hb hne
    rw [htr b hI]
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hup
    exact hpos _ h2 h1

theorem nfy_of {fr : F → ℕ} {nf : LT F → LT F} (hdec : ∀ u, trk fr (nf u) ≤ trk fr u) :
    nf (some .y) = some .y := by
  have := hdec (some .y)
  rcases h : nf (some .y) with _ | _ | j
  · rw [h] at this; simp [trk] at this
  · rfl
  · rw [h] at this; simp [trk] at this

theorem downA_upA (i : F) {a : GA F Con Rol} (ha : IsI a) (hs : ∀ q' t, a = .p q' t → ¬ SelfP q' t) :
    downA (upA i a) = a := by
  rcases a with ⟨s, t⟩ | ⟨q', t⟩
  · exact ha.elim
  · rcases q' with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | rfl
      | exact ha.elim
      | exact absurd trivial (hs _ _ rfl)

theorem upA_cases (i : F) {a : GA F Con Rol} (ha : IsI a)
    (hs : ∀ q' t, a = .p q' t → ¬ SelfP q' t) :
    ∃ q'' t'', upA i a = .p q'' t'' ∧ (t'' = none ∨ t'' = some (.f i)) ∧ ¬ SelfP q'' t'' := by
  rcases a with ⟨s, t⟩ | ⟨q', t⟩
  · exact ha.elim
  · rcases q' with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | exact ha.elim
      | exact absurd trivial (hs _ _ rfl)
      | exact ⟨_, _, rfl, by simp, by simp [SelfP]⟩

section Nodes

variable [Fintype F] {O : List (OClauseE F Con Rol)} {st : CS F Con Rol Ctx} {fr : F → ℕ}
  {lr : Ctx → Bool × GA F Con Rol → ℕ} {q : Ctx}

/-- Facts at the root. -/
theorem facts_root (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeOf st fr lr q [] = some (v, nf, J)) : Facts st fr lr q [] v nf J := by
  classical
  simp only [nodeOf, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have hex : ∃ nf J, LocalOK st fr lr q 0 (fun _ _ => False) nf J :=
    EqPred.pred_model (hsh.ord q) (fun c hc a b hab => (hsh.eqF q c hc a b hab).2.2)
      (fun c hc q' u h => absurd h (hsh.rootBody c hc q' u)) (hcl.eq q)
      (fun c hc hlev => by
        exfalso
        apply hsh.noBot
        have hn : c.neg = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
          absurd (hlev a (Finset.mem_union_left _ ha)) (Nat.not_lt_zero _))
        have hp : c.pos = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
          absurd (hlev a (Finset.mem_union_right _ ha)) (Nat.not_lt_zero _))
        have : c = PClause.bot := by cases c; simp_all [PClause.bot]
        exact this ▸ hc)
  have hspec := localM_spec st fr lr hex
  rw [h2] at hspec
  dsimp only at hspec
  obtain ⟨hidem, hdec, -, -, hsat, hsupp, hside⟩ := hspec
  have hnoY : ∀ c ∈ st.S q, ∀ a, MA.e a (some .y) ∉ c.neg ∪ c.pos := fun c hc a ha =>
    hsh.rootNoY c hc _ ha (Or.inr rfl)
  have hnfF : ∀ i, nf (some (.f i)) ≠ none := by
    intro i h
    rcases hside (some (.f i)) with h' | ⟨c, hc, a, ha⟩
    · rw [h'] at h; cases h
    · exact (hsh.eqF q c hc a _ ha).2.1 h
  have hnfx : nf none = none := by
    rcases hside none with h' | ⟨c, hc, a, ha⟩
    · exact h'
    · have h1 := hdec none
      have h2 := (hsh.eqF q c hc a _ ha).2.1
      rcases h3 : nf none with _ | _ | j
      · rfl
      · rw [h3] at ha; exact absurd ha (hnoY c hc a)
      · rw [h3] at h1; simp [trk] at h1
  refine ⟨hsat, fun q' t ht _ hJ => supp_to_suppP (hsh.ord q) (hsupp q' t (Nat.zero_le _) ht hJ),
    hidem, hnfx, nfy_of hdec, hnfF, fun _ => ⟨rfl, fun i h => ?_, fun q' u hu hJ =>
      hsupp q' u (Nat.zero_le _) hu hJ⟩, fun h => absurd rfl h, fun i p h => absurd h (by simp)⟩
  rcases hside (some (.f i)) with h' | ⟨c, hc, a, ha⟩
  · rw [h'] at h; cases h
  · rw [h] at ha; exact hnoY c hc a ha

/-- Facts at a child, from the facts at its parent. -/
theorem facts_child (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {i : F} {p : List F}
    {u v : Ctx} {nfp nf : LT F → LT F} {Jp J : PS Con Rol → LT F → Prop}
    (hp : nodeOf st fr lr q p = some (u, nfp, Jp)) (hfp : Facts st fr lr q p u nfp Jp)
    (h : nodeOf st fr lr q (i :: p) = some (v, nf, J)) : Facts st fr lr q (i :: p) v nf J := by
  classical
  obtain ⟨u', nfp', Jp', hp', hirr, -, hs, hloc⟩ := nodeOf_cons_eq st fr lr q h
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl, rfl⟩ := hp'
  have hvq : v ≠ q := fun h' => hsh.notTarget u i (h' ▸ hs)
  -- values at the parent
  let Vp := val nfp Jp
  have hupS : ∀ a : GA F Con Rol, IsI a → (∀ q' t, a = .p q' t → ¬ SelfP q' t) → Vp (upA i a) →
      SuppP (lr u) (st.S u) Vp (upA i a) := by
    intro a ha hns hV
    obtain ⟨q'', t'', he, ht, hns'⟩ := upA_cases i ha hns
    rw [he] at hV ⊢
    have hnf : nfp t'' = t'' := by rcases ht with rfl | rfl; exact hfp.nfx; exact hirr
    refine hfp.supp q'' t'' hnf hns' ?_
    have : Jp q'' (nfp t'') := hV
    rwa [hnf] at this
  -- the interface clauses of the child hold (Pred)
  have hint : ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, lev (trk fr) a < 2) →
      c.sat (val id (childJ i nfp Jp)) := by
    intro c hc hlev
    have hI : ∀ b ∈ c.neg ∪ c.pos, IsI b ∧ ∀ q' t, b = .p q' t → ¬ SelfP q' t := by
      intro b hb
      rcases b with ⟨s, t⟩ | ⟨q', t⟩
      · obtain ⟨hs1, hs2, hlt⟩ := hsh.eqF v c hc s t hb
        have hl : trk fr s < 2 := hlev _ hb
        exfalso
        rcases s with _ | _ | j
        · exact hs1 rfl
        · simp [trk] at hlt
        · simp [trk] at hl
      · have hl : trk fr t < 2 := hlev _ hb
        refine ⟨?_, fun q'' t' he => ?_⟩
        · rcases t with _ | _ | j
          · trivial
          · trivial
          · simp [trk] at hl
        · simp only [MA.p.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hsh.noSelf v c hc q' t hb
    intro hneg
    have hcore : ∀ a ∈ st.core v, Vp (upA i a) := by
      intro a ha
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.coreFact u i v hs a ha
      obtain ⟨x, hx, hVx⟩ := hfp.sat d hd (fun b hb => by have := hdn hb; simp [unitG] at this)
      have : x = upA i a := by simpa [unitG] using hdp hx
      exact this ▸ hVx
    have hshape : ∀ a ∈ c.neg ∪ st.core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact hI a (Finset.mem_union_left _ h')
      · exact hsh.coreI v hvq a h'
    have htrue : ∀ a ∈ c.neg ∪ st.core v, Vp (upA i a) := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · obtain ⟨hIa, hns⟩ := hI a (Finset.mem_union_left _ h')
        have := hneg a h'
        rcases a with ⟨s, t⟩ | ⟨q', t⟩
        · exact hIa.elim
        · exact this
      · exact hcore a h'
    let prem : GA F Con Rol → GC F Con Rol := fun a =>
      if h : SuppP (lr u) (st.S u) Vp (upA i a) then Classical.choose h else PClause.bot
    have hprem : ∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ PMax (lr u) (prem a) (upA i a) ∧
        (∀ b ∈ (prem a).neg, Vp b) ∧ ∀ b ∈ (prem a).pos, b ≠ upA i a → ¬ Vp b := by
      intro a ha
      have hS := hupS a (hshape a ha).1 (hshape a ha).2 (htrue a ha)
      have := Classical.choose_spec hS
      simp only [prem, dif_pos hS]
      exact this
    have hinj : Set.InjOn prem ↑(c.neg ∪ st.core v) := by
      intro a ha b hb hab
      have h1 := hprem a ha
      have h2 := hprem b hb
      have hup : upA i a = upA i b := by
        by_contra hne
        rw [hab] at h1
        exact h2.2.2.2 _ h1.2.1.1 hne (htrue a ha)
      rw [← downA_upA i (hshape a ha).1 (hshape a ha).2, hup,
        downA_upA i (hshape b hb).1 (hshape b hb).2]
    obtain ⟨d, hd, hdn, hdp⟩ := hcl.pred u i v hs c hc (fun a ha => (hI a ha).1) prem
      (fun a ha => ⟨(hprem a ha).1, (hprem a ha).2.1⟩) hinj
    obtain ⟨x, hx, hVx⟩ := hfp.sat d hd (fun b hb => by
      obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdn hb)
      exact (hprem a ha).2.2.1 b hba)
    rcases Finset.mem_union.1 (hdp hx) with h' | h'
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h'
      rw [Finset.mem_erase] at hxa
      exact absurd hVx ((hprem a ha).2.2.2 x hxa.2 hxa.1)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨hIb, -⟩ := hI b (Finset.mem_union_right _ hb)
      refine ⟨b, hb, ?_⟩
      rcases b with ⟨s, t⟩ | ⟨q', t⟩
      · exact hIb.elim
      · exact hVx
  have hex : ∃ nf J, LocalOK st fr lr v 2 (childJ i nfp Jp) nf J :=
    EqPred.pred_model (hsh.ord v) (fun c hc a b hab => (hsh.eqF v c hc a b hab).2.2)
      (fun c hc q' t ht => by
        have := hsh.bodyI v hvq c hc q' t ht
        rcases t with _ | _ | j
        · show 1 < 2; omega
        · show 0 < 2; omega
        · exact this.elim) (hcl.eq v) hint
  have hspec := localM_spec st fr lr hex
  rw [← hloc] at hspec
  dsimp only at hspec
  obtain ⟨hidem, hdec, hlow, hjint, hsat, hsupp, hside⟩ := hspec
  have hnfx : nf none = none := hlow none (by show 1 < 2; omega)
  have htr : ∀ b : GA F Con Rol, IsI b → (val nf J b ↔ Vp (upA i b)) := by
    intro b hb
    rcases b with ⟨s, t⟩ | ⟨q'', t⟩
    · exact hb.elim
    · have ht2 : trk fr t < 2 := by
        rcases t with _ | _ | j
        · show 1 < 2; omega
        · show 0 < 2; omega
        · exact hb.elim
      show J q'' (nf t) ↔ _
      rw [hlow t ht2]
      exact hjint q'' t ht2
  have hnfF : ∀ j, nf (some (.f j)) ≠ none := by
    intro j h'
    rcases hside (some (.f j)) with h'' | ⟨c, hc, a, ha⟩
    · rw [h''] at h'; cases h'
    · exact (hsh.eqF v c hc a _ ha).2.1 h'
  refine ⟨hsat, ?_, hidem, hnfx, nfy_of hdec, hnfF, fun h' => absurd h' (by simp),
    fun _ => hvq, fun i' p' he u' nfp' Jp' hp' q' t ht => ?_⟩
  swap
  · simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    exact hjint q' t ht
  intro q' t ht hns hJ
  by_cases hlt : trk fr t < 2
  · have hJ0 : childJ i nfp Jp q' t := (hjint q' t hlt).1 hJ
    have hVt : val nf J (.p q' t) := by show J q' (nf t); rw [ht]; exact hJ
    rcases t with _ | _ | j
    · rcases q' with B | R | R
      · obtain ⟨cp, hcp, hpm, hcb, hco⟩ := hupS (.p (.c B) none) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.c B) hpm
        rw [hs] at hv'; cases hv'
        rcases hsub with hsub | ⟨d, hd, hcov⟩
        · exact supp_of_hyp hsat hVt hsub
        · exact supp_of_cover hfp.sat hcb hco htr hVt hd hcov
      · exact absurd trivial hns
      · exact absurd trivial hns
    · rcases q' with B | R | R
      · obtain ⟨cp, hcp, hpm, -, -⟩ := hupS (.p (.c B) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        exact supp_of_hyp hsat hVt (hcl.rsucc u cp hcp B hpm i v hs)
      · obtain ⟨cp, hcp, hpm, hcb, hco⟩ := hupS (.p (.o R) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.i R) hpm
        rw [hs] at hv'; cases hv'
        rcases hsub with hsub | ⟨d, hd, hcov⟩
        · exact supp_of_hyp hsat hVt hsub
        · exact supp_of_cover hfp.sat hcb hco htr hVt hd hcov
      · obtain ⟨cp, hcp, hpm, hcb, hco⟩ := hupS (.p (.i R) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.o R) hpm
        rw [hs] at hv'; cases hv'
        rcases hsub with hsub | ⟨d, hd, hcov⟩
        · exact supp_of_hyp hsat hVt hsub
        · exact supp_of_cover hfp.sat hcb hco htr hVt hd hcov
    · simp [trk] at hlt
  · exact supp_to_suppP (hsh.ord v) (hsupp q' t (by omega) ht hJ)

theorem node_facts (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) :
    ∀ w v nf J, nodeOf st fr lr q w = some (v, nf, J) → Facts st fr lr q w v nf J
  | [], _, _, _, h => facts_root hcl hsh h
  | i :: p, v, nf, J, h => by
    obtain ⟨u, nfp, Jp, hp, -⟩ := nodeOf_cons_eq st fr lr q h
    exact facts_child hcl hsh hp (node_facts hcl hsh p u nfp Jp hp) h

end Nodes

/-! ## Ontology side conditions -/

/-- Guarded clauses with equality: bodies without Skolem terms, every
neighbour variable (also in equalities) joined to `x` by a body role atom. -/
def GuardedE (oc : OClauseE F Con Rol) : Prop :=
  (∀ a ∈ oc.body, a.hasF = false) ∧
    (∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → ∃ g ∈ oc.body, g.guards j) ∧
    ∀ p ∈ oc.heq ++ oc.hne, ∀ j, (p.1 = .z j ∨ p.2 = .z j) → ∃ g ∈ oc.body, g.guards j

/-- The term `t` of a head inequation of `oc` is created under `oc`'s body:
a neighbour variable, or a Skolem term with a clause of `O` whose body is
part of `oc`'s and whose single head atom is over `t`. -/
def Creates (O : List (OClauseE F Con Rol)) (oc : OClauseE F Con Rol) : OT F → Prop
  | .z _ => True
  | .f i => ∃ oc' ∈ O, (∀ a ∈ oc'.body, a ∈ oc.body) ∧ oc'.heq = [] ∧ oc'.hne = [] ∧
      ∃ a, oc'.head = [a] ∧ a.term? = some (.f i)

/-- Every head inequation comes with clauses creating both terms (KM's
clauses for `≥ n R.C`: `A(x) → R(x,f_k(x))`, `A(x) → C(f_k(x))`,
`A(x) → f_k(x) ≉ f_l(x)`). -/
def IneqOK (O : List (OClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ p ∈ oc.hne, Creates O oc p.1 ∧ Creates O oc p.2

/-! ## The global model -/

/-- The node a normal form denotes. -/
def gden (w : List F) : LT F → List F
  | none => w
  | some .y => w.tail
  | some (.f j) => j :: w

theorem lne1 (w : List F) (k : F) : w ≠ k :: w := by
  intro h; have := congrArg List.length h; simp only [List.length_cons] at this; omega

theorem lne2 (w : List F) (k i : F) : w ≠ k :: i :: w := by
  intro h; have := congrArg List.length h; simp only [List.length_cons] at this; omega

theorem gden_inj {w : List F} {a b : NT F} (ha : a = .y → w ≠ []) (hb : b = .y → w ≠ [])
    (h : gden w (some a) = gden w (some b)) : a = b := by
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · exfalso
    obtain ⟨k, p, rfl⟩ := List.exists_cons_of_ne_nil (ha rfl)
    simp only [gden, List.tail_cons] at h
    exact lne2 p j k h
  · exfalso
    obtain ⟨k, p, rfl⟩ := List.exists_cons_of_ne_nil (hb rfl)
    simp only [gden, List.tail_cons] at h
    exact lne2 p i k h.symm
  · simp only [gden, List.cons.injEq] at h; rw [h.1]

section Model

variable (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ) (q : Ctx)

def Alive (w : List F) : Prop := (nodeOf st fr lr q w).isSome = true

noncomputable def nodeJ (w : List F) : PS Con Rol → LT F → Prop :=
  match nodeOf st fr lr q w with
  | some (_, _, J) => J
  | none => fun _ _ => False

noncomputable def nodeNF (w : List F) : LT F → LT F :=
  match nodeOf st fr lr q w with
  | some (_, nf, _) => nf
  | none => id

def concG (B : Con) (w : List F) : Prop := nodeJ st fr lr q w (.c B) none

def roleG (R : Rol) (d e : List F) : Prop :=
  (∃ i, d = i :: e ∧ nodeJ st fr lr q d (.o R) (some .y)) ∨
    (∃ i, e = i :: d ∧ nodeJ st fr lr q e (.i R) (some .y))

/-- Global value of a local predicate atom over a normal form at `w`. -/
def gpred (w : List F) : PS Con Rol → LT F → Prop
  | .c B, n => concG st fr lr q B (gden w n)
  | .o R, n => roleG st fr lr q R w (gden w n)
  | .i R, n => roleG st fr lr q R (gden w n) w

def DomE := {w : List F // Alive st fr lr q w}

/-- The value of a normal form at `d`: its node, or `d` itself when it
denotes no node (no atom over it is true). -/
noncomputable def evN (d : DomE st fr lr q) (n : LT F) : DomE st fr lr q :=
  open Classical in if h : Alive st fr lr q (gden d.1 n) then ⟨_, h⟩ else d

/-- The model: Skolem terms denote the node of their normal form. -/
noncomputable def modelE : Interp F Con Rol (DomE st fr lr q) where
  conc B d := concG st fr lr q B d.1
  role R d e := roleG st fr lr q R d.1 e.1
  fn i d := evN st fr lr q d (nodeNF st fr lr q d.1 (some (.f i)))

def rootE : DomE st fr lr q := ⟨[], rfl⟩

/-- A normal form denotes a node. -/
def NOK (w : List F) (n : LT F) : Prop := Alive st fr lr q (gden w n) ∧ (n = some .y → w ≠ [])

variable {st fr lr q}

theorem nodeJ_of {w : List F} {v : Ctx} {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeOf st fr lr q w = some (v, nf, J)) : nodeJ st fr lr q w = J := by
  unfold nodeJ; rw [h]

theorem nodeNF_of {w : List F} {v : Ctx} {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeOf st fr lr q w = some (v, nf, J)) : nodeNF st fr lr q w = nf := by
  unfold nodeNF; rw [h]

theorem alive_iff {w : List F} :
    Alive st fr lr q w ↔ ∃ v nf J, nodeOf st fr lr q w = some (v, nf, J) := by
  unfold Alive
  constructor
  · intro h
    rcases hn : nodeOf st fr lr q w with _ | ⟨v, nf, J⟩
    · rw [hn] at h; simp at h
    · exact ⟨v, nf, J, rfl⟩
  · rintro ⟨v, nf, J, h⟩; rw [h]; rfl

theorem alive_tail {i : F} {w : List F} (h : Alive st fr lr q (i :: w)) : Alive st fr lr q w := by
  obtain ⟨v, nf, J, h⟩ := alive_iff.1 h
  obtain ⟨u, nfp, Jp, hp, -⟩ := nodeOf_cons_eq st fr lr q h
  exact alive_iff.2 ⟨u, nfp, Jp, hp⟩

theorem evN_val {d : DomE st fr lr q} {n : LT F} (h : Alive st fr lr q (gden d.1 n)) :
    (evN st fr lr q d n).1 = gden d.1 n := by
  classical
  unfold evN; rw [dif_pos h]

theorem selfP_some (q' : PS Con Rol) (n : NT F) : ¬ SelfP q' (some n) := by
  cases q' <;> simp [SelfP]

section Props

variable [Fintype F] {O : List (OClauseE F Con Rol)}

/-- Local and global values agree at every node. -/
theorem agreeG (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {w : List F} {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop} (h : nodeOf st fr lr q w = some (v, nf, J))
    {q' : PS Con Rol} {n : LT F} (hn : NOK st fr lr q w n) (hnf : nf n = n)
    (hns : ¬ SelfP q' n) : J q' n ↔ gpred st fr lr q w q' n := by
  rcases n with _ | _ | j
  · rcases q' with B | R | R
    · show J _ _ ↔ nodeJ st fr lr q w _ _
      rw [nodeJ_of h]
    · exact absurd trivial hns
    · exact absurd trivial hns
  · obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil (hn.2 rfl)
    obtain ⟨u, nfp, Jp, hp, -⟩ := nodeOf_cons_eq st fr lr q h
    have hfw := node_facts hcl hsh _ _ _ _ h
    have hfp := node_facts hcl hsh _ _ _ _ hp
    rcases q' with B | R | R
    · show J _ _ ↔ nodeJ st fr lr q p _ _
      rw [nodeJ_of hp, hfw.iface i p rfl u nfp Jp hp (.c B) (some .y) (by show 0 < 2; omega)]
      show Jp (.c B) (nfp none) ↔ _
      rw [hfp.nfx]
    · show J _ _ ↔ roleG st fr lr q R (i :: p) p
      unfold roleG
      rw [nodeJ_of h]
      constructor
      · intro hJ; exact Or.inl ⟨i, rfl, hJ⟩
      · rintro (⟨k, -, hJ⟩ | ⟨k, hk, -⟩)
        · exact hJ
        · exact absurd hk (lne2 p k i)
    · show J _ _ ↔ roleG st fr lr q R p (i :: p)
      unfold roleG
      rw [nodeJ_of h]
      constructor
      · intro hJ; exact Or.inr ⟨i, rfl, hJ⟩
      · rintro (⟨k, hk, -⟩ | ⟨k, -, hJ⟩)
        · exact absurd hk (lne2 p k i)
        · exact hJ
  · obtain ⟨v', nfc, Jc, hc⟩ := alive_iff.1 hn.1
    change nodeOf st fr lr q (j :: w) = _ at hc
    have hfc := node_facts hcl hsh _ _ _ _ hc
    have hif := hfc.iface j w rfl v nf J h
    rcases q' with B | R | R
    · show J _ _ ↔ nodeJ st fr lr q (j :: w) _ _
      rw [nodeJ_of hc, hif (.c B) none (by show 1 < 2; omega)]
      show J (.c B) _ ↔ J (.c B) (nf (some (.f j)))
      rw [hnf]
    · show J _ _ ↔ roleG st fr lr q R w (j :: w)
      unfold roleG
      rw [nodeJ_of hc, hif (.i R) (some .y) (by show 0 < 2; omega)]
      show J (.o R) _ ↔ (∃ k, w = k :: j :: w ∧ _) ∨ (∃ k, j :: w = k :: w ∧ J (.o R) (nf (some (.f j))))
      rw [hnf]
      constructor
      · intro hJ; exact Or.inr ⟨j, rfl, hJ⟩
      · rintro (⟨k, hk, -⟩ | ⟨k, -, hJ⟩)
        · exact absurd hk (lne2 w k j)
        · exact hJ
    · show J _ _ ↔ roleG st fr lr q R (j :: w) w
      unfold roleG
      rw [nodeJ_of hc, hif (.o R) (some .y) (by show 0 < 2; omega)]
      show J (.i R) _ ↔ (∃ k, j :: w = k :: w ∧ J (.i R) (nf (some (.f j)))) ∨ (∃ k, w = k :: j :: w ∧ _)
      rw [hnf]
      constructor
      · intro hJ; exact Or.inl ⟨j, rfl, hJ⟩
      · rintro (⟨k, -, hJ⟩ | ⟨k, hk, -⟩)
        · exact hJ
        · exact absurd hk (lne2 w k j)

/-- A true atom over an irreducible Skolem term makes its child a node. -/
theorem alive_of_true (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {w : List F} {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop} (h : nodeOf st fr lr q w = some (v, nf, J))
    {j : F} (hirr : nf (some (.f j)) = some (.f j)) {q' : PS Con Rol} (hJ : J q' (some (.f j))) :
    Alive st fr lr q (j :: w) := by
  classical
  have hf := node_facts hcl hsh _ _ _ _ h
  obtain ⟨c, hc, hpm, -, -⟩ := hf.supp q' _ hirr (selfP_some _ _) hJ
  obtain ⟨v', hv', -⟩ := hcl.succ v c hc j q' hpm
  have hcond : nf (some (.f j)) = some (.f j) ∧ ∃ q', J q' (some (.f j)) := ⟨hirr, q', hJ⟩
  unfold Alive
  simp only [nodeOf, h, if_pos hcond, hv', Option.isSome_some]

/-- The normal form of a Skolem term over which an atom is true denotes a
node. -/
theorem nok_of_true (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {w : List F} {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop} (h : nodeOf st fr lr q w = some (v, nf, J))
    {i : F} {q' : PS Con Rol} (hJ : J q' (nf (some (.f i)))) :
    NOK st fr lr q w (nf (some (.f i))) := by
  have hf := node_facts hcl hsh _ _ _ _ h
  have hw : Alive st fr lr q w := alive_iff.2 ⟨v, nf, J, h⟩
  rcases hn : nf (some (.f i)) with _ | _ | j
  · exact absurd hn (hf.nfF i)
  · have hne : w ≠ [] := by
      rintro rfl; exact (hf.root rfl).2.1 i hn
    refine ⟨?_, fun _ => hne⟩
    obtain ⟨k, p, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact alive_tail hw
  · have hirr : nf (some (.f j)) = some (.f j) := by rw [← hn]; exact hf.idem _
    rw [hn] at hJ
    exact ⟨alive_of_true hcl hsh h hirr hJ, fun h' => by cases h'⟩

end Props

/-! ## Neighbours -/

def Bound (w u : List F) : Prop := (∃ k, w = k :: u) ∨ (∃ k, u = k :: w)

open Classical in
noncomputable def nbrT (w u : List F) : NT F :=
  if ∃ k, w = k :: u then .y else
    match u with
    | i :: _ => .f i
    | [] => .y

theorem gden_nbrT {w u : List F} (hb : Bound w u) : gden w (some (nbrT w u)) = u := by
  classical
  unfold nbrT
  by_cases hp : ∃ k, w = k :: u
  · rw [if_pos hp]; obtain ⟨k, rfl⟩ := hp; rfl
  · rw [if_neg hp]
    rcases hb with h | ⟨k, rfl⟩
    · exact absurd h hp
    · rfl

theorem nbrT_cases {w u : List F} (hb : Bound w u) :
    (nbrT w u = .y ∧ ∃ k, w = k :: u) ∨ ∃ k, u = k :: w ∧ nbrT w u = .f k := by
  classical
  unfold nbrT
  by_cases hp : ∃ k, w = k :: u
  · rw [if_pos hp]; exact Or.inl ⟨rfl, hp⟩
  · rw [if_neg hp]
    rcases hb with h | ⟨k, rfl⟩
    · exact absurd h hp
    · exact Or.inr ⟨k, rfl, rfl⟩

section Check

variable [Fintype F] {O : List (OClauseE F Con Rol)}

theorem nbrT_facts (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {w u : List F} {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop} (h : nodeOf st fr lr q w = some (v, nf, J))
    (hb : Bound w u) (hu : Alive st fr lr q u) :
    nf (some (nbrT w u)) = some (nbrT w u) ∧ NOK st fr lr q w (some (nbrT w u)) := by
  have hf := node_facts hcl hsh _ _ _ _ h
  refine ⟨?_, by rw [gden_nbrT hb]; exact hu, fun hy => ?_⟩
  · rcases nbrT_cases hb with ⟨he, -⟩ | ⟨k, rfl, he⟩
    · rw [he]; exact hf.nfy
    · rw [he]
      obtain ⟨v', nfc, Jc, hc⟩ := alive_iff.1 hu
      obtain ⟨u', nfp, Jp, hp, hirr, -⟩ := nodeOf_cons_eq st fr lr q hc
      rw [h] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl, -⟩ := hp
      exact hirr
  · rcases nbrT_cases hb with ⟨-, k, rfl⟩ | ⟨k, rfl, he⟩
    · exact List.cons_ne_nil _ _
    · simp only [Option.some.injEq] at hy; rw [he] at hy; cases hy

/-- The predicate symbol and term of an instantiated atom. -/
def qOf : OA F Con Rol → PS Con Rol
  | .cx B => .c B
  | .cn B _ => .c B
  | .out R _ => .o R
  | .inn R _ => .i R

def tOf (σ : ℕ → NT F) : OA F Con Rol → LT F
  | .cx _ => none
  | .cn _ t => some (instT σ t)
  | .out _ t => some (instT σ t)
  | .inn _ t => some (instT σ t)

theorem instA_eq (σ : ℕ → NT F) (a : OA F Con Rol) : instA σ a = .p (qOf a) (tOf σ a) := by
  cases a <;> rfl

theorem not_self_of (σ : ℕ → NT F) (a : OA F Con Rol) : ¬ SelfP (qOf a) (tOf σ a) := by
  cases a <;> simp [qOf, tOf, SelfP]

theorem evalO_evN (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) (d : DomE st fr lr q)
    (e : ℕ → DomE st fr lr q) {v : Ctx} {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeOf st fr lr q d.1 = some (v, nf, J)) (t : OT F)
    (hz : ∀ j, t = .z j → Bound d.1 (e j).1) :
    evalO (modelE st fr lr q) d e t =
      evN st fr lr q d (nf (some (instT (fun j => nbrT d.1 (e j).1) t))) := by
  cases t with
  | z j =>
    obtain ⟨hnf, hok⟩ := nbrT_facts hcl hsh h (hz j rfl) (e j).2
    show e j = _
    simp only [instT]
    rw [hnf]
    apply Subtype.ext
    rw [evN_val hok.1, gden_nbrT (hz j rfl)]
  | f i =>
    show evN st fr lr q d (nodeNF st fr lr q d.1 (some (.f i))) = _
    rw [nodeNF_of h]; rfl

theorem holdsO_gpred (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) (d : DomE st fr lr q)
    (e : ℕ → DomE st fr lr q) {v : Ctx} {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeOf st fr lr q d.1 = some (v, nf, J)) (a : OA F Con Rol)
    (hz : ∀ j, a.term? = some (.z j) → Bound d.1 (e j).1)
    (hok : NOK st fr lr q d.1 (nf (tOf (fun j => nbrT d.1 (e j).1) a))) :
    holdsO (modelE st fr lr q) d e a ↔
      gpred st fr lr q d.1 (qOf a) (nf (tOf (fun j => nbrT d.1 (e j).1) a)) := by
  have hf := node_facts hcl hsh _ _ _ _ h
  cases a with
  | cx B =>
    show concG st fr lr q B d.1 ↔ concG st fr lr q B (gden d.1 (nf none))
    rw [hf.nfx]; rfl
  | cn B t =>
    have hv := evalO_evN hcl hsh d e h t (fun j hj => hz j (by rw [hj]; rfl))
    show concG st fr lr q B (evalO (modelE st fr lr q) d e t).1 ↔ _
    rw [hv, evN_val (show Alive st fr lr q (gden d.1 (nf (some (instT _ t)))) from hok.1)]; rfl
  | out R t =>
    have hv := evalO_evN hcl hsh d e h t (fun j hj => hz j (by rw [hj]; rfl))
    show roleG st fr lr q R d.1 (evalO (modelE st fr lr q) d e t).1 ↔ _
    rw [hv, evN_val (show Alive st fr lr q (gden d.1 (nf (some (instT _ t)))) from hok.1)]; rfl
  | inn R t =>
    have hv := evalO_evN hcl hsh d e h t (fun j hj => hz j (by rw [hj]; rfl))
    show roleG st fr lr q R (evalO (modelE st fr lr q) d e t).1 d.1 ↔ _
    rw [hv, evN_val (show Alive st fr lr q (gden d.1 (nf (some (instT _ t)))) from hok.1)]; rfl

theorem guard_bound (d : DomE st fr lr q) (e : ℕ → DomE st fr lr q) {g : OA F Con Rol} {j : ℕ}
    (hg : g.guards j) (hh : holdsO (modelE st fr lr q) d e g) : Bound d.1 (e j).1 := by
  cases g with
  | cx _ => exact hg.elim
  | cn _ _ => exact hg.elim
  | out R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
  | inn R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact Or.inr ⟨i, hi⟩
      · exact Or.inl ⟨i, hi⟩

omit [DecidableEq Con] [DecidableEq Rol] [Fintype F] in
theorem val_instQ (fr : F → ℕ) (σ : ℕ → NT F) (p : OT F × OT F) {nf : LT F → LT F}
    {J : PS Con Rol → LT F → Prop} :
    val nf J (instQ fr σ p) ↔ nf (some (instT σ p.1)) = nf (some (instT σ p.2)) := by
  simp only [instQ, EqFlat.ori]
  split_ifs
  · exact Iff.rfl
  · exact ⟨Eq.symm, Eq.symm⟩

/-- **The unfolding is a model of the ontology (equality as identity).** -/
theorem modelE_sat (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O) : ModelE (modelE st fr lr q) O := by
  classical
  intro oc hoc d e hbody
  obtain ⟨v, nf, J, hnode⟩ := alive_iff.1 d.2
  have hf := node_facts hcl hsh _ _ _ _ hnode
  obtain ⟨hnoF, hguard, hguardE⟩ := hg oc hoc
  let σ : ℕ → NT F := fun j => nbrT d.1 (e j).1
  have hbz : ∀ j, (∃ g ∈ oc.body, g.guards j) → Bound d.1 (e j).1 := by
    rintro j ⟨g, hgb, hgj⟩; exact guard_bound d e hgj (hbody g hgb)
  -- atoms without Skolem terms
  have hnoFt : ∀ a ∈ oc.body ++ oc.head, (∀ i, a.term? ≠ some (.f i)) →
      nf (tOf σ a) = tOf σ a ∧ NOK st fr lr q d.1 (tOf σ a) := by
    intro a ha hnf
    cases a with
    | cx B => exact ⟨hf.nfx, d.2, fun h => by cases h⟩
    | cn B t =>
      cases t with
      | z j => exact nbrT_facts hcl hsh hnode (hbz j (hguard _ ha j rfl)) (e j).2
      | f i => exact absurd rfl (hnf i)
    | out R t =>
      cases t with
      | z j => exact nbrT_facts hcl hsh hnode (hbz j (hguard _ ha j rfl)) (e j).2
      | f i => exact absurd rfl (hnf i)
    | inn R t =>
      cases t with
      | z j => exact nbrT_facts hcl hsh hnode (hbz j (hguard _ ha j rfl)) (e j).2
      | f i => exact absurd rfl (hnf i)
  have hbodyF : ∀ a ∈ oc.body, ∀ i, a.term? ≠ some (.f i) := by
    intro a ha i hi
    have := hnoF a ha
    simp [OA.hasF, hi] at this
  have hzof : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → Bound d.1 (e j).1 :=
    fun a ha j hj => hbz j (hguard a ha j hj)
  -- local truth of the body and supports
  have hbodyL : ∀ a ∈ oc.body, val nf J (instA σ a) := by
    intro a ha
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_left _ ha
    obtain ⟨hn, hok⟩ := hnoFt a hab (hbodyF a ha)
    rw [instA_eq]
    show J (qOf a) (nf (tOf σ a))
    rw [agreeG hcl hsh hnode (by rw [hn]; exact hok) (hf.idem _) (by rw [hn]; exact not_self_of σ a)]
    exact (holdsO_gpred hcl hsh d e hnode a (hzof a hab) (by rw [hn]; exact hok)).1 (hbody a ha)
  have hloc : ∀ oc' ∈ O, (∀ a ∈ oc'.body, a ∈ oc.body) →
      (∃ a ∈ oc'.head, val nf J (instA σ a)) ∨ (∃ p ∈ oc'.heq, val nf J (instQ fr σ p)) ∨
        (∃ p ∈ oc'.hne, ¬ val nf J (instQ fr σ p)) := by
    intro oc' hoc' hsub
    refine hyper_local (hcl.hyper v) (fun a => rfl) hf.sat hoc' σ (fun b hb => ?_) (fun b hb => ?_)
    · simp only [bodyA, List.mem_toFinset, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have ha' := hsub a ha
      have hab : a ∈ oc.body ++ oc.head := List.mem_append_left _ ha'
      obtain ⟨hn, -⟩ := hnoFt a hab (hbodyF a ha')
      have hV := hbodyL a ha'
      rw [instA_eq] at hV ⊢
      have hJ : J (qOf a) (tOf σ a) := by
        have : J (qOf a) (nf (tOf σ a)) := hV
        rwa [hn] at this
      exact hf.supp _ _ hn (not_self_of σ a) hJ
    · simp only [bodyA, List.mem_toFinset, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact hbodyL a (hsub a ha)
  -- values of equality terms
  have hterm : ∀ p ∈ oc.heq ++ oc.hne, ∀ t, (t = p.1 ∨ t = p.2) →
      evalO (modelE st fr lr q) d e t = evN st fr lr q d (nf (some (instT σ t))) := by
    intro p hp t ht
    refine evalO_evN hcl hsh d e hnode t (fun j hj => hbz j (hguardE p hp j ?_))
    rcases ht with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  rcases hloc oc hoc (fun a ha => ha) with ⟨a, ha, hV⟩ | ⟨p, hp, hV⟩ | ⟨p, hp, hV⟩
  · -- a head atom
    left
    refine ⟨a, ha, ?_⟩
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_right _ ha
    rw [instA_eq] at hV
    have hJ : J (qOf a) (nf (tOf σ a)) := hV
    have hok : NOK st fr lr q d.1 (nf (tOf σ a)) := by
      by_cases hF : ∃ i, a.term? = some (.f i)
      · obtain ⟨i, hi⟩ := hF
        have ht : tOf σ a = some (.f i) := by
          cases a with
          | cx B => cases hi
          | cn B t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl
          | out R t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl
          | inn R t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl
        rw [ht] at hJ ⊢
        exact nok_of_true hcl hsh hnode hJ
      · push Not at hF
        obtain ⟨hn, hok⟩ := hnoFt a hab hF
        rw [hn]; exact hok
    rw [holdsO_gpred hcl hsh d e hnode a (hzof a hab) hok]
    have hns : ¬ SelfP (qOf a) (nf (tOf σ a)) := by
      have hnfsome : ∀ n : NT F, nf (some n) ≠ none := by
        intro n; cases n
        · rw [hf.nfy]; simp
        · exact hf.nfF _
      cases a with
      | cx B => simp [qOf, SelfP]
      | cn B t => simp [qOf, SelfP]
      | out R t =>
        show ¬ SelfP (.o R) (nf (some (instT σ t)))
        obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 (hnfsome (instT σ t))
        rw [hn]; exact selfP_some _ _
      | inn R t =>
        show ¬ SelfP (.i R) (nf (some (instT σ t)))
        obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 (hnfsome (instT σ t))
        rw [hn]; exact selfP_some _ _
    exact (agreeG hcl hsh hnode hok (hf.idem _) hns).1 hJ
  · -- a head equation
    right; left
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_left _ hp
    rw [hterm p hp' p.1 (Or.inl rfl), hterm p hp' p.2 (Or.inr rfl)]
    have : nf (some (instT σ p.1)) = nf (some (instT σ p.2)) := (val_instQ fr σ p).1 hV
    rw [this]
  · -- a head inequation
    right; right
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_right _ hp
    rw [hterm p hp' p.1 (Or.inl rfl), hterm p hp' p.2 (Or.inr rfl)]
    have hne : nf (some (instT σ p.1)) ≠ nf (some (instT σ p.2)) :=
      fun h => hV ((val_instQ fr σ p).2 h)
    -- both sides denote nodes
    have hside : ∀ t, (t = p.1 ∨ t = p.2) → NOK st fr lr q d.1 (nf (some (instT σ t))) ∧
        nf (some (instT σ t)) ≠ none := by
      intro t ht
      have hcr : Creates O oc t := by
        rcases ht with rfl | rfl
        · exact (hineq oc hoc p hp).1
        · exact (hineq oc hoc p hp).2
      cases t with
      | z j =>
        have hb := hbz j (hguardE p hp' j (ht.elim (fun h => Or.inl h.symm)
          (fun h => Or.inr h.symm)))
        obtain ⟨hn, hok⟩ := nbrT_facts hcl hsh hnode hb (e j).2
        simp only [instT]
        rw [hn]; exact ⟨hok, by simp⟩
      | f i =>
        obtain ⟨oc', hoc', hsub, hheq, hhne, a', hhead, hterm'⟩ := hcr
        rcases hloc oc' hoc' hsub with ⟨a, ha, hV'⟩ | ⟨p', hp'', -⟩ | ⟨p', hp'', -⟩
        · rw [hhead, List.mem_singleton] at ha
          subst ha
          have ht : tOf σ a = some (.f i) := by
            cases a with
            | cx B => cases hterm'
            | cn B t => simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'; rfl
            | out R t => simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'; rfl
            | inn R t => simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'; rfl
          rw [instA_eq, ht] at hV'
          exact ⟨nok_of_true hcl hsh hnode hV', hf.nfF i⟩
        · rw [hheq] at hp''; cases hp''
        · rw [hhne] at hp''; cases hp''
    obtain ⟨h1, h1n⟩ := hside p.1 (Or.inl rfl)
    obtain ⟨h2, h2n⟩ := hside p.2 (Or.inr rfl)
    intro heq
    have := congrArg Subtype.val heq
    rw [evN_val h1.1, evN_val h2.1] at this
    rcases hn1 : nf (some (instT σ p.1)) with _ | a1
    · exact h1n hn1
    rcases hn2 : nf (some (instT σ p.2)) with _ | a2
    · exact h2n hn2
    rw [hn1, hn2] at this
    rw [hn1] at h1; rw [hn2] at h2
    have := gden_inj (fun h => h1.2 (by rw [h])) (fun h => h2.2 (by rw [h])) this
    exact hne (by rw [hn1, hn2, this])

/-- The root satisfies the core of the root context. -/
theorem modelE_core (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {A : Con}
    (hA : MA.p (.c A) none ∈ st.core q) : (modelE st fr lr q).conc A (rootE st fr lr q) := by
  obtain ⟨v, nf, J, h⟩ := alive_iff.1 (rootE st fr lr q).2
  change nodeOf st fr lr q [] = _ at h
  have hf := node_facts hcl hsh _ _ _ _ h
  have hvq := (hf.root rfl).1
  rw [← hvq] at hA
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.core v _ hA
  obtain ⟨x, hx, hVx⟩ := hf.sat d hd (fun b hb => by have := hdn hb; simp [unitG] at this)
  have : x = .p (.c A) none := by simpa [unitG] using hdp hx
  subst this
  show nodeJ st fr lr q [] _ _
  rw [nodeJ_of h]
  have : J (.c A) (nf none) := hVx
  rwa [hf.nfx] at this

/-- Readout at the root. -/
theorem modelE_readout (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) {B : Con}
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B) none →
      rk (lr q) (.p (.c B) none) < rk (lr q) a)
    (hunit : unitG (.p (.c B) none) ∉ st.S q) :
    ¬ (modelE st fr lr q).conc B (rootE st fr lr q) := by
  intro hB
  obtain ⟨v, nf, J, h⟩ := alive_iff.1 (rootE st fr lr q).2
  change nodeOf st fr lr q [] = _ at h
  have hf := node_facts hcl hsh _ _ _ _ h
  obtain ⟨hvq, -, hsupp⟩ := hf.root rfl
  rw [← hvq] at hmin hunit
  have hJ : J (.c B) none := by
    have : nodeJ st fr lr q [] (.c B) none := hB
    rwa [nodeJ_of h] at this
  obtain ⟨c, hc, hsm, -, -⟩ := hsupp (.c B) none hf.nfx hJ
  apply hunit
  have hpos : c.pos = {.p (.c B) none} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have h1 := hmin c hc b hb hne
      have h2 := hsm.2.2 b (mem_lits.2 (Or.inr hb)) hne
      omega
    · rintro rfl; exact hsm.1
  have hneg : c.neg = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro b hb
    rcases b with ⟨s, t⟩ | ⟨q', t⟩
    · have hle := lev_le_of_smax (hsh.ord v) hsm (.e s t) (Finset.mem_union_left _ hb)
      obtain ⟨hs1, -, hlt⟩ := hsh.eqF v c hc s t (Finset.mem_union_left _ hb)
      rcases s with _ | _ | j
      · exact hs1 rfl
      · simp [trk] at hlt
      · simp [lev, trk] at hle
    · exact hsh.rootBody c (hvq ▸ hc) q' t hb
  rcases c with ⟨cn, cp⟩
  simp only at hpos hneg
  subst hpos; subst hneg
  exact hc

/-- **Completeness with equality.** A closed context structure whose root
does not hold the empty clause has a model of the ontology (equality as
identity) in which the root's core holds at an element; a concept that is
rank-least among the root's head atoms is false there unless the root holds
its unit. -/
theorem completenessE (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), ModelE I O ∧
      (∀ A, MA.p (.c A) none ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B) none →
          rk (lr q) (.p (.c B) none) < rk (lr q) a) →
        unitG (.p (.c B) none) ∉ st.S q → ¬ I.conc B d :=
  ⟨DomE st fr lr q, modelE st fr lr q, rootE st fr lr q, modelE_sat hcl hsh hg hineq,
    fun _ hA => modelE_core hcl hsh hA, fun _ hmin hunit => modelE_readout hcl hsh hmin hunit⟩

end Check

end Model

/-! ## Exact readouts -/

section Readout

variable {D : Type} (I : Interp F Con Rol D)

/-- Value of a local term when `y` denotes `p` and `x` denotes `d`. -/
def evG (p d : D) : LT F → D
  | none => d
  | some .y => p
  | some (.f i) => I.fn i d

/-- Value of a local atom. -/
def holdsG (p d : D) : GA F Con Rol → Prop
  | .e s t => evG I p d s = evG I p d t
  | .p (.c B) t => I.conc B (evG I p d t)
  | .p (.o R) t => I.role R d (evG I p d t)
  | .p (.i R) t => I.role R (evG I p d t) d

end Readout

/-- A context clause is valid for the core `K`. -/
def ValidG (O : List (OClauseE F Con Rol)) (K : Finset (GA F Con Rol)) (c : GC F Con Rol) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), ModelE I O →
    ∀ p d : D, (∀ a ∈ K, holdsG I p d a) → c.sat (holdsG I p d)

def EntailsE (O : List (OClauseE F Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), ModelE I O → ∀ d, I.conc A d → I.conc B d

def UnsatE (O : List (OClauseE F Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), ModelE I O → ∀ d, ¬ I.conc A d

section Exact

variable [Fintype F] {O : List (OClauseE F Con Rol)} {st : CS F Con Rol Ctx} {fr : F → ℕ}
  {lr : Ctx → Bool × GA F Con Rol → ℕ} {q : Ctx}

/-- **Exact subsumption readout with equality.** For the query context `q`
of `A` (core `{A(x)}`), whose clauses are sound, and a concept `B` whose atom
is rank-least among the root's head atoms: `A ⊑ B` iff the unit `→ B(x)` is
in the root. -/
theorem entailsE_iff (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O) {A B : Con}
    (hcore : st.core q = {.p (.c A) none}) (hsound : ∀ c ∈ st.S q, ValidG O (st.core q) c)
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .p (.c B) none →
      rk (lr q) (.p (.c B) none) < rk (lr q) a) :
    EntailsE O A B ↔ unitG (.p (.c B) none) ∈ st.S q := by
  constructor
  · intro hent
    by_contra hno
    obtain ⟨D, I, d, hm, hA, hB⟩ := completenessE hcl hsh hg hineq
    exact hB B hmin hno (hent D I hm d (hA A (by rw [hcore]; simp)))
  · intro hu D I hm d hA
    obtain ⟨x, hx, hxt⟩ := hsound _ hu D I hm d d (fun a ha => by
      rw [hcore, Finset.mem_singleton] at ha; subst ha; exact hA) (fun b hb => by simp [unitG] at hb)
    simp only [unitG, Finset.mem_singleton] at hx
    subst hx
    exact hxt

/-- **Exact unsatisfiability readout with equality.** -/
theorem unsatE_iff (hcl : ClosedE O st fr lr) (hsh : PClause.bot ∉ st.S q → ShapeE st fr lr q)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O) {A : Con}
    (hcore : st.core q = {.p (.c A) none}) (hsound : ∀ c ∈ st.S q, ValidG O (st.core q) c) :
    UnsatE O A ↔ PClause.bot ∈ st.S q := by
  constructor
  · intro hun
    by_contra hno
    obtain ⟨D, I, d, hm, hA, -⟩ := completenessE hcl (hsh hno) hg hineq
    exact hun D I hm d (hA A (by rw [hcore]; simp))
  · intro hb D I hm d hA
    obtain ⟨x, hx, -⟩ := hsound _ hb D I hm d d (fun a ha => by
      rw [hcore, Finset.mem_singleton] at ha; subst ha; exact hA) (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx

end Exact

end ContextCalculus.CBAlg.EqGlobal
