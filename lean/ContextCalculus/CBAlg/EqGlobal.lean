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
      · obtain ⟨cp, hcp, hpm, -, -⟩ := hupS (.p (.c B) none) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.c B) hpm
        rw [hs] at hv'; cases hv'
        exact supp_of_hyp hsat hVt hsub
      · exact absurd trivial hns
      · exact absurd trivial hns
    · rcases q' with B | R | R
      · obtain ⟨cp, hcp, hpm, -, -⟩ := hupS (.p (.c B) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        exact supp_of_hyp hsat hVt (hcl.rsucc u cp hcp B hpm i v hs)
      · obtain ⟨cp, hcp, hpm, -, -⟩ := hupS (.p (.o R) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.i R) hpm
        rw [hs] at hv'; cases hv'
        exact supp_of_hyp hsat hVt hsub
      · obtain ⟨cp, hcp, hpm, -, -⟩ := hupS (.p (.i R) (some .y)) trivial
          (fun q'' t' he => by simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hns) hJ0
        obtain ⟨v', hv', hsub⟩ := hcl.succ u cp hcp i (.o R) hpm
        rw [hs] at hv'; cases hv'
        exact supp_of_hyp hsat hVt hsub
    · simp [trk] at hlt
  · exact supp_to_suppP (hsh.ord v) (hsupp q' t (by omega) ht hJ)

theorem node_facts (hcl : ClosedE O st fr lr) (hsh : ShapeE st fr lr q) :
    ∀ w v nf J, nodeOf st fr lr q w = some (v, nf, J) → Facts st fr lr q w v nf J
  | [], _, _, _, h => facts_root hcl hsh h
  | i :: p, v, nf, J, h => by
    obtain ⟨u, nfp, Jp, hp, -⟩ := nodeOf_cons_eq st fr lr q h
    exact facts_child hcl hsh hp (node_facts hcl hsh p u nfp Jp hp) h

end Nodes

end ContextCalculus.CBAlg.EqGlobal
