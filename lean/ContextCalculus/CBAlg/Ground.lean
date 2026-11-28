import ContextCalculus.CBAlg.Forest

/-!
# The nominal ground context for an ABox (equality-free, nominal-free TBox)

KM's `nominals` route (`KM_NOMINALS=1`, docs/NOMINALS-CB.md) keeps the
individuals of an ABox as constants: `ClassAssertion(C, a)` becomes the
ground unit `→ Q_C(a)` (with the definer clauses of `C`), and
`ObjectPropertyAssertion(R, a, b)` the ground unit `→ R(a, b)`.  All ground
inference happens in one distinguished context, the ground context `v_r`
(engine.rs, the nominal root context):

* Hyper with `σ(x) = o` for any individual `o`, and the neighbour variables
  sent to individuals or to the Skolem successors `f_k(o)`;
* Succ for a maximal atom over `f_i(o)`, with `σ = {x ↦ f_i(o), y ↦ o}`;
  the successor context is an ordinary context;
* Pred from such a successor back into the ground context;
* the offer of the individual's own labels `B(o)` to its successors
  (engine.rs `individual_labels_every_edge`, docs/NOMINALS-CB.md section 13).

When the TBox mentions no individual, no ordinary context derives a clause
with a ground atom, so r-Succ, r-Pred, Join and Nom never fire and the
ordinary contexts are those of the nominal-free calculus.  This file models
the ground context in that setting, without equality.

* Syntax: ground terms `GT` (`o`, `f_k(o)`), ground atoms `GA`, instances
  `instG` of ontology clauses at an individual.
* `ClosedGr`: closure of the ground context (with an ordinary context
  structure closed under `ClosedG`).
* `ground_complete`: a closed state whose ground context does not hold the
  empty clause has a model of the TBox and the ABox (the forest of
  `Forest.lean` with the ground context's candidate model at the roots).
* Rule soundness (`hyperG_valid`, `predG_valid`, `abox_valid`) and the exact
  readout `ground_consistent_iff`.
* `entailsA_iff`: with an ABox, `A ⊑ B` holds iff the ontology is
  inconsistent or the TBox alone entails `A ⊑ B` (disjoint union of models;
  the TBox is nominal-free and guarded).
-/

namespace ContextCalculus.CBAlg.Ground

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange

/-- Ground terms: an individual `o` or a Skolem successor `f_k(o)`. -/
inductive GT (F Ind : Type) where
  | i : Ind → GT F Ind
  | f : F → Ind → GT F Ind
deriving DecidableEq

/-- Ground atoms `B(t)` and `R(s, t)`. -/
inductive GA (F Con Rol Ind : Type) where
  | c : Con → GT F Ind → GA F Con Rol Ind
  | r : Rol → GT F Ind → GT F Ind → GA F Con Rol Ind
deriving DecidableEq

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-! ## Syntax -/

/-- Instance of an ontology atom at individual `o` (`σ(x) = o`). -/
def instG (o : Ind) (σ : ℕ → GT F Ind) : OA F Con Rol → GA F Con Rol Ind
  | .cx B => .c B (.i o)
  | .cn B (.z j) => .c B (σ j)
  | .cn B (.f k) => .c B (.f k o)
  | .out R (.z j) => .r R (.i o) (σ j)
  | .out R (.f k) => .r R (.i o) (.f k o)
  | .inn R (.z j) => .r R (σ j) (.i o)
  | .inn R (.f k) => .r R (.f k o) (.i o)

def instBodyG (o : Ind) (σ : ℕ → GT F Ind) (oc : OClause F Con Rol) :
    Finset (GA F Con Rol Ind) := (oc.body.map (instG o σ)).toFinset

def instHeadG (o : Ind) (σ : ℕ → GT F Ind) (oc : OClause F Con Rol) :
    Finset (GA F Con Rol Ind) := (oc.head.map (instG o σ)).toFinset

/-- The Pred substitution `{x ↦ f_i(o), y ↦ o}` on the interface atoms of a
successor of `f_i(o)`.  Non-interface atoms go to junk atoms. -/
def upG (o : Ind) (i : F) : LA F Con Rol → GA F Con Rol Ind
  | .cx B => .c B (.f i o)
  | .cn B .y => .c B (.i o)
  | .cn B (.f k) => .c B (.f k (o))
  | .out R .y => .r R (.f i o) (.i o)
  | .out R (.f k) => .r R (.f i o) (.f k o)
  | .inn R .y => .r R (.i o) (.f i o)
  | .inn R (.f k) => .r R (.f k o) (.f i o)

/-- Atoms over the successor term `f_i(o)` that Succ pushes. -/
def isFG (o : Ind) (i : F) : GA F Con Rol Ind → Bool
  | .c _ (.f k o') => decide (k = i ∧ o' = o)
  | .r _ (.i o') (.f k o'') => decide (o' = o ∧ k = i ∧ o'' = o)
  | .r _ (.f k o') (.i o'') => decide (o' = o ∧ k = i ∧ o'' = o)
  | _ => false

/-- The Succ substitution `{f_i(o) ↦ x, o ↦ y}`. -/
def downG : GA F Con Rol Ind → LA F Con Rol
  | .c B (.f _ _) => .cx B
  | .r R (.i _) (.f _ _) => .inn R .y
  | .r R (.f _ _) (.i _) => .out R .y
  | .c B (.i _) => .cx B
  | .r R _ _ => .out R .y

theorem upG_downG {o : Ind} {i : F} {a : GA F Con Rol Ind} (h : isFG o i a = true) :
    upG o i (downG a) = a := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o' | ⟨k, o'⟩
    · simp [isFG] at h
    · simp only [isFG, decide_eq_true_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · rcases s with o' | ⟨k, o'⟩ <;> rcases t with o'' | ⟨k', o''⟩
    · simp [isFG] at h
    · simp only [isFG, decide_eq_true_eq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · simp only [isFG, decide_eq_true_eq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · simp [isFG] at h

theorem downG_isV {o : Ind} {i : F} {a : GA F Con Rol Ind} (h : isFG o i a = true) :
    (downG a).isV = true := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o' | ⟨k, o'⟩
    · simp [isFG] at h
    · rfl
  · rcases s with o' | ⟨k, o'⟩ <;> rcases t with o'' | ⟨k', o''⟩
    · simp [isFG] at h
    · rfl
    · rfl
    · simp [isFG] at h

theorem upG_injOn (o : Ind) (i : F) {a b : LA F Con Rol} (ha : a.isV = true) (hb : b.isV = true)
    (h : upG o i a = upG o i b) : a = b := by
  rcases a with B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩ <;>
  rcases b with B' | ⟨B', n'⟩ | ⟨R', n'⟩ | ⟨R', n'⟩ <;>
  (try cases n) <;> (try cases n') <;> simp_all [upG, LA.isV]

/-- The local value at the root of `o`: the view of the ground context from
`x ↦ o`. -/
def viewG (Jr : GA F Con Rol Ind → Prop) (o : Ind) : LA F Con Rol → Prop
  | .cx B => Jr (.c B (.i o))
  | .cn B (.f k) => Jr (.c B (.f k o))
  | .out R (.f k) => Jr (.r R (.i o) (.f k o))
  | .inn R (.f k) => Jr (.r R (.f k o) (.i o))
  | _ => False

theorem viewG_up (Jr : GA F Con Rol Ind → Prop) (o : Ind) (i : F) {b : LA F Con Rol}
    (hb : b.isV = true) : viewG Jr o (up i b) ↔ Jr (upG o i b) := by
  rcases b with B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩ <;> (try cases n) <;>
    simp_all [up, upG, viewG, LA.isV]

theorem viewG_isF {Jr : GA F Con Rol Ind → Prop} {o : Ind} {i : F} {a : LA F Con Rol}
    (ha : a.isF i = true) (hJ : viewG Jr o a) :
    ∃ g, isFG o i g = true ∧ Jr g := by
  rcases a with B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩ <;> (try cases n) <;>
    simp_all [LA.isF, viewG]
  · exact ⟨_, by simp [isFG], hJ⟩
  · exact ⟨_, by simp [isFG], hJ⟩
  · exact ⟨_, by simp [isFG], hJ⟩

/-! ## Ground clauses and the closure of the ground context -/

abbrev GC (F Con Rol Ind : Type) := PClause (GA F Con Rol Ind)

def SubG (c : GC F Con Rol Ind) (S : Finset (GC F Con Rol Ind)) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

def MaxG (lt : GA F Con Rol Ind → GA F Con Rol Ind → Prop) (c : GC F Con Rol Ind)
    (a : GA F Con Rol Ind) : Prop :=
  a ∈ c.pos ∧ ∀ b ∈ c.pos, ¬ lt a b

def SuppG (lt : GA F Con Rol Ind → GA F Con Rol Ind → Prop) (S : Finset (GC F Con Rol Ind))
    (J : GA F Con Rol Ind → Prop) (a : GA F Con Rol Ind) : Prop :=
  ∃ c ∈ S, MaxG lt c a ∧ (∀ b ∈ c.neg, J b) ∧ ∀ b ∈ c.pos, b ≠ a → ¬ J b

def unitG (a : GA F Con Rol Ind) : GC F Con Rol Ind := ⟨∅, {a}⟩

def hyperResG (o : Ind) (σ : ℕ → GT F Ind) (oc : OClause F Con Rol)
    (prem : GA F Con Rol Ind → GC F Con Rol Ind) : GC F Con Rol Ind :=
  ⟨(instBodyG o σ oc).biUnion (fun a => (prem a).neg),
    (instBodyG o σ oc).biUnion (fun a => (prem a).pos.erase a) ∪ instHeadG o σ oc⟩

def predResG (o : Ind) (i : F) (c : PClause (LA F Con Rol)) (K : Finset (LA F Con Rol))
    (prem : LA F Con Rol → GC F Con Rol Ind) : GC F Con Rol Ind :=
  ⟨(c.neg ∪ K).biUnion (fun a => (prem a).neg),
    (c.neg ∪ K).biUnion (fun a => (prem a).pos.erase (upG o i a)) ∪ c.pos.image (upG o i)⟩

/-- A covering clause in the successor of `f_i(o)` for a ground clause `c`
with maximal atom `a` over `f_i(o)` (`SuccCovers` with the ground context as
the parent). -/
def CoverG (ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop) (S : Finset (GC F Con Rol Ind))
    (o : Ind) (i : F) (v : Ctx) (c : GC F Con Rol Ind) (a : GA F Con Rol Ind)
    (d : PClause (LA F Con Rol)) : Prop :=
  (∀ b ∈ d.neg, b.isV = true ∧ ∃ e ∈ S, MaxG ordG e (upG o i b) ∧ e.neg ⊆ c.neg ∧
      e.pos.erase (upG o i b) ⊆ c.pos.erase a) ∧
  (∀ b ∈ d.pos, b ≠ downG a → b.isV = true ∧ upG o i b ∈ c.pos.erase a) ∧
  (∀ b ∈ d.pos, b ≠ downG a → ¬ ordC v (downG a) b)

/-- The ground context: its clauses and the successor of every `f_i(o)`. -/
structure GState (F Con Rol Ind Ctx : Type) where
  S : Finset (GC F Con Rol Ind)
  succ : Ind → F → Option Ctx

/-- Closure of the ground context modulo subsumption, next to the ordinary
contexts `st`. -/
structure ClosedGr (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind))
    (st : CState F Con Rol Ctx) (ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (g : GState F Con Rol Ind Ctx) (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop) :
    Prop where
  abox : ∀ a ∈ A, SubG (unitG a) g.S
  hyper : ∀ o, ∀ oc ∈ O, ∀ (σ : ℕ → GT F Ind) (prem : GA F Con Rol Ind → GC F Con Rol Ind),
    (∀ a ∈ instBodyG o σ oc, prem a ∈ g.S ∧ MaxG ordG (prem a) a) →
    Set.InjOn prem ↑(instBodyG o σ oc) → SubG (hyperResG o σ oc prem) g.S
  succ : ∀ c ∈ g.S, ∀ o i (a : GA F Con Rol Ind), isFG o i a = true → MaxG ordG c a →
    ∃ v, g.succ o i = some v ∧ ∃ d ∈ st.S v, CoverG ordC ordG g.S o i v c a d
  offer : ∀ c ∈ g.S, ∀ (o : Ind) (B : Con), MaxG ordG c (.c B (.i o)) → ∀ i v,
    g.succ o i = some v → Subsumed (hyp (.cn B .y)) (st.S v)
  pred : ∀ o i v, g.succ o i = some v → ∀ c ∈ st.S v,
    (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → GC F Con Rol Ind,
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ g.S ∧ MaxG ordG (prem a) (upG o i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) →
    SubG (predResG o i c (st.core v) prem) g.S
  coreFact : ∀ o i v, g.succ o i = some v → ∀ a ∈ st.core v, SubG (unitG (upG o i a)) g.S

/-- Shape of the ground context: no bodies (nothing is sent into it without
TBox nominals), no empty clause, an injective rank extending the order. -/
structure ShapeGr (g : GState F Con Rol Ind Ctx)
    (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop) (rkG : GA F Con Rol Ind → ℕ) : Prop where
  body : ∀ c ∈ g.S, c.neg = ∅
  noBot : PClause.bot ∉ g.S
  irrefl : ∀ a, ¬ ordG a a
  rkInj : Function.Injective rkG
  ordOK : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b

/-! ## The candidate model of the ground context -/

section Model

variable {g : GState F Con Rol Ind Ctx} {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop}
  {rkG : GA F Con Rol Ind → ℕ}

/-- The ground context's candidate model. -/
noncomputable def Jr (g : GState F Con Rol Ind Ctx) (rkG : GA F Con Rol Ind → ℕ) :
    GA F Con Rol Ind → Prop :=
  ItrueOver rkG g.S (fun _ => False) (fun _ => False)

theorem jr_sat (hsh : ShapeGr g ordG rkG) : ∀ c ∈ g.S, c.sat (Jr g rkG) := by
  classical
  intro c hc _
  by_contra hpos
  push Not at hpos
  have hne : c.pos.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hsh.noBot
    have : c = PClause.bot := by
      rcases c with ⟨n, p⟩
      simp only at h
      have hn := hsh.body _ hc
      simp only at hn
      subst h; subst hn; rfl
    exact this ▸ hc
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c.pos rkG hne
  apply hpos m hm
  unfold Jr
  rw [ItrueOver_def]
  refine Or.inr ⟨not_false, c, hc, ⟨hm, by simp [hsh.body c hc], fun b hb hne => ?_⟩,
    by simp [hsh.body c hc], fun b hb _ => hpos b hb⟩
  have hbp : b ∈ c.pos := by
    rcases mem_lits.1 hb with h | h
    · simp [hsh.body c hc] at h
    · exact h
  exact lt_of_le_of_ne (hmax b hbp) (fun h => hne (hsh.rkInj h))

theorem jr_supp (hsh : ShapeGr g ordG rkG) {a : GA F Con Rol Ind} (ha : Jr g rkG a) :
    SuppG ordG g.S (Jr g rkG) a := by
  unfold Jr at ha
  rw [ItrueOver_def] at ha
  rcases ha with ⟨h, _⟩ | ⟨_, c, hc, hsm, hneg, hpos⟩
  · exact h.elim
  refine ⟨c, hc, ⟨hsm.1, fun b hb hab => ?_⟩, hneg, hpos⟩
  have hba : b ≠ a := by rintro rfl; exact hsh.irrefl _ hab
  have h1 := hsh.ordOK c hc a hsm.1 b hb hab
  have h2 := hsm.2.2 b (mem_lits.2 (Or.inr hb)) hba
  omega

theorem suppG_inj {lt : GA F Con Rol Ind → GA F Con Rol Ind → Prop} {J : GA F Con Rol Ind → Prop}
    {a b : GA F Con Rol Ind} {ca cb : GC F Con Rol Ind}
    (ha : MaxG lt ca a ∧ (∀ b ∈ ca.neg, J b) ∧ ∀ b' ∈ ca.pos, b' ≠ a → ¬ J b')
    (hb : MaxG lt cb b) (hJb : J b) (heq : ca = cb) : a = b := by
  by_contra hne
  subst heq
  exact ha.2.2 b hb.1 (Ne.symm hne) hJb

theorem jr_unit (hsh : ShapeGr g ordG rkG) {a : GA F Con Rol Ind} (h : SubG (unitG a) g.S) :
    Jr g rkG a := by
  obtain ⟨d, hd, hdn, hdp⟩ := h
  obtain ⟨x, hx, hJx⟩ := jr_sat hsh d hd (fun b hb => by have := hdn hb; simp [unitG] at this)
  have : x = a := by simpa [unitG] using hdp hx
  exact this ▸ hJx

end Model

/-! ## Completeness -/

section Complete

variable {O : List (OClause F Con Rol)} {A : List (GA F Con Rol Ind)}
  {st : CState F Con Rol Ctx} {ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop}
  {rk : Ctx → LA F Con Rol → ℕ}
  {g : GState F Con Rol Ind Ctx} {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop}
  {rkG : GA F Con Rol Ind → ℕ}

/-- Every ground instance with a true body has a true head atom (Hyper). -/
theorem jr_inst (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG) :
    ∀ o, ∀ oc ∈ O, ∀ σ : ℕ → GT F Ind, (∀ a ∈ instBodyG o σ oc, Jr g rkG a) →
      ∃ a ∈ instHeadG o σ oc, Jr g rkG a := by
  classical
  intro o oc hoc σ hbody
  let prem : GA F Con Rol Ind → GC F Con Rol Ind := fun a =>
    if h : Jr g rkG a then Classical.choose (jr_supp hsh h) else PClause.bot
  have hprem : ∀ a, (h : Jr g rkG a) → prem a ∈ g.S ∧ MaxG ordG (prem a) a ∧
      (∀ b ∈ (prem a).neg, Jr g rkG b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ Jr g rkG b := by
    intro a h
    have := Classical.choose_spec (jr_supp hsh h)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(instBodyG o σ oc) := by
    intro a ha b hb hab
    exact suppG_inj (hprem a (hbody a ha)).2 (hprem b (hbody b hb)).2.1 (hbody b hb) hab
  obtain ⟨d, hd, hdneg, hdpos⟩ := hcl.hyper o oc hoc σ prem
    (fun a ha => ⟨(hprem a (hbody a ha)).1, (hprem a (hbody a ha)).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := jr_sat hsh d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdneg hb)
    exact (hprem a (hbody a ha)).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdpos hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a (hbody a ha)).2.2.2 x hxa.2 hxa.1)
  · exact ⟨x, h, hJx⟩

/-- Interface clauses of a successor of `f_i(o)` hold under the ground
context's values (Pred into the ground context). -/
theorem jr_iface (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG)
    (coreV : ∀ o i v, g.succ o i = some v → ∀ a ∈ st.core v, a.isV = true)
    {o : Ind} {i : F} {v : Ctx} (hs : g.succ o i = some v) :
    ∀ c ∈ st.S v, (∀ a ∈ lits c, a.isV = true) → c.sat (fun a => Jr g rkG (upG o i a)) := by
  classical
  intro c hc hall hbody
  have hcore : ∀ a ∈ st.core v, Jr g rkG (upG o i a) :=
    fun a ha => jr_unit hsh (hcl.coreFact o i v hs a ha)
  have htrue : ∀ a ∈ c.neg ∪ st.core v, Jr g rkG (upG o i a) := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hbody a h
    · exact hcore a h
  have hVall : ∀ a ∈ c.neg ∪ st.core v, a.isV = true := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hall a (mem_lits.2 (Or.inl h))
    · exact coreV o i v hs a h
  let prem : LA F Con Rol → GC F Con Rol Ind := fun a =>
    if h : Jr g rkG (upG o i a) then Classical.choose (jr_supp hsh h) else PClause.bot
  have hprem : ∀ a, (h : Jr g rkG (upG o i a)) → prem a ∈ g.S ∧
      MaxG ordG (prem a) (upG o i a) ∧ (∀ b ∈ (prem a).neg, Jr g rkG b) ∧
      ∀ b ∈ (prem a).pos, b ≠ upG o i a → ¬ Jr g rkG b := by
    intro a h
    have := Classical.choose_spec (jr_supp hsh h)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(c.neg ∪ st.core v) := by
    intro a ha b hb hab
    exact upG_injOn o i (hVall a ha) (hVall b hb)
      (suppG_inj (hprem a (htrue a ha)).2 (hprem b (htrue b hb)).2.1 (htrue b hb) hab)
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.pred o i v hs c hc
    (fun a ha => hall a (mem_lits.2 (Or.inl ha))) (fun a ha => hall a (mem_lits.2 (Or.inr ha)))
    prem (fun a ha => ⟨(hprem a (htrue a ha)).1, (hprem a (htrue a ha)).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := jr_sat hsh d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdn hb)
    exact (hprem a (htrue a ha)).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a (htrue a ha)).2.2.2 x hxa.2 hxa.1)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact ⟨b, hb, hJx⟩

/-- A covering clause gives the successor a support for `down a`. -/
theorem jr_covers (hsh : ShapeGr g ordG rkG) {o : Ind} {i : F} {v : Ctx}
    {Jc : LA F Con Rol → Prop} (hirr : ∀ a, ¬ ordC v a a)
    (hsatc : ∀ c ∈ st.S v, c.sat Jc) (hJc : ∀ b, b.isV = true → (Jc b ↔ Jr g rkG (upG o i b)))
    {c : GC F Con Rol Ind} {d : PClause (LA F Con Rol)} {a : GA F Con Rol Ind}
    (hcn : ∀ b ∈ c.neg, Jr g rkG b) (hcp : ∀ b ∈ c.pos, b ≠ a → ¬ Jr g rkG b)
    (hd : d ∈ st.S v) (hcov : CoverG ordC ordG g.S o i v c a d) :
    Supp (ordC v) (st.S v) Jc (downG a) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hcov
  have hrest : ∀ x ∈ c.pos.erase a, ¬ Jr g rkG x := fun x hx =>
    hcp x (Finset.mem_erase.1 hx).2 (Finset.mem_erase.1 hx).1
  have hbody : ∀ b ∈ d.neg, Jc b := by
    intro b hb
    obtain ⟨hV, e, he, -, hen, hep⟩ := h1 b hb
    obtain ⟨x, hx, hJx⟩ := jr_sat hsh e he (fun y hy => hcn y (hen hy))
    by_cases hxb : x = upG o i b
    · exact (hJc b hV).2 (hxb ▸ hJx)
    · exact absurd hJx (hrest x (hep (Finset.mem_erase.2 ⟨hxb, hx⟩)))
  have hoth : ∀ b ∈ d.pos, b ≠ downG a → ¬ Jc b := fun b hb hne hJ =>
    hrest _ (h2 b hb hne).2 ((hJc b (h2 b hb hne).1).1 hJ)
  obtain ⟨x, hx, hJx⟩ := hsatc d hd hbody
  have hxa : x = downG a := by
    by_contra hne; exact hoth x hx hne hJx
  subst hxa
  refine ⟨d, hd, ⟨hx, fun b hb => ?_⟩, hbody, hoth⟩
  by_cases hb' : b = downG a
  · subst hb'; exact hirr _
  · exact h3 b hb hb'

/-- Delivery from the ground context to a successor of `f_i(o)`. -/
theorem jr_deliver (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG)
    {o : Ind} {i : F} {v : Ctx} (hs : g.succ o i = some v)
    {Jc : LA F Con Rol → Prop} (hirr : ∀ a, ¬ ordC v a a)
    (hsatc : ∀ c ∈ st.S v, c.sat Jc) (hJc : ∀ b, b.isV = true → (Jc b ↔ Jr g rkG (upG o i b)))
    {a : LA F Con Rol} (ha : a.isV = true) (hJa : Jc a) :
    Supp (ordC v) (st.S v) Jc a := by
  have hJ := (hJc a ha).1 hJa
  obtain ⟨c, hc, hmax, hcn, hcp⟩ := jr_supp hsh hJ
  have viaSucc : isFG o i (upG o i a) = true → downG (upG o i a) = a →
      Supp (ordC v) (st.S v) Jc a := by
    intro hF hdu
    obtain ⟨v', hv', d, hd, hcov⟩ := hcl.succ c hc o i (upG o i a) hF hmax
    rw [hs] at hv'; cases hv'
    have := jr_covers hsh hirr hsatc hJc hcn hcp hd hcov
    rwa [hdu] at this
  rcases a with B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩
  · exact viaSucc (by simp [upG, isFG]) rfl
  · cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact supp_of_hyp hirr hsatc hJa (hcl.offer c hc o B hmax i v hs)
  · cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [upG, isFG]) rfl
  · cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [upG, isFG]) rfl

/-- The role atoms between individuals. -/
def riG (Jr : GA F Con Rol Ind → Prop) (R : Rol) (o o' : Ind) : Prop := Jr (.r R (.i o) (.i o'))

/-- The ground substitution of a root's neighbours. -/
def gsub (o : Ind) (σ : ℕ → F ⊕ Ind) : ℕ → GT F Ind := fun j =>
  match σ j with
  | .inl k => .f k o
  | .inr o' => .i o'

theorem rval_viewG (J : GA F Con Rol Ind → Prop) (o : Ind) (σ : ℕ → F ⊕ Ind) (a : OA F Con Rol) :
    rval (viewG J) (riG J) o σ a ↔ J (instG o (gsub o σ) a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · rfl
  · rcases t with j | k
    · simp only [rval, instG, gsub]; cases σ j <;> rfl
    · rfl
  · rcases t with j | k
    · simp only [rval, instG, gsub]; cases σ j <;> rfl
    · rfl
  · rcases t with j | k
    · simp only [rval, instG, gsub]; cases σ j <;> rfl
    · rfl

/-- The ordinary contexts that the forest uses satisfy the shape
conditions of `Completeness.Shape` below the root. -/
structure ShapeT (st : CState F Con Rol Ctx) (ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (rk : Ctx → LA F Con Rol → ℕ) (T : Ctx → Prop) : Prop where
  tgt : ∀ u i v, st.succ u i = some v → T v
  bodyV : ∀ v, T v → ∀ c ∈ st.S v, ∀ a ∈ c.neg, a.isV = true
  coreV : ∀ v, T v → ∀ a ∈ st.core v, a.isV = true
  irrefl : ∀ v a, ¬ ordC v a a
  rkInj : ∀ v, T v → Function.Injective (rk v)
  ordOK : ∀ v, T v → ∀ c ∈ st.S v, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordC v a b → rk v a < rk v b
  lower : ∀ v, T v → LowerSet (rk v) (fun a => a.isV = true)

theorem forestOK_of (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v) :
    ForestOK O st ordC rk g.succ (viewG (Jr g rkG)) (riG (Jr g rkG)) T where
  closed := hclo
  tgt0 := tgt0
  tgt := hT.tgt
  bodyV := hT.bodyV
  coreV := hT.coreV
  irrefl := hT.irrefl
  rkInj := hT.rkInj
  ordOK := hT.ordOK
  lower := hT.lower
  iface0 := by
    intro o i v hs c hc hall
    have := jr_iface hcl hsh (fun o i v hs => hT.coreV v (tgt0 o i v hs)) hs c hc hall
    intro hb
    obtain ⟨x, hx, hJx⟩ := this (fun b hb' => (viewG_up _ o i (hall b (mem_lits.2 (Or.inl hb')))).1
      (hb b hb'))
    exact ⟨x, hx, (viewG_up _ o i (hall x (mem_lits.2 (Or.inr hx)))).2 hJx⟩
  deliv0 := by
    intro o i v hs Jc hsatc hJc a ha hJa
    exact jr_deliver hcl hsh hs (hT.irrefl v) hsatc
      (fun b hb => (hJc b hb).trans (viewG_up _ o i hb)) ha hJa
  alive0 := by
    intro o i a ha hJ
    obtain ⟨x, hx, hJx⟩ := viewG_isF ha hJ
    obtain ⟨c, hc, hmax, -, -⟩ := jr_supp hsh hJx
    obtain ⟨v, hv, -⟩ := hcl.succ c hc o i x hx hmax
    rw [hv]; rfl

/-! ## Semantics with individuals -/

/-- Value of a ground term. -/
def evG {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) : GT F Ind → D
  | .i o => ind o
  | .f k o => I.fn k (ind o)

/-- Truth of a ground atom. -/
def holdsG {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) : GA F Con Rol Ind → Prop
  | .c B t => I.conc B (evG I ind t)
  | .r R s t => I.role R (evG I ind s) (evG I ind t)

/-- A model of the TBox clauses `O` and the ABox facts `A`. -/
def ModelA {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) (O : List (OClause F Con Rol))
    (A : List (GA F Con Rol Ind)) : Prop :=
  Model I O ∧ ∀ a ∈ A, holdsG I ind a

def ConsistentA (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A

def EntailsA (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind)) (B C : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A →
    ∀ d, I.conc B d → I.conc C d

/-- A ground clause holds in every model of the TBox and the ABox. -/
def ValidG (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind)) (c : GC F Con Rol Ind) :
    Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A → c.sat (holdsG I ind)

/-- ABox facts over individuals only. -/
def IndAtom : GA F Con Rol Ind → Prop
  | .c _ (.i _) => True
  | .r _ (.i _) (.i _) => True
  | _ => False

/-- **Completeness of the ground context.**  If the ground context and the
ordinary contexts are closed and the ground context does not hold the empty
clause, the TBox and the ABox have a model. -/
theorem ground_complete (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hg : ∀ oc ∈ O, oc.Guarded) (hA : ∀ a ∈ A, IndAtom a) :
    ConsistentA O A := by
  classical
  have hok := forestOK_of hcl hsh hclo hT tgt0
  refine ⟨_, forest st rk g.succ (viewG (Jr g rkG)) (riG (Jr g rkG)),
    rootF st rk g.succ (viewG (Jr g rkG)), forest_model hok hg ?_, ?_⟩
  · intro o oc hoc σ hbody
    obtain ⟨x, hx, hJx⟩ := jr_inst hcl hsh o oc hoc (gsub o σ) (by
      intro x hx
      simp only [instBodyG, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact (rval_viewG _ o σ a).1 (hbody a ha))
    simp only [instHeadG, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, (rval_viewG _ o σ a).2 hJx⟩
  · intro a ha
    have hJ := jr_unit hsh (hcl.abox a ha)
    have hI := hA a ha
    rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
    · rcases t with o | ⟨k, o⟩
      · exact (forest_conc_root o B).2 hJ
      · exact hI.elim
    · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
      · exact (forest_role_root R o o').2 hJ
      · exact hI.elim
      · exact hI.elim
      · exact hI.elim

/-- Exact readout of consistency: with every ground clause sound, the
ontology is consistent iff the ground context does not hold the empty
clause. -/
theorem ground_consistent_iff (hcl : ClosedGr O A st ordC g ordG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hg : ∀ oc ∈ O, oc.Guarded) (hA : ∀ a ∈ A, IndAtom a)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidG O A c) :
    ConsistentA O A ↔ PClause.bot ∉ g.S := by
  constructor
  · rintro ⟨D, I, ind, hM⟩ hbot
    exact PClause.not_sat_bot _ (hval _ hbot D I ind hM)
  · intro hnb
    exact ground_complete hcl ⟨hbody, hnb, hirr, hinj, hord⟩ hclo hT tgt0 hg hA

end Complete

/-! ## Soundness of the ground rules -/

section Sound

variable {O : List (OClause F Con Rol)} {A : List (GA F Con Rol Ind)}

theorem holdsG_inst {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) (o : Ind)
    (σ : ℕ → GT F Ind) (a : OA F Con Rol) :
    holdsG I ind (instG o σ a) ↔ holdsO I (ind o) (fun j => evG I ind (σ j)) a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩ <;> (try cases t) <;> rfl

/-- ABox units are sound. -/
theorem abox_valid {a : GA F Con Rol Ind} (ha : a ∈ A) : ValidG O A (unitG a) := by
  intro D I ind hM _
  exact ⟨a, by simp [unitG], hM.2 a ha⟩

/-- Hyper in the ground context is sound. -/
theorem hyperG_valid (o : Ind) {oc : OClause F Con Rol} (hoc : oc ∈ O) (σ : ℕ → GT F Ind)
    (prem : GA F Con Rol Ind → GC F Con Rol Ind)
    (hprem : ∀ a ∈ instBodyG o σ oc, ValidG O A (prem a)) :
    ValidG O A (hyperResG o σ oc prem) := by
  classical
  intro D I ind hM hneg
  by_contra hno
  have hpos : ∀ b ∈ (hyperResG o σ oc prem).pos, ¬ holdsG I ind b := fun b hb h =>
    hno ⟨b, hb, h⟩
  have hbody : ∀ a ∈ instBodyG o σ oc, holdsG I ind a := by
    intro a ha
    obtain ⟨x, hx, hJx⟩ := hprem a ha D I ind hM (fun b hb =>
      hneg b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
    by_contra hna
    have hxa : x ≠ a := by rintro rfl; exact hna hJx
    exact hpos x (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)) hJx
  obtain ⟨a, ha, hh⟩ := hM.1 oc hoc (ind o) (fun j => evG I ind (σ j)) (fun a ha =>
    (holdsG_inst I ind o σ a).1 (hbody _ (by
      simp only [instBodyG, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩)))
  exact hpos (instG o σ a) (Finset.mem_union_right _ (by
    simp only [instHeadG, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩))
    ((holdsG_inst I ind o σ a).2 hh)

theorem holdsG_up {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) (o : Ind) (i : F)
    {b : LA F Con Rol} (hb : b.isV = true) :
    holdsG I ind (upG o i b) ↔ holdsL I (ind o) (I.fn i (ind o)) b := by
  rcases b with B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩ <;> (try cases n) <;>
    first | rfl | simp [LA.isV] at hb

/-- Pred from a successor of `f_i(o)` into the ground context is sound. -/
theorem predG_valid (o : Ind) (i : F) {c : PClause (LA F Con Rol)} {K : Finset (LA F Con Rol)}
    (hc : Valid O K c) (hcV : ∀ a ∈ c.neg, a.isV = true) (hcP : ∀ a ∈ c.pos, a.isV = true)
    (hKV : ∀ a ∈ K, a.isV = true)
    (prem : LA F Con Rol → GC F Con Rol Ind)
    (hprem : ∀ a ∈ c.neg ∪ K, ValidG O A (prem a)) :
    ValidG O A (predResG o i c K prem) := by
  classical
  intro D I ind hM hneg
  by_contra hno
  have hpos : ∀ b ∈ (predResG o i c K prem).pos, ¬ holdsG I ind b := fun b hb h =>
    hno ⟨b, hb, h⟩
  have htrue : ∀ a ∈ c.neg ∪ K, holdsG I ind (upG o i a) := by
    intro a ha
    obtain ⟨x, hx, hJx⟩ := hprem a ha D I ind hM (fun b hb =>
      hneg b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
    by_contra hna
    have hxa : x ≠ upG o i a := by rintro rfl; exact hna hJx
    exact hpos x (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)) hJx
  have hV : ∀ a ∈ c.neg ∪ K, a.isV = true := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hcV a h
    · exact hKV a h
  obtain ⟨b, hb, hhb⟩ := hc D I hM.1 (ind o) (I.fn i (ind o))
    (fun a ha => (holdsG_up I ind o i (hKV a ha)).1
      (htrue a (Finset.mem_union_right _ ha)))
    (fun a ha => (holdsG_up I ind o i (hcV a ha)).1
      (htrue a (Finset.mem_union_left _ ha)))
  exact hpos (upG o i b) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb, rfl⟩))
    ((holdsG_up I ind o i (hcP b hb)).2 hhb)

/-- Subsumption keeps soundness. -/
theorem validG_of_sub {c d : GC F Con Rol Ind} (hd : ValidG O A d) (hn : d.neg ⊆ c.neg)
    (hp : d.pos ⊆ c.pos) : ValidG O A c := by
  intro D I ind hM hneg
  obtain ⟨x, hx, h⟩ := hd D I ind hM (fun b hb => hneg b (hn hb))
  exact ⟨x, hp hx, h⟩

end Sound

/-! ## Subsumption with an ABox -/

section Union

variable {O : List (OClause F Con Rol)} {A : List (GA F Con Rol Ind)}

/-- The disjoint union of two interpretations. -/
def sumI {D₁ D₂ : Type} (I₁ : Interp F Con Rol D₁) (I₂ : Interp F Con Rol D₂) :
    Interp F Con Rol (D₁ ⊕ D₂) where
  conc B d := match d with
    | .inl d => I₁.conc B d
    | .inr d => I₂.conc B d
  role R d e := match d, e with
    | .inl d, .inl e => I₁.role R d e
    | .inr d, .inr e => I₂.role R d e
    | _, _ => False
  fn i d := match d with
    | .inl d => .inl (I₁.fn i d)
    | .inr d => .inr (I₂.fn i d)

/-- Guarded clauses hold in the disjoint union of two models. -/
theorem sumI_model {D₁ D₂ : Type} {I₁ : Interp F Con Rol D₁} {I₂ : Interp F Con Rol D₂}
    (hg : ∀ oc ∈ O, oc.Guarded) (h₁ : Model I₁ O) (h₂ : Model I₂ O) :
    Model (sumI I₁ I₂) O := by
  classical
  intro oc hoc d e hbody
  obtain ⟨hnoF, hguard⟩ := hg oc hoc
  -- every variable of the clause is in the component of `d`
  have side : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) →
      (∃ x y, d = .inl x ∧ e j = .inl y) ∨ (∃ x y, d = .inr x ∧ e j = .inr y) := by
    intro a ha j hj
    obtain ⟨g, hgb, hgj⟩ := hguard a ha j hj
    have hh := hbody g hgb
    rcases g with _ | _ | ⟨R, t⟩ | ⟨R, t⟩
    · exact hgj.elim
    · exact hgj.elim
    · cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        revert hh
        rcases d with x | x <;> rcases h : e k with y | y <;>
          simp [holdsO, evalO, sumI, h]
    · cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        revert hh
        rcases d with x | x <;> rcases h : e k with y | y <;>
          simp [holdsO, evalO, sumI, h]
  rcases d with x | x
  · let e₁ : ℕ → D₁ := fun j => match e j with
      | .inl y => y
      | .inr _ => x
    have hrel : ∀ a ∈ oc.body ++ oc.head, (holdsO (sumI I₁ I₂) (.inl x) e a ↔ holdsO I₁ x e₁ a) := by
      intro a ha
      have hv : ∀ j, a.term? = some (.z j) → e j = .inl (e₁ j) := by
        intro j hj
        rcases side a ha j hj with ⟨x', y, hx, hy⟩ | ⟨x', y, hx, -⟩
        · simp [e₁, hy]
        · cases hx
      rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
      · exact Iff.rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
    obtain ⟨a, ha, hh⟩ := h₁ oc hoc x e₁ (fun a ha =>
      (hrel a (List.mem_append_left _ ha)).1 (hbody a ha))
    exact ⟨a, ha, (hrel a (List.mem_append_right _ ha)).2 hh⟩
  · let e₂ : ℕ → D₂ := fun j => match e j with
      | .inr y => y
      | .inl _ => x
    have hrel : ∀ a ∈ oc.body ++ oc.head, (holdsO (sumI I₁ I₂) (.inr x) e a ↔ holdsO I₂ x e₂ a) := by
      intro a ha
      have hv : ∀ j, a.term? = some (.z j) → e j = .inr (e₂ j) := by
        intro j hj
        rcases side a ha j hj with ⟨x', y, hx, -⟩ | ⟨x', y, hx, hy⟩
        · cases hx
        · simp [e₂, hy]
      rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
      · exact Iff.rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
      · cases t with
        | z j => simp only [holdsO, evalO, hv j rfl]; rfl
        | f k => rfl
    obtain ⟨a, ha, hh⟩ := h₂ oc hoc x e₂ (fun a ha =>
      (hrel a (List.mem_append_left _ ha)).1 (hbody a ha))
    exact ⟨a, ha, (hrel a (List.mem_append_right _ ha)).2 hh⟩

theorem holdsG_sumI {D₁ D₂ : Type} (I₁ : Interp F Con Rol D₁) (I₂ : Interp F Con Rol D₂)
    (ind : Ind → D₁) (a : GA F Con Rol Ind) :
    holdsG (sumI I₁ I₂) (fun o => .inl (ind o)) a ↔ holdsG I₁ ind a := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · cases t <;> rfl
  · cases s <;> cases t <;> rfl

/-- **Subsumption with an ABox.**  For a guarded TBox, `A ⊑ B` holds with
the ABox iff the ontology is inconsistent or the TBox alone entails it. -/
theorem entailsA_iff (hg : ∀ oc ∈ O, oc.Guarded) (B C : Con) :
    EntailsA O A B C ↔ ¬ ConsistentA O A ∨ Entails O B C := by
  classical
  constructor
  · intro h
    by_cases hc : ConsistentA O A
    · right
      obtain ⟨D₁, I₁, ind, hM⟩ := hc
      intro D₂ I₂ hM₂ d hB
      have := h _ (sumI I₁ I₂) (fun o => .inl (ind o))
        ⟨sumI_model hg hM.1 hM₂, fun a ha => (holdsG_sumI I₁ I₂ ind a).2 (hM.2 a ha)⟩
        (.inr d) hB
      exact this
    · exact Or.inl hc
  · rintro (h | h) D I ind hM d hB
    · exact absurd ⟨D, I, ind, hM⟩ h
    · exact h D I hM.1 d hB

/-- Unsatisfiability with an ABox. -/
theorem unsatA_iff (hg : ∀ oc ∈ O, oc.Guarded) (B : Con) :
    (∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A →
      ∀ d, ¬ I.conc B d) ↔ ¬ ConsistentA O A ∨ Unsat O B := by
  classical
  constructor
  · intro h
    by_cases hc : ConsistentA O A
    · right
      obtain ⟨D₁, I₁, ind, hM⟩ := hc
      intro D₂ I₂ hM₂ d hB
      exact h _ (sumI I₁ I₂) (fun o => .inl (ind o))
        ⟨sumI_model hg hM.1 hM₂, fun a ha => (holdsG_sumI I₁ I₂ ind a).2 (hM.2 a ha)⟩
        (.inr d) hB
    · exact Or.inl hc
  · rintro (h | h) D I ind hM d hB
    · exact h ⟨D, I, ind, hM⟩
    · exact h D I hM.1 d hB

end Union

end ContextCalculus.CBAlg.Ground
