import ContextCalculus.CBAlg.GroundEqC
import ContextCalculus.CBAlg.EqForest

/-!
# H5, step 3, second part: the start nodes below the ground context

Below an irreducible Skolem term `f_k(o)` of the ground context's merged
model (`GroundEqC`) the forest continues with KM's successor context `v` of
`(o, k)` (`gsucc o k = some v`), an ordinary context with equality
(`EqGlobal.CS`), started with the interface values read off the ground
model: `B(x) ↦ B(f_k(o))`, `B(y) ↦ B(o)`, `R(x, y) ↦ R(f_k(o), o)`,
`R(y, x) ↦ R(o, f_k(o))` (`upE`, `gJ0`).

KM's rules between the ground context and its successors, on KM's atoms
(`KA`, one atom per assertion, KM's order read through `canonC`):
`KForestClosed` — Succ of a maximal atom over `f_k(o)` (the hypothesis
clause of its view in `v`), the offer of a maximal `B(o)` to every successor
of `o`, Pred from `v` into the ground context, the core facts of `v`.

**`ground_start`**: for a closed KM ground state of the right shape, with
the merged model of `km_ground_eq_modelC`, the start interface `gJ0 o k`
satisfies every interface clause of `v` and each of its true atoms is a
hypothesis clause of `v`: exactly the hypotheses of `EqGlobal.start_facts`,
so **`ground_tree_facts`**: every node of the tree below `f_k(o)` has the
facts of `EqGlobal.FactsF`.
-/

namespace ContextCalculus.CBAlg.GroundEqForest

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Local atoms of an ordinary context. -/
abbrev LA (F Con Rol : Type) := EqGlobal.GA F Con Rol

/-- The Pred substitution `{x ↦ f_k(o), y ↦ o}` on interface atoms (others go
to a junk equation). -/
def upE (o : Ind) (k : F) : LA F Con Rol → KA F Con Rol Ind
  | .p (.c B) none => .a (.c B (.f k o))
  | .p (.c B) (some .y) => .a (.c B (.i o))
  | .p (.o R) (some .y) => .a (.r R (.f k o) (.i o))
  | .p (.i R) (some .y) => .a (.r R (.i o) (.f k o))
  | _ => .e (.i o) (.i o)

/-- The Succ substitution `{f_k(o) ↦ x, o ↦ y}` on the atoms Succ pushes. -/
def downE : GA F Con Rol Ind → LA F Con Rol
  | .c B (.f _ _) => .p (.c B) none
  | .c B (.i _) => .p (.c B) (some .y)
  | .r R (.f _ _) (.i _) => .p (.o R) (some .y)
  | .r R (.i _) (.f _ _) => .p (.i R) (some .y)
  | .r _ _ _ => .e none none

/-- An atom over `f_k(o)` that Succ pushes into the successor of `(o, k)`. -/
def OverF (o : Ind) (k : F) : GA F Con Rol Ind → Prop
  | .c _ (.f k' o') => k' = k ∧ o' = o
  | .r _ (.i o') (.f k' o'') => o' = o ∧ k' = k ∧ o'' = o
  | .r _ (.f k' o') (.i o'') => k' = k ∧ o' = o ∧ o'' = o
  | _ => False

/-- An interface atom that is not a self loop. -/
def IfaceA (a : LA F Con Rol) : Prop :=
  EqGlobal.IsI a ∧ ∀ q t, a = .p q t → ¬ EqGlobal.SelfP q t

variable (tr : GT F Ind → ℕ) (lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ)

/-- KM's Pred resolvent in the ground context. -/
def predK (o : Ind) (k : F) (c : EqGlobal.GC F Con Rol) (K : Finset (LA F Con Rol))
    (prem : LA F Con Rol → KC F Con Rol Ind) : KC F Con Rol Ind :=
  ⟨(c.neg ∪ K).biUnion (fun a => (prem a).neg),
    (c.neg ∪ K).biUnion (fun a => (prem a).pos.erase (upE o k a)) ∪ c.pos.image (upE o k)⟩

/-- KM's rank on its atoms, through the canonical encoding. -/
def rkK : KA F Con Rol Ind → ℕ := fun y => EqPred.rk lr (canonC tr y)

/-- **KM's rules between the ground context and its successors**, modulo
subsumption. -/
structure KForestClosed (st : EqGlobal.CS F Con Rol Ctx) (gsucc : Ind → F → Option Ctx)
    (KS : Finset (KC F Con Rol Ind)) : Prop where
  succ : ∀ c ∈ KS, ∀ o k x, IsMaxKC tr lr c (true, .a x) → OverF o k x →
    ∃ v, gsucc o k = some v ∧ EqPred.Subsumed (EqGlobal.hypC (downE x)) (st.S v)
  offer : ∀ c ∈ KS, ∀ o B, IsMaxKC tr lr c (true, .a (.c B (.i o))) → ∀ k v, gsucc o k = some v →
    EqPred.Subsumed (EqGlobal.hypC (.p (.c B) (some .y))) (st.S v)
  pred : ∀ o k v, gsucc o k = some v → ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, EqGlobal.IsI a) →
    ∀ prem : LA F Con Rol → KC F Con Rol Ind,
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ KS ∧ StrictMaxR (rkK tr lr) (prem a) (upE o k a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) → SubsumedK (predK o k c (st.core v) prem) KS
  core : ∀ o k v, gsucc o k = some v → ∀ a ∈ st.core v, SubsumedK ⟨∅, {upE o k a}⟩ KS

variable {tr lr}

variable (tr) in
/-- The start interface at `f_k(o)`, read off the ground valuation. -/
def gJ0 (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop) (o : Ind) (k : F) :
    EqGlobal.PS Con Rol → EqGlobal.LT F → Prop := fun q t =>
  IfaceA (.p q t) ∧ valC (cnG tr) nf J (canonC tr (upE o k (.p q t)))

/-! ## Facts about the substitutions -/

theorem upE_ok (o : Ind) (k : F) {a : LA F Con Rol} (ha : IfaceA a) :
    ∃ g, upE o k a = .a g ∧ GAOK g := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hI.elim
  · rcases q with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | exact hI.elim
      | exact absurd trivial (hs _ _ rfl)
      | exact ⟨_, rfl, trivial⟩

theorem upE_inj (o : Ind) (k : F) {a b : LA F Con Rol} (ha : IfaceA a) (hb : IfaceA b)
    (h : upE o k a = upE o k b) : a = b := by
  obtain ⟨hIa, hsa⟩ := ha
  obtain ⟨hIb, hsb⟩ := hb
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hIa.elim
  rcases b with ⟨s', t'⟩ | ⟨q', t'⟩
  · exact hIb.elim
  rcases q with B | R | R <;> rcases t with _ | _ | j <;>
  rcases q' with B' | R' | R' <;> rcases t' with _ | _ | j' <;>
  first
    | exact hIa.elim
    | exact hIb.elim
    | exact absurd trivial (hsa _ _ rfl)
    | exact absurd trivial (hsb _ _ rfl)
    | (simp only [upE, KA.a.injEq, GA.c.injEq, GA.r.injEq, reduceCtorEq, GT.f.injEq, GT.i.injEq,
        false_and, and_false] at h) <;> (try subst h) <;> (try obtain ⟨rfl, -⟩ := h) <;> rfl

/-- The canonical encoding of a substituted interface atom lies over
`f_k(o)` or `o`. -/
theorem upE_enc (o : Ind) (k : F) {a : LA F Con Rol} (ha : IfaceA a) {q : GP Con Rol Ind}
    {u : GT F Ind} (h : canonC tr (upE o k a) = .p q u) : u = .f k o ∨ u = .i o := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q', t⟩
  · exact hI.elim
  · rcases q' with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | exact hI.elim
      | exact absurd trivial (hs _ _ rfl)
      | skip
    · simp only [upE, canonC, encC, encA, cnG_c, MA.p.injEq] at h; exact Or.inl h.2.symm
    · simp only [upE, canonC, encC, encA, cnG_c, MA.p.injEq] at h; exact Or.inr h.2.symm
    · simp only [upE, canonC, encC, encA, cnG_skolem, MA.p.injEq] at h; exact Or.inl h.2.symm
    · simp only [upE, canonC, encC, encA, cnG_skolem, MA.p.injEq] at h; exact Or.inl h.2.symm

theorem downE_upE (o : Ind) (k : F) {a : LA F Con Rol} (ha : IfaceA a) {g : GA F Con Rol Ind}
    (hg : upE o k a = .a g) : downE g = a := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hI.elim
  · rcases q with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | exact hI.elim
      | exact absurd trivial (hs _ _ rfl)
      | (simp only [upE, KA.a.injEq] at hg; subst hg; rfl)

theorem overF_upE (o : Ind) (k : F) {g : GA F Con Rol Ind} {a : LA F Con Rol}
    (ha : IfaceA a) (hg : upE o k a = .a g) :
    OverF o k g ∨ ∃ B', g = .c B' (.i o) := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hI.elim
  · rcases q with B | R | R <;> rcases t with _ | _ | j
    all_goals first
      | exact hI.elim
      | exact absurd trivial (hs _ _ rfl)
      | skip
    all_goals (simp only [upE, KA.a.injEq] at hg; subst hg)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩

/-! ## Productive KM clauses -/

section Prod

variable {KS : Finset (KC F Con Rol Ind)} (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr)
  (hsh : KShape tr KS) {nf : GT F Ind → GT F Ind} {J : GP Con Rol Ind → GT F Ind → Prop}
  (hsupp : ∀ q u, nf u = u → J q u → SuppC (cnG tr) lr (KS.image (encCl tr)) nf J q u)

variable (tr) in
/-- KM's atom read through the canonical encoding. -/
abbrev VK (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop) (y : KA F Con Rol Ind) :
    Prop := valC (cnG tr) nf J (canonC tr y)

include hlow hsh hsupp in
/-- **A true KM atom whose canonical encoding lies over a normal form has a
productive KM clause.** -/
theorem prodK {g : GA F Con Rol Ind} (hg : GAOK g)
    (hnf : ∀ q u, encC tr g = .p q u → nf u = u) (hv : VK tr nf J (.a g)) :
    ∃ kc ∈ KS, StrictMaxR (rkK tr lr) kc (.a g) ∧ (∀ b ∈ kc.neg, VK tr nf J b) ∧
      ∀ b ∈ kc.pos, b ≠ .a g → ¬ VK tr nf J b := by
  obtain ⟨q, u, -, he⟩ := encC_eq (tr := tr) g hg
  set q' := (cnG tr q u).1
  set u' := (cnG tr q u).2
  have hcan : cnG tr q' u' = (q', u') := by
    have := can_encC hlow g hg; rw [he] at this; exact this
  have hu : nf u' = u' := hnf q' u' he
  have hJ : J q' u' := by
    have : VK tr nf J (.a g) := hv
    simp only [VK, canonC, he, valC, hu, hcan] at this; exact this
  obtain ⟨c, hc, hsm, hn, hp⟩ := hsupp q' u' hu hJ
  obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
  have hok := clOK_of hsh hk
  have hge : canonC tr (KA.a g : KA F Con Rol Ind) = .p q' u' := he
  have hinj : ∀ y, KOK y → canonC tr y = .p q' u' → y = .a g := fun y hy h =>
    canonC_inj hy hg (h.trans hge.symm)
  obtain ⟨h1, h2, h3⟩ := hsm
  refine ⟨kc, hk, ⟨?_, fun hn' => h2 (mem_encCl_neg.2 ⟨_, hn', hge⟩), fun y hy hne => ?_⟩,
    fun b hb => hn _ (mem_encCl_neg.2 ⟨b, hb, rfl⟩), fun b hb hne => ?_⟩
  · obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 h1
    rw [← hinj x (hok x (Finset.mem_union_right _ hx)) hxe]; exact hx
  · have hy' : y ∈ kc.neg ∪ kc.pos := Finset.mem_union.2 (mem_lits.1 hy)
    have := h3 (canonC tr y) (by
      rcases mem_lits.1 hy with h | h
      · exact mem_lits.2 (Or.inl (mem_encCl_neg.2 ⟨y, h, rfl⟩))
      · exact mem_lits.2 (Or.inr (mem_encCl_pos.2 ⟨y, h, rfl⟩)))
      (fun h => hne (hinj y (hok y hy') h))
    rw [← hge] at this; exact this
  · exact hp _ (mem_encCl_pos.2 ⟨b, hb, rfl⟩)
      (fun h => hne (hinj b (hok b (Finset.mem_union_right _ hb)) h))

include hord hsh in
/-- A strictly maximal head atom of a KM clause is maximal in KM's order (no
ground atom in bodies). -/
theorem isMaxKC_of {kc : KC F Con Rol Ind} (hk : kc ∈ KS) {g : GA F Con Rol Ind}
    (h : StrictMaxR (rkK tr lr) kc (.a g)) : IsMaxKC tr lr kc (true, .a g) := by
  refine ⟨by simp [mlitsK, h.1], fun l' hl' => ?_⟩
  rcases l' with ⟨b, y⟩
  have hy := mem_of_mlitsK hl'
  by_cases hyg : y = .a g
  · subst hyg
    cases b
    · simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hl'
      rcases hl' with ⟨x, -, h', -⟩ | ⟨x, hx, -, rfl⟩
      · cases h'
      · exact absurd hx (hsh.nopred kc hk g)
    · exact le_rfl
  · have hlt := h.2.2 y (mem_lits.2 (Finset.mem_union.1 hy)) hyg
    simp only [rkK, EqPred.rk] at hlt
    obtain ⟨q, u, hq⟩ := encC_p (tr := tr) g (hsh.ok kc hk g (Finset.mem_union_right _ h.1))
    have hcg : canonC tr (KA.a g : KA F Con Rol Ind) = .p q u := hq
    rw [hcg] at hlt ⊢
    rcases y with x | ⟨s, t⟩
    · cases b
      · simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hl'
        rcases hl' with ⟨x', -, h', -⟩ | ⟨x', hx', -, rfl⟩
        · cases h'
        · exact absurd hx' (hsh.nopred kc hk x)
      · exact le_of_lt hlt
    · show lr (b, .e s t) ≤ lr (true, .p q u)
      rcases le_or_gt (tr s) (tr u) with h' | h'
      · exact le_of_lt (hord.ep b true s t q u h')
      · exact absurd hlt (not_lt.2 (le_of_lt (hord.pe true true s t q u h')))

end Prod

/-! ## The start conditions -/

section Start

variable {KS : Finset (KC F Con Rol Ind)} {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
  {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
  (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsh : KShape tr KS)
  (hF : KForestClosed tr lr st gsucc KS) (hshF : EqGlobal.ShapeF st fr lrC)
  {nf : GT F Ind → GT F Ind} {J : GP Con Rol Ind → GT F Ind → Prop}
  (hfix : ∀ o, nf (.i o) = .i o)
  (hsat : ∀ c ∈ KS.image (encCl tr), c.sat (valC (cnG tr) nf J))
  (hsupp : ∀ q u, nf u = u → J q u → SuppC (cnG tr) lr (KS.image (encCl tr)) nf J q u)

theorem satK {kc : KC F Con Rol Ind} (hsat : ∀ c ∈ KS.image (encCl tr), c.sat (valC (cnG tr) nf J))
    (hk : kc ∈ KS) (hn : ∀ b ∈ kc.neg, VK tr nf J b) : ∃ b ∈ kc.pos, VK tr nf J b := by
  obtain ⟨m, hm, hmt⟩ := hsat (encCl tr kc) (Finset.mem_image_of_mem _ hk) (fun m hm => by
    obtain ⟨x, hx, rfl⟩ := mem_encCl_neg.1 hm; exact hn x hx)
  obtain ⟨x, hx, rfl⟩ := mem_encCl_pos.1 hm
  exact ⟨x, hx, hmt⟩

include hlow hsh hfix hsupp in
/-- A true substituted interface atom has a productive KM clause. -/
theorem prod_upE {o : Ind} {k : F} (hirr : nf (.f k o) = .f k o) {a : LA F Con Rol} (ha : IfaceA a)
    (hv : VK tr nf J (upE o k a)) :
    ∃ g, upE o k a = .a g ∧ ∃ kc ∈ KS, StrictMaxR (rkK tr lr) kc (.a g) ∧
      (∀ b ∈ kc.neg, VK tr nf J b) ∧ ∀ b ∈ kc.pos, b ≠ .a g → ¬ VK tr nf J b := by
  obtain ⟨g, hg, hok⟩ := upE_ok o k ha
  rw [hg] at hv
  refine ⟨g, hg, prodK hlow hsh hsupp hok (fun q u he => ?_) hv⟩
  have : canonC tr (upE o k a) = .p q u := by rw [hg]; exact he
  rcases upE_enc o k ha this with rfl | rfl
  · exact hirr
  · exact hfix o

include hord hlow hsh hF hshF hfix hsat hsupp in
/-- **The start conditions at an irreducible `f_k(o)`**: the interface values
read off the ground model satisfy every interface clause of KM's successor
context `v` of `(o, k)`, and each true one is a hypothesis clause of `v`. -/
theorem ground_start {o : Ind} {k : F} {v : Ctx} (hv : gsucc o k = some v)
    (hirr : nf (.f k o) = .f k o) :
    (∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, lev (EqGlobal.trk fr) a < 2) →
      c.sat (EqPred.val id (gJ0 tr nf J o k))) ∧
    (∀ q' t, EqGlobal.trk fr t < 2 → ¬ EqGlobal.SelfP q' t → gJ0 tr nf J o k q' t →
      EqPred.Subsumed (EqGlobal.hypC (.p q' t)) (st.S v)) := by
  classical
  constructor
  · intro c hc hlev
    -- every atom of `c` is an interface atom
    have hI : ∀ b ∈ c.neg ∪ c.pos, IfaceA b := by
      intro b hb
      rcases b with ⟨s, t⟩ | ⟨q', t⟩
      · obtain ⟨hs1, -, hlt⟩ := hshF.eqF v c hc s t hb
        have hl : EqGlobal.trk fr s < 2 := hlev _ hb
        exfalso
        rcases s with _ | _ | j
        · exact hs1 rfl
        · simp [EqGlobal.trk] at hlt
        · simp [EqGlobal.trk] at hl
      · have hl : EqGlobal.trk fr t < 2 := hlev _ hb
        refine ⟨?_, fun q'' t' he => ?_⟩
        · rcases t with _ | _ | j
          · trivial
          · trivial
          · simp [EqGlobal.trk] at hl
        · simp only [MA.p.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hshF.noSelf v c hc q' t hb
    have hval : ∀ b ∈ c.neg ∪ c.pos, (EqPred.val id (gJ0 tr nf J o k) b ↔ VK tr nf J (upE o k b)) := by
      intro b hb
      rcases b with ⟨s, t⟩ | ⟨q', t⟩
      · exact (hI _ hb).1.elim
      · show gJ0 tr nf J o k q' t ↔ _
        exact ⟨fun h => h.2, fun h => ⟨hI _ hb, h⟩⟩
    intro hneg
    have hshape : ∀ a ∈ c.neg ∪ st.core v, IfaceA a := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact hI a (Finset.mem_union_left _ h')
      · exact hshF.coreI v a h'
    have htrue : ∀ a ∈ c.neg ∪ st.core v, VK tr nf J (upE o k a) := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact (hval a (Finset.mem_union_left _ h')).1 (hneg a h')
      · obtain ⟨d, hd, hdn, hdp⟩ := hF.core o k v hv a h'
        obtain ⟨x, hx, hVx⟩ := satK hsat hd (fun b hb => by have := hdn hb; simp at this)
        have : x = upE o k a := by simpa using hdp hx
        exact this ▸ hVx
    have hpre : ∀ a ∈ c.neg ∪ st.core v, ∃ kc ∈ KS, StrictMaxR (rkK tr lr) kc (upE o k a) ∧
        (∀ b ∈ kc.neg, VK tr nf J b) ∧ ∀ b ∈ kc.pos, b ≠ upE o k a → ¬ VK tr nf J b := by
      intro a ha
      obtain ⟨g, hg, kc, hk, h1, h2, h3⟩ := prod_upE hlow hsh hfix hsupp hirr (hshape a ha) (htrue a ha)
      rw [hg]; exact ⟨kc, hk, h1, h2, h3⟩
    haveI : Nonempty (KC F Con Rol Ind) := ⟨PClause.bot⟩
    choose! prem hpS hpM hpN hpP using hpre
    have hinj : Set.InjOn prem ↑(c.neg ∪ st.core v) := by
      intro a ha b hb hab
      have hup : upE o k a = upE o k b := by
        by_contra hne
        have h1 := hpM a ha
        rw [hab] at h1
        exact hpP b hb _ h1.1 hne (htrue a ha)
      exact upE_inj o k (hshape a ha) (hshape b hb) hup
    obtain ⟨d, hd, hdn, hdp⟩ := hF.pred o k v hv c hc (fun a ha => (hI a ha).1) prem
      (fun a ha => ⟨hpS a ha, hpM a ha⟩) hinj
    obtain ⟨x, hx, hVx⟩ := satK hsat hd (fun b hb => by
      obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdn hb)
      exact hpN a ha b hba)
    rcases Finset.mem_union.1 (hdp hx) with h' | h'
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h'
      rw [Finset.mem_erase] at hxa
      exact absurd hVx (hpP a ha x hxa.2 hxa.1)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h'
      exact ⟨b, hb, (hval b (Finset.mem_union_right _ hb)).2 hVx⟩
  · intro q' t ht hns h
    obtain ⟨hIf, hV⟩ := h
    obtain ⟨g, hg, kc, hk, hsm, -, -⟩ := prod_upE hlow hsh hfix hsupp hirr hIf hV
    have hM := isMaxKC_of hord hsh hk hsm
    have hdown := downE_upE o k hIf hg
    rcases overF_upE o k hIf hg with hO | ⟨B, rfl⟩
    · obtain ⟨v', hv', hsub⟩ := hF.succ kc hk o k g hM hO
      rw [hv] at hv'; cases hv'
      rwa [hdown] at hsub
    · have := hF.offer kc hk o B hM k v hv
      rwa [show (MA.p (.c B) (some .y) : LA F Con Rol) = .p q' t from hdown] at this

include hord hlow hsh hF hshF hfix hsat hsupp in
/-- **Every node of the tree below an irreducible `f_k(o)` has the facts**
(`EqGlobal.tree_facts` with `ground_start`). -/
theorem ground_tree_facts [Fintype F] {O : List (OClauseE F Con Rol)}
    (hcl : EqGlobal.ClosedE O st fr lrC) {o : Ind} {k : F} {v : Ctx} (hv : gsucc o k = some v)
    (hirr : nf (.f k o) = .f k o) :
    ∀ w v' nf' J', EqGlobal.nodeFrom st fr lrC (v, EqGlobal.localM st fr lrC v 2 (gJ0 tr nf J o k)) w =
        some (v', nf', J') →
      EqGlobal.FactsF st fr lrC (v, EqGlobal.localM st fr lrC v 2 (gJ0 tr nf J o k)) w v' nf' J' := by
  obtain ⟨h1, h2⟩ := ground_start hord hlow hsh hF hshF hfix hsat hsupp hv hirr
  exact EqGlobal.tree_facts hcl hshF h1 h2

end Start

end ContextCalculus.CBAlg.GroundEqForest
