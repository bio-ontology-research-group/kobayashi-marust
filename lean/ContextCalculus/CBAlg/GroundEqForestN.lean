import ContextCalculus.CBAlg.GroundEqNBody

/-!
# H5 (d), joined model with merges, first part: the start nodes

`GroundEqForest.ground_start` starts the tree below an irreducible Skolem
term `f_k(o)` from the ground model of `km_ground_eq_modelC` (encoded atoms,
no merges).  Here the same for the merged model of `GroundEqN.model_n`
(`valK nf J` on KM's atoms, `J` on atoms over normal forms), at a Skolem
term **of a representative** (`nf (.i o) = .i o`, `nf (f_k(o)) = f_k(o)`):
every substituted interface atom `upE o k a` is then over normal forms
(`nfA_upE`), so a true one has a productive clause (`SuppN`), and Pred and
Succ/offer of `KForestClosed` give the start conditions.

The state `S` is any set with `KShapeN` (no body atoms): for KM's state with
hypothesis clauses take `S = noBody KS` (`GroundEqNBody`).

* `gJ0N`: the start interface at `f_k(o)` read off `(nf, J)`;
* **`ground_startN`**, **`ground_tree_factsN`**: the start conditions and the
  facts at every node of the tree below `f_k(o)`.
-/

namespace ContextCalculus.CBAlg.GroundEqForestN

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqN GroundEqNK GroundEqForest

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable (tr : GT F Ind → ℕ) (lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ)

/-- The start interface at `f_k(o)`, read off the merged ground model. -/
def gJ0N (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop) (o : Ind) (k : F) :
    EqGlobal.PS Con Rol → EqGlobal.LT F → Prop := fun q t =>
  IfaceA (.p q t) ∧ valK nf J (upE o k (.p q t))

variable {tr lr}

/-- A substituted interface atom at a Skolem term of a representative lies
over normal forms. -/
theorem nfA_upE {nf : GT F Ind → GT F Ind} {o : Ind} {k : F} (hrep : nf (.i o) = .i o)
    (hirr : nf (.f k o) = .f k o) {a : GroundEqForest.LA F Con Rol} {g : GA F Con Rol Ind}
    (hg : upE o k a = .a g) : nfA nf g = g := by
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · simp [upE] at hg
  · rcases q with B | R | R <;> rcases t with _ | _ | j
    all_goals simp only [upE, KA.a.injEq, reduceCtorEq] at hg
    all_goals (try subst hg)
    all_goals simp [nfA, hrep, hirr]

/-- The rank of `GroundEqN` for `lkC` is the rank of `GroundEqForest`. -/
theorem rkK_lkC (y : KA F Con Rol Ind) :
    GroundEqN.rkK (lkC tr lr) y = GroundEqForest.rkK tr lr y := rfl

section Start

variable {S : Finset (KC F Con Rol Ind)} {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
  {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
  (hord : EqPred.OrdOK tr lr) (hsh : KShapeN tr S)
  (hF : KForestClosed tr lr st gsucc S) (hshF : EqGlobal.ShapeF st fr lrC)
  {nf : GT F Ind → GT F Ind} {J : GA F Con Rol Ind → Prop}
  (hsat : ∀ c ∈ S, c.sat (valK nf J))
  (hsupp : ∀ x, GAOK x → nfA nf x = x → J x → SuppN (lkC tr lr) S nf J x)

include hsupp in
/-- A true substituted interface atom at a Skolem term of a representative
has a productive clause. -/
theorem prod_upEN {o : Ind} {k : F} (hrep : nf (.i o) = .i o) (hirr : nf (.f k o) = .f k o)
    {a : GroundEqForest.LA F Con Rol} (ha : IfaceA a) (hv : valK nf J (upE o k a)) :
    ∃ g, upE o k a = .a g ∧ ∃ kc ∈ S, StrictMaxR (GroundEqForest.rkK tr lr) kc (.a g) ∧
      (∀ b ∈ kc.neg, valK nf J b) ∧ ∀ b ∈ kc.pos, b ≠ .a g → ¬ valK nf J b := by
  obtain ⟨g, hg, hok⟩ := upE_ok o k ha
  have hnf := nfA_upE hrep hirr hg
  rw [hg] at hv
  have hJ : J g := by simpa only [valK, hnf] using hv
  exact ⟨g, hg, hsupp g hok hnf hJ⟩

include hord hsh in
/-- A strictly maximal head atom of a body-free clause is maximal in KM's
order. -/
theorem isMaxKC_ofN {kc : KC F Con Rol Ind} (hk : kc ∈ S) {g : GA F Con Rol Ind}
    (h : StrictMaxR (GroundEqForest.rkK tr lr) kc (.a g)) : IsMaxKC tr lr kc (true, .a g) := by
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
    simp only [GroundEqForest.rkK, EqPred.rk] at hlt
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

include hord hsh hF hshF hsat hsupp in
/-- **The start conditions at a Skolem term of a representative** in the
merged model: the interface values read off `(nf, J)` satisfy every interface
clause of KM's successor context `v` of `(o, k)`, and each true one is a
hypothesis clause of `v`. -/
theorem ground_startN {o : Ind} {k : F} {v : Ctx} (hv : gsucc o k = some v)
    (hrep : nf (.i o) = .i o) (hirr : nf (.f k o) = .f k o) :
    (∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, lev (EqGlobal.trk fr) a < 2) →
      c.sat (EqPred.val id (gJ0N nf J o k))) ∧
    (∀ q' t, EqGlobal.trk fr t < 2 → ¬ EqGlobal.SelfP q' t → gJ0N nf J o k q' t →
      EqPred.Subsumed (EqGlobal.hypC (.p q' t)) (st.S v)) := by
  classical
  constructor
  · intro c hc hlev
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
    have hval : ∀ b ∈ c.neg ∪ c.pos,
        (EqPred.val id (gJ0N nf J o k) b ↔ valK nf J (upE o k b)) := by
      intro b hb
      rcases b with ⟨s, t⟩ | ⟨q', t⟩
      · exact (hI _ hb).1.elim
      · show gJ0N nf J o k q' t ↔ _
        exact ⟨fun h => h.2, fun h => ⟨hI _ hb, h⟩⟩
    intro hneg
    have hshape : ∀ a ∈ c.neg ∪ st.core v, IfaceA a := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact hI a (Finset.mem_union_left _ h')
      · exact hshF.coreI v a h'
    have htrue : ∀ a ∈ c.neg ∪ st.core v, valK nf J (upE o k a) := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact (hval a (Finset.mem_union_left _ h')).1 (hneg a h')
      · obtain ⟨d, hd, hdn, hdp⟩ := hF.core o k v hv a h'
        obtain ⟨x, hx, hVx⟩ := hsat d hd (fun b hb => by have := hdn hb; simp at this)
        have : x = upE o k a := by simpa using hdp hx
        exact this ▸ hVx
    have hpre : ∀ a ∈ c.neg ∪ st.core v, ∃ kc ∈ S,
        StrictMaxR (GroundEqForest.rkK tr lr) kc (upE o k a) ∧
        (∀ b ∈ kc.neg, valK nf J b) ∧ ∀ b ∈ kc.pos, b ≠ upE o k a → ¬ valK nf J b := by
      intro a ha
      obtain ⟨g, hg, kc, hk, h1, h2, h3⟩ := prod_upEN hsupp hrep hirr (hshape a ha) (htrue a ha)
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
    obtain ⟨x, hx, hVx⟩ := hsat d hd (fun b hb => by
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
    obtain ⟨g, hg, kc, hk, hsm, -, -⟩ := prod_upEN hsupp hrep hirr hIf hV
    have hM := isMaxKC_ofN hord hsh hk hsm
    have hdown := downE_upE o k hIf hg
    rcases overF_upE o k hIf hg with hO | ⟨B, rfl⟩
    · obtain ⟨v', hv', hsub⟩ := hF.succ kc hk o k g hM hO
      rw [hv] at hv'; cases hv'
      rwa [hdown] at hsub
    · have := hF.offer kc hk o B hM k v hv
      rwa [show (MA.p (.c B) (some .y) : GroundEqForest.LA F Con Rol) = .p q' t from hdown] at this

include hord hsh hF hshF hsat hsupp in
/-- **Every node of the tree below a Skolem term of a representative has the
facts** (`EqGlobal.tree_facts` with `ground_startN`). -/
theorem ground_tree_factsN [Fintype F] {O : List (OClauseE F Con Rol)}
    (hcl : EqGlobal.ClosedE O st fr lrC) {o : Ind} {k : F} {v : Ctx} (hv : gsucc o k = some v)
    (hrep : nf (.i o) = .i o) (hirr : nf (.f k o) = .f k o) :
    ∀ w v' nf' J', EqGlobal.nodeFrom st fr lrC (v, EqGlobal.localM st fr lrC v 2 (gJ0N nf J o k)) w =
        some (v', nf', J') →
      EqGlobal.FactsF st fr lrC (v, EqGlobal.localM st fr lrC v 2 (gJ0N nf J o k)) w v' nf' J' := by
  obtain ⟨h1, h2⟩ := ground_startN hord hsh hF hshF hsat hsupp hv hrep hirr
  exact EqGlobal.tree_facts hcl hshF h1 h2

end Start

end ContextCalculus.CBAlg.GroundEqForestN
