import ContextCalculus.CBAlg.EqGlobal

/-!
# H5, step 3: the unfolding with merged successors from a given start node

`EqGlobal` builds the model of an ordinary context structure as paths from
one root context `q` (`nodeOf`), the root's local model computed with no
interface (`localM q 0 ⊥`).  Below the ground context the trees start
elsewhere: at an irreducible Skolem term `f_k(o)` whose context `v` is the
ground state's successor of `(o, k)`, with interface values (the atoms over
`x = f_k(o)` and `y = o`) read off the ground model
(docs/CB-ALGORITHM-PROOF.md section 4.56, handover for step 3).

This file is `EqGlobal`'s node construction and its facts, generic in the
start node:

* `nodeFrom s0`: the node at a path, `s0` at the empty path, children as in
  `nodeOf`;
* `ShapeF`: `EqGlobal.ShapeE` without a root context (every context is an
  ordinary context with a predecessor);
* `FactsF`: `EqGlobal.Facts` without the root fields;
* **`start_facts`**: the start node `(v, localM v 2 J₀)` has the facts when
  `J₀` satisfies the interface clauses of `v` and every true interface atom
  is a hypothesis clause of `v` (what the ground context's Succ and Pred
  give, step 3's remaining part);
* **`facts_childF`** (`EqGlobal.facts_child` for `nodeFrom`),
  **`node_factsF`**, **`tree_facts`**: every node below a good start node
  has the facts.
-/

namespace ContextCalculus.CBAlg.EqGlobal

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section Local

variable (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ)

open Classical in
/-- The node at a path below the start node `s0` (head = last step). -/
noncomputable def nodeFrom (s0 : Node F Con Rol Ctx) : List F → Option (Node F Con Rol Ctx)
  | [] => some s0
  | i :: w =>
    match nodeFrom s0 w with
    | none => none
    | some (u, nf, J) =>
      if nf (some (.f i)) = some (.f i) ∧ ∃ q', J q' (some (.f i)) then
        match st.succ u i with
        | some v => some (v, localM st fr lr v 2 (childJ i nf J))
        | none => none
      else none

theorem nodeFrom_cons_eq {s0 : Node F Con Rol Ctx} {i : F} {w : List F} {v : Ctx}
    {nf : LT F → LT F} {J : PS Con Rol → LT F → Prop}
    (h : nodeFrom st fr lr s0 (i :: w) = some (v, nf, J)) :
    ∃ u nfp Jp, nodeFrom st fr lr s0 w = some (u, nfp, Jp) ∧ nfp (some (.f i)) = some (.f i) ∧
      (∃ q', Jp q' (some (.f i))) ∧ st.succ u i = some v ∧
      (nf, J) = localM st fr lr v 2 (childJ i nfp Jp) := by
  classical
  simp only [nodeFrom] at h
  rcases hw : nodeFrom st fr lr s0 w with _ | ⟨u, nfp, Jp⟩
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

/-- The shape of a context structure in which every context has a
predecessor (`EqGlobal.ShapeE` without the root fields). -/
structure ShapeF (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ) :
    Prop where
  frInj : Function.Injective fr
  ord : ∀ v, OrdOK (trk fr) (lr v)
  bodyI : ∀ v, ∀ c ∈ st.S v, ∀ q' t, MA.p q' t ∈ c.neg → IsI (.p q' t)
  coreI : ∀ v, ∀ a ∈ st.core v, IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t
  eqF : ∀ v, ∀ c ∈ st.S v, ∀ s t, MA.e s t ∈ c.neg ∪ c.pos →
    s ≠ none ∧ t ≠ none ∧ trk fr t < trk fr s
  noSelf : ∀ v, ∀ c ∈ st.S v, ∀ q' t, MA.p q' t ∈ c.neg ∪ c.pos → ¬ SelfP q' t

/-- The facts at a node below `s0` (`EqGlobal.Facts` without the root
fields). -/
structure FactsF (st : CS F Con Rol Ctx) (fr : F → ℕ) (lr : Ctx → Bool × GA F Con Rol → ℕ)
    (s0 : Node F Con Rol Ctx) (w : List F) (v : Ctx) (nf : LT F → LT F)
    (J : PS Con Rol → LT F → Prop) : Prop where
  sat : ∀ c ∈ st.S v, c.sat (val nf J)
  supp : AllSupp st lr v nf J
  idem : ∀ u, nf (nf u) = nf u
  nfx : nf none = none
  nfy : nf (some .y) = some .y
  nfF : ∀ i, nf (some (.f i)) ≠ none
  iface : ∀ i p, w = i :: p → ∀ u nfp Jp, nodeFrom st fr lr s0 p = some (u, nfp, Jp) →
    ∀ q' t, trk fr t < 2 → (J q' t ↔ childJ i nfp Jp q' t)

section Nodes

variable [Fintype F] {O : List (OClauseE F Con Rol)} {st : CS F Con Rol Ctx} {fr : F → ℕ}
  {lr : Ctx → Bool × GA F Con Rol → ℕ} {s0 : Node F Con Rol Ctx}

/-- **The start node has the facts** when its interface values satisfy the
interface clauses of its context and every true interface atom is a
hypothesis clause there. -/
theorem start_facts (hcl : ClosedE O st fr lr) (hsh : ShapeF st fr lr) {v : Ctx}
    {J₀ : PS Con Rol → LT F → Prop}
    (hint : ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, lev (trk fr) a < 2) → c.sat (val id J₀))
    (hhyp : ∀ q' t, trk fr t < 2 → ¬ SelfP q' t → J₀ q' t →
      EqPred.Subsumed (hypC (.p q' t)) (st.S v)) :
    FactsF st fr lr (v, localM st fr lr v 2 J₀) [] v (localM st fr lr v 2 J₀).1
      (localM st fr lr v 2 J₀).2 := by
  classical
  have hex : ∃ nf J, LocalOK st fr lr v 2 J₀ nf J :=
    EqPred.pred_model (hsh.ord v) (fun c hc a b hab => (hsh.eqF v c hc a b hab).2.2)
      (fun c hc q' t ht => by
        have := hsh.bodyI v c hc q' t ht
        rcases t with _ | _ | j
        · show 1 < 2; omega
        · show 0 < 2; omega
        · exact this.elim) (hcl.eq v) hint
  have hspec := localM_spec st fr lr hex
  obtain ⟨hidem, hdec, hlow, hjint, hsat, hsupp, hside⟩ := hspec
  set nf := (localM st fr lr v 2 J₀).1
  set J := (localM st fr lr v 2 J₀).2
  have hnfx : nf none = none := hlow none (by show 1 < 2; omega)
  have hnfF : ∀ j, nf (some (.f j)) ≠ none := by
    intro j h'
    rcases hside (some (.f j)) with h'' | ⟨c, hc, a, ha⟩
    · rw [h''] at h'; cases h'
    · exact (hsh.eqF v c hc a _ ha).2.1 h'
  refine ⟨hsat, fun q' t ht hns hJ => ?_, hidem, hnfx, nfy_of hdec, hnfF,
    fun i p he => absurd he (by simp)⟩
  by_cases hlt : trk fr t < 2
  · have hVt : val nf J (.p q' t) := by show J q' (nf t); rw [ht]; exact hJ
    exact supp_of_hyp hsat hVt (hhyp q' t hlt hns ((hjint q' t hlt).1 hJ))
  · exact supp_to_suppP (hsh.ord v) (hsupp q' t (by omega) ht hJ)

/-- Facts at a child, from the facts at its parent. -/
theorem facts_childF (hcl : ClosedE O st fr lr) (hsh : ShapeF st fr lr) {i : F} {p : List F}
    {u v : Ctx} {nfp nf : LT F → LT F} {Jp J : PS Con Rol → LT F → Prop}
    (hp : nodeFrom st fr lr s0 p = some (u, nfp, Jp)) (hfp : FactsF st fr lr s0 p u nfp Jp)
    (h : nodeFrom st fr lr s0 (i :: p) = some (v, nf, J)) : FactsF st fr lr s0 (i :: p) v nf J := by
  classical
  obtain ⟨u', nfp', Jp', hp', hirr, -, hs, hloc⟩ := nodeFrom_cons_eq st fr lr h
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl, rfl⟩ := hp'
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
      · exact hsh.coreI v a h'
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
        have := hsh.bodyI v c hc q' t ht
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
  refine ⟨hsat, ?_, hidem, hnfx, nfy_of hdec, hnfF, fun i' p' he u' nfp' Jp' hp' q' t ht => ?_⟩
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

theorem node_factsF (hcl : ClosedE O st fr lr) (hsh : ShapeF st fr lr)
    (hstart : FactsF st fr lr s0 [] s0.1 s0.2.1 s0.2.2) :
    ∀ w v nf J, nodeFrom st fr lr s0 w = some (v, nf, J) → FactsF st fr lr s0 w v nf J
  | [], v, nf, J, h => by
    simp only [nodeFrom, Option.some.injEq] at h
    subst h; exact hstart
  | i :: p, v, nf, J, h => by
    obtain ⟨u, nfp, Jp, hp, -⟩ := nodeFrom_cons_eq st fr lr h
    exact facts_childF hcl hsh hp (node_factsF hcl hsh hstart p u nfp Jp hp) h

/-- **Every node of the tree below a good start node has the facts.** -/
theorem tree_facts (hcl : ClosedE O st fr lr) (hsh : ShapeF st fr lr) {v : Ctx}
    {J₀ : PS Con Rol → LT F → Prop}
    (hint : ∀ c ∈ st.S v, (∀ a ∈ c.neg ∪ c.pos, lev (trk fr) a < 2) → c.sat (val id J₀))
    (hhyp : ∀ q' t, trk fr t < 2 → ¬ SelfP q' t → J₀ q' t →
      EqPred.Subsumed (hypC (.p q' t)) (st.S v)) :
    ∀ w v' nf J, nodeFrom st fr lr (v, localM st fr lr v 2 J₀) w = some (v', nf, J) →
      FactsF st fr lr (v, localM st fr lr v 2 J₀) w v' nf J :=
  node_factsF hcl hsh (start_facts hcl hsh hint hhyp)

end Nodes

end ContextCalculus.CBAlg.EqGlobal
