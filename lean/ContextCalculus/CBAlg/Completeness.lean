import ContextCalculus.CBAlg.Basic

/-!
# Completeness of the CB calculus (equality-free, nominal-free)

From a context structure closed under Core, Hyper, Succ, r-Succ (the
predecessor-label offer) and Pred modulo subsumption, we build a model of the
ontology by unfolding the context graph from a root context `q`.

* Every node of the unfolding is a list of function symbols, the path from the
  root; it carries a context and a local Herbrand interpretation `J`.
* At the root, `J` is the Bachmair–Ganzinger candidate model of the root's
  clauses.  At a child `f_i :: w`, the interface atoms (atoms over `x`, `y`)
  take the values the parent gives their `up i` images; every other atom is
  true iff a clause of the child context produces it.
* Pred closure makes the parent's values satisfy every function-free clause
  of the child; the interface is a lower set of the child's rank, so the
  candidate model satisfies all clauses of the child (`local_sat`).
* Succ and r-Succ closure give every true interface atom a supporting
  hypothesis clause; produced atoms support themselves; Hyper closure then
  makes `J` satisfy every local instance of every ontology clause
  (`inst_sat`).

The global interpretation reads concepts and edges off the local
interpretations; agreement between parent and child is by construction.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]


/-- `a` is supported in `S` under `J`: a clause with `a` maximal in the head,
true body and every other head atom false. -/
def Supp (lt : (LA F Con Rol) → (LA F Con Rol) → Prop) (S : Finset (PClause (LA F Con Rol))) (J : (LA F Con Rol) → Prop) (a : (LA F Con Rol)) : Prop :=
  ∃ c ∈ S, MaxIn lt c a ∧ (∀ b ∈ c.neg, J b) ∧ ∀ b ∈ c.pos, b ≠ a → ¬ J b

/-! ## Local lemmas: one context -/

section Local

variable (rk : (LA F Con Rol) → ℕ) (S : Finset (PClause (LA F Con Rol))) (V : (LA F Con Rol) → Prop) (α : (LA F Con Rol) → Prop)

/-- The candidate model over a fixed interface satisfies every clause, given
that bodies lie in the interface and the interface clauses hold. -/
theorem local_sat (hinj : Function.Injective rk) (hV : LowerSet rk V)
    (hbody : ∀ c ∈ S, ∀ a ∈ c.neg, V a)
    (hVcl : ∀ c ∈ S, (∀ a ∈ lits c, V a) → c.sat α) :
    ∀ c ∈ S, c.sat (ItrueOver rk S V α) := by
  classical
  intro c hc hneg
  by_contra hpos
  push Not at hpos
  by_cases hall : ∀ a ∈ lits c, V a
  · obtain ⟨a, ha, hαa⟩ := hVcl c hc hall (fun b hb =>
      (ItrueOver_of_V rk S V α (hall b (mem_lits.2 (Or.inl hb)))).1 (hneg b hb))
    exact hpos a ha ((ItrueOver_of_V rk S V α (hall a (mem_lits.2 (Or.inr ha)))).2 hαa)
  · push Not at hall
    obtain ⟨b, hb, hVb⟩ := hall
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (lits c) rk ⟨b, hb⟩
    have hVm : ¬ V m := by
      intro h
      rcases lt_or_eq_of_le (hmax b hb) with hlt | heq
      · exact hVb (hV m b h hlt)
      · exact hVb (hinj heq ▸ h)
    have hmpos : m ∈ c.pos :=
      (mem_lits.1 hm).resolve_left (fun h => hVm (hbody c hc m h))
    have hsm : StrictMaxR rk c m :=
      ⟨hmpos, fun h => hVm (hbody c hc m h),
        fun b' hb' hne => lt_of_le_of_ne (hmax b' hb') (fun h => hne (hinj h))⟩
    apply hpos m hmpos
    rw [ItrueOver_def rk S V α m]
    exact Or.inr ⟨hVm, c, hc, hsm, hneg, fun b' hb' _ => hpos b' hb'⟩

/-- A produced (non-interface) atom is supported. -/
theorem produced_supp (lt : (LA F Con Rol) → (LA F Con Rol) → Prop) (hirr : ∀ a, ¬ lt a a)
    (hord : ∀ c ∈ S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt a b → rk a < rk b)
    {a : (LA F Con Rol)} (hVa : ¬ V a) (ha : ItrueOver rk S V α a) :
    Supp lt S (ItrueOver rk S V α) a := by
  rw [ItrueOver_def rk S V α a] at ha
  rcases ha with ⟨h, _⟩ | ⟨_, c, hc, hsm, hneg, hpos⟩
  · exact absurd h hVa
  refine ⟨c, hc, ⟨hsm.1, fun b hb hab => ?_⟩, hneg, hpos⟩
  have hba : b ≠ a := by rintro rfl; exact hirr _ hab
  have h1 := hord c hc a hsm.1 b hb hab
  have h2 := hsm.2.2 b (mem_lits.2 (Or.inr hb)) hba
  omega

end Local

/-- Supports of distinct true atoms are distinct clauses. -/
theorem supp_inj {lt : (LA F Con Rol) → (LA F Con Rol) → Prop} {J : (LA F Con Rol) → Prop}
    {a b : (LA F Con Rol)} {ca cb : (PClause (LA F Con Rol))} (ha : MaxIn lt ca a ∧ (∀ b ∈ ca.neg, J b) ∧
      ∀ b' ∈ ca.pos, b' ≠ a → ¬ J b')
    (hb : MaxIn lt cb b) (hJb : J b) (heq : ca = cb) : a = b := by
  by_contra hne
  subst heq
  exact ha.2.2 b hb.1 (Ne.symm hne) hJb

/-- Hyper closure and supports give every local ontology instance. -/
theorem inst_sat {O : List (OClause F Con Rol)} {lt : (LA F Con Rol) → (LA F Con Rol) → Prop} {S : Finset (PClause (LA F Con Rol))}
    {J : (LA F Con Rol) → Prop}
    (hhyper : ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : (LA F Con Rol) → (PClause (LA F Con Rol))),
      (∀ a ∈ instBody σ oc, prem a ∈ S ∧ MaxIn lt (prem a) a) →
      Set.InjOn prem ↑(instBody σ oc) → Subsumed (hyperRes σ oc prem) S)
    (hsat : ∀ c ∈ S, c.sat J) (hsupp : ∀ a, J a → Supp lt S J a) :
    ∀ oc ∈ O, ∀ σ : ℕ → NT F, (∀ a ∈ instBody σ oc, J a) → ∃ a ∈ instHead σ oc, J a := by
  classical
  intro oc hoc σ hbody
  let prem : (LA F Con Rol) → (PClause (LA F Con Rol)) := fun a => if h : J a then Classical.choose (hsupp a h) else PClause.bot
  have hprem : ∀ a, (h : J a) → prem a ∈ S ∧ MaxIn lt (prem a) a ∧ (∀ b ∈ (prem a).neg, J b) ∧
      ∀ b ∈ (prem a).pos, b ≠ a → ¬ J b := by
    intro a h
    have := Classical.choose_spec (hsupp a h)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(instBody σ oc) := by
    intro a ha b hb hab
    have hJa := hbody a ha
    have hJb := hbody b hb
    exact supp_inj (hprem a hJa).2 (hprem b hJb).2.1 hJb hab
  obtain ⟨d, hd, hdneg, hdpos⟩ := hhyper oc hoc σ prem
    (fun a ha => ⟨(hprem a (hbody a ha)).1, (hprem a (hbody a ha)).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := hsat d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdneg hb)
    exact (hprem a (hbody a ha)).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdpos hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a (hbody a ha)).2.2.2 x hxa.2 hxa.1)
  · exact ⟨x, h, hJx⟩

/-! ## The unfolding -/

section Unfold

variable (O : List (OClause F Con Rol)) (st : CState F Con Rol Ctx)
  (ord : Ctx → (LA F Con Rol) → (LA F Con Rol) → Prop) (rk : Ctx → (LA F Con Rol) → ℕ) (q : Ctx)

open Classical in
/-- The node at a path (head = last step) with its context and local model. -/
noncomputable def nodeOf : List F → Option (Ctx × ((LA F Con Rol) → Prop))
  | [] => some (q, ItrueOver (rk q) (st.S q) (fun _ => False) (fun _ => False))
  | i :: w =>
    match nodeOf w with
    | none => none
    | some (u, J) =>
      if ∃ a : (LA F Con Rol), a.isF i = true ∧ J a then
        match st.succ u i with
        | some v => some (v, ItrueOver (rk v) (st.S v) (fun a => a.isV = true)
            (fun a => J (up i a)))
        | none => none
      else none

theorem nodeOf_nil : nodeOf st rk q [] =
    some (q, ItrueOver (rk q) (st.S q) (fun _ => False) (fun _ => False)) := rfl

theorem nodeOf_cons_eq {i : F} {w : List F} {v : Ctx} {Jc : (LA F Con Rol) → Prop}
    (h : nodeOf st rk q (i :: w) = some (v, Jc)) :
    ∃ (u : Ctx) (Jp : (LA F Con Rol) → Prop), nodeOf st rk q w = some (u, Jp) ∧ st.succ u i = some v ∧
      (∃ a : (LA F Con Rol), a.isF i = true ∧ Jp a) ∧
      Jc = ItrueOver (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a)) := by
  classical
  simp only [nodeOf] at h
  rcases hw : nodeOf st rk q w with _ | ⟨u, Jp⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only at h
    by_cases hex : ∃ a : (LA F Con Rol), a.isF i = true ∧ Jp a
    · rw [if_pos hex] at h
      rcases hs : st.succ u i with _ | v'
      · rw [hs] at h; simp at h
      · rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨u, Jp, rfl, hs, hex, rfl⟩
    · rw [if_neg hex] at h; simp at h

theorem nodeOf_cons_none {i : F} {w : List F} {u : Ctx} {Jp : (LA F Con Rol) → Prop}
    (hw : nodeOf st rk q w = some (u, Jp)) (h : nodeOf st rk q (i :: w) = none) :
    (¬ ∃ a : (LA F Con Rol), a.isF i = true ∧ Jp a) ∨ st.succ u i = none := by
  classical
  simp only [nodeOf, hw] at h
  by_cases hex : ∃ a : (LA F Con Rol), a.isF i = true ∧ Jp a
  · rw [if_pos hex] at h
    rcases hs : st.succ u i with _ | v'
    · exact Or.inr rfl
    · rw [hs] at h; simp at h
  · exact Or.inl hex

/-- Hypotheses of the completeness theorem besides closure. -/
structure Shape : Prop where
  notTarget : ∀ u i, st.succ u i ≠ some q
  rootBody : ∀ c ∈ st.S q, c.neg = ∅
  noBot : PClause.bot ∉ st.S q
  bodyV : ∀ v, v ≠ q → ∀ c ∈ st.S v, ∀ a ∈ c.neg, a.isV = true
  coreV : ∀ v, v ≠ q → ∀ a ∈ st.core v, a.isV = true
  irrefl : ∀ v a, ¬ ord v a a
  rkInj : ∀ v, Function.Injective (rk v)
  ordOK : ∀ v, ∀ c ∈ st.S v, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ord v a b → rk v a < rk v b
  lower : ∀ v, v ≠ q → LowerSet (rk v) (fun a => a.isV = true)

variable {O st ord rk q}

/-- What holds at every node. -/
def Good (v : Ctx) (J : (LA F Con Rol) → Prop) : Prop :=
  (∀ c ∈ st.S v, c.sat J) ∧ (∀ a, J a → Supp (ord v) (st.S v) J a)

/-- Interface clauses of a child hold under the parent's values (Pred). -/
theorem child_interface (hcl : ClosedG O st ord) (hsh : Shape st ord rk q)
    {u v : Ctx} {i : F} {Jp : (LA F Con Rol) → Prop} (hgood : Good (st := st) (ord := ord) u Jp)
    (hs : st.succ u i = some v) :
    ∀ c ∈ st.S v, (∀ a ∈ lits c, a.isV = true) → c.sat (fun a => Jp (up i a)) := by
  classical
  intro c hc hall hbody
  have hvq : v ≠ q := fun h => hsh.notTarget u i (h ▸ hs)
  have hcore : ∀ a ∈ st.core v, Jp (up i a) := by
    intro a ha
    obtain ⟨d, hd, hdn, hdp⟩ := hcl.coreFact u i v hs a ha
    obtain ⟨x, hx, hJx⟩ := hgood.1 d hd (by
      intro b hb; have := hdn hb; simp [unitC] at this)
    have : x = up i a := by simpa [unitC] using hdp hx
    exact this ▸ hJx
  have htrue : ∀ a ∈ c.neg ∪ st.core v, Jp (up i a) := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hbody a h
    · exact hcore a h
  have hVall : ∀ a ∈ c.neg ∪ st.core v, a.isV = true := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hall a (mem_lits.2 (Or.inl h))
    · exact hsh.coreV v hvq a h
  let prem : (LA F Con Rol) → (PClause (LA F Con Rol)) := fun a =>
    if h : Jp (up i a) then Classical.choose (hgood.2 _ h) else PClause.bot
  have hprem : ∀ a, (h : Jp (up i a)) → prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a) ∧
      (∀ b ∈ (prem a).neg, Jp b) ∧ ∀ b ∈ (prem a).pos, b ≠ up i a → ¬ Jp b := by
    intro a h
    have := Classical.choose_spec (hgood.2 _ h)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(c.neg ∪ st.core v) := by
    intro a ha b hb hab
    have hJa := htrue a ha
    have hJb := htrue b hb
    exact up_injOn i (hVall a ha) (hVall b hb)
      (supp_inj (hprem a hJa).2 (hprem b hJb).2.1 hJb hab)
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.pred u i v hs c hc
    (fun a ha => hall a (mem_lits.2 (Or.inl ha))) (fun a ha => hall a (mem_lits.2 (Or.inr ha)))
    prem (fun a ha => ⟨(hprem a (htrue a ha)).1, (hprem a (htrue a ha)).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := hgood.1 d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdn hb)
    exact (hprem a (htrue a ha)).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a (htrue a ha)).2.2.2 x hxa.2 hxa.1)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact ⟨b, hb, hJx⟩

/-- A subsumed hypothesis of a true atom is a support, given that the clause
set is satisfied. -/
theorem supp_of_hyp {lt : (LA F Con Rol) → (LA F Con Rol) → Prop} (hirr : ∀ a, ¬ lt a a) {S : Finset (PClause (LA F Con Rol))}
    {J : (LA F Con Rol) → Prop} (hsat : ∀ c ∈ S, c.sat J) {a : (LA F Con Rol)} (hJa : J a)
    (hsub : Subsumed (hyp a) S) : Supp lt S J a := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  have hdn' : ∀ b ∈ d.neg, b = a := fun b hb => by simpa [hyp] using hdn hb
  have hdp' : ∀ b ∈ d.pos, b = a := fun b hb => by simpa [hyp] using hdp hb
  obtain ⟨x, hx, _⟩ := hsat d hd (fun b hb => (hdn' b hb) ▸ hJa)
  have hxa := hdp' x hx
  subst hxa
  refine ⟨d, hd, ⟨hx, fun b hb => ?_⟩, fun b hb => (hdn' b hb) ▸ hJa, fun b hb hne =>
    absurd (hdp' b hb) hne⟩
  rw [hdp' b hb]; exact hirr _

/-- A covering clause gives the child a support for `down a` when the
parent's clause `c` supports `a`. -/
theorem supp_of_covers {u v : Ctx} {i : F} {Jp Jc : (LA F Con Rol) → Prop}
    (hirr : ∀ a, ¬ ord v a a) (hsatp : ∀ c ∈ st.S u, c.sat Jp)
    (hsatc : ∀ c ∈ st.S v, c.sat Jc) (hJc : ∀ b, b.isV = true → (Jc b ↔ Jp (up i b)))
    {c d : PClause (LA F Con Rol)} {a : LA F Con Rol}
    (hcn : ∀ b ∈ c.neg, Jp b) (hcp : ∀ b ∈ c.pos, b ≠ a → ¬ Jp b)
    (hd : d ∈ st.S v) (hcov : SuccCovers ord st u i v c a d) :
    Supp (ord v) (st.S v) Jc (down a) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hcov
  have hrest : ∀ x ∈ c.pos.erase a, ¬ Jp x := fun x hx =>
    hcp x (Finset.mem_erase.1 hx).2 (Finset.mem_erase.1 hx).1
  have hbody : ∀ b ∈ d.neg, Jc b := by
    intro b hb
    obtain ⟨hV, e, he, -, hen, hep⟩ := h1 b hb
    obtain ⟨x, hx, hJx⟩ := hsatp e he (fun y hy => hcn y (hen hy))
    by_cases hxb : x = up i b
    · exact (hJc b hV).2 (hxb ▸ hJx)
    · exact absurd hJx (hrest x (hep (Finset.mem_erase.2 ⟨hxb, hx⟩)))
  have hoth : ∀ b ∈ d.pos, b ≠ down a → ¬ Jc b := fun b hb hne hJ =>
    hrest _ (h2 b hb hne).2 ((hJc b (h2 b hb hne).1).1 hJ)
  obtain ⟨x, hx, hJx⟩ := hsatc d hd hbody
  have hxa : x = down a := by
    by_contra hne; exact hoth x hx hne hJx
  subst hxa
  refine ⟨d, hd, ⟨hx, fun b hb => ?_⟩, hbody, hoth⟩
  by_cases hb' : b = down a
  · subst hb'; exact hirr _
  · exact h3 b hb hb'

/-- Delivery: an interface atom of the child whose parent image is supported
is supported in the child (generalised Succ for successor atoms, r-Succ for
the predecessor's own concepts). -/
theorem deliver (hcl : ClosedG O st ord) {u v : Ctx} {i : F} {Jp Jc : (LA F Con Rol) → Prop}
    (hirr : ∀ a, ¬ ord v a a) (hsatp : ∀ c ∈ st.S u, c.sat Jp)
    (hsatc : ∀ c ∈ st.S v, c.sat Jc) (hJc : ∀ b, b.isV = true → (Jc b ↔ Jp (up i b)))
    (hs : st.succ u i = some v) {a : (LA F Con Rol)} (ha : a.isV = true) (hJa : Jc a)
    (hsupp : Supp (ord u) (st.S u) Jp (up i a)) :
    Supp (ord v) (st.S v) Jc a := by
  obtain ⟨c, hc, hmax, hcn, hcp⟩ := hsupp
  have viaSucc : (up i a).isF i = true → down (up i a) = a → Supp (ord v) (st.S v) Jc a := by
    intro hF hdu
    obtain ⟨v', hv', d, hd, hcov⟩ := hcl.succ u c hc i (up i a) hF hmax
    rw [hs] at hv'; cases hv'
    have := supp_of_covers hirr hsatp hsatc hJc hcn hcp hd hcov
    rwa [hdu] at this
  cases a with
  | cx B => exact viaSucc (by simp [up, LA.isF]) rfl
  | cn B n =>
    cases n with
    | f _ => simp [LA.isV] at ha
    | y =>
      exact supp_of_hyp hirr hsatc hJa (hcl.rsucc u c hc B (by simpa [up] using hmax) i v hs)
  | out R n =>
    cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [up, LA.isF]) rfl
  | inn R n =>
    cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [up, LA.isF]) rfl

/-- Every node satisfies its context's clauses and supports its true atoms. -/
theorem node_good (hcl : ClosedG O st ord) (hsh : Shape st ord rk q) :
    ∀ (w : List F) (v : Ctx) (J : (LA F Con Rol) → Prop), nodeOf st rk q w = some (v, J) →
      Good (st := st) (ord := ord) v J ∧ (w = [] → v = q) ∧ (w ≠ [] → v ≠ q) := by
  classical
  intro w
  induction w with
  | nil =>
    intro v J h
    rw [nodeOf_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hsat := local_sat (rk q) (st.S q) (fun _ => False) (fun _ => False) (hsh.rkInj q)
      (fun _ _ h _ => h) (fun c hc a ha => by simp [hsh.rootBody c hc] at ha)
      (fun c hc hall => by
        exfalso
        have : lits c = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha => hall a ha)
        exact hsh.noBot (lits_eq_empty_bot c this ▸ hc))
    refine ⟨⟨hsat, fun a ha => produced_supp (rk q) (st.S q) _ _ (ord q) (hsh.irrefl q)
      (hsh.ordOK q) (fun h => h) ha⟩, fun _ => rfl, fun h => absurd rfl h⟩
  | cons i w ih =>
    intro v Jc h
    obtain ⟨u, Jp, hw, hs, -, rfl⟩ := nodeOf_cons_eq st rk q h
    obtain ⟨hgood, -, -⟩ := ih u Jp hw
    have hvq : v ≠ q := fun h => hsh.notTarget u i (h ▸ hs)
    have hsat := local_sat (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a))
      (hsh.rkInj v) (hsh.lower v hvq) (hsh.bodyV v hvq)
      (child_interface hcl hsh hgood hs)
    refine ⟨⟨hsat, fun a ha => ?_⟩, fun h => absurd h (List.cons_ne_nil _ _), fun _ => hvq⟩
    by_cases hV : a.isV = true
    · have hJ : Jp (up i a) :=
        (ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a)) hV).1 ha
      exact deliver hcl (hsh.irrefl v) hgood.1 hsat
        (fun b hb => ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true)
          (fun a => Jp (up i a)) hb) hs hV ha (hgood.2 _ hJ)
    · exact produced_supp (rk v) (st.S v) _ _ (ord v) (hsh.irrefl v) (hsh.ordOK v) hV ha

end Unfold

/-! ## The global interpretation -/

section Global

variable (st : CState F Con Rol Ctx) (rk : Ctx → LA F Con Rol → ℕ) (q : Ctx)

/-- A path is a node of the unfolding. -/
def Alive (w : List F) : Prop := (nodeOf st rk q w).isSome = true

/-- Truth of a local atom at a node. -/
def Jof (w : List F) (a : LA F Con Rol) : Prop :=
  ∃ v J, nodeOf st rk q w = some (v, J) ∧ J a

/-- The domain of the model: the nodes. -/
def Dom := {w : List F // Alive st rk q w}

/-- Edges are read off the child: `R(d, e)` holds when `d` is a child of `e`
whose `R(x,y)` is true, or `e` is a child of `d` whose `R(y,x)` is true. -/
def roleL (R : Rol) (d e : List F) : Prop :=
  (∃ i, d = i :: e ∧ Jof st rk q d (.out R .y)) ∨ (∃ i, e = i :: d ∧ Jof st rk q e (.inn R .y))

open Classical in
/-- The model built from the unfolding. A Skolem function without a child
returns the node itself; no atom over such a term is true locally. -/
noncomputable def model : Interp F Con Rol (Dom st rk q) where
  conc B d := Jof st rk q d.1 (.cx B)
  role R d e := roleL st rk q R d.1 e.1
  fn i d := if h : Alive st rk q (i :: d.1) then ⟨i :: d.1, h⟩ else d

/-- The root node. -/
def root : Dom st rk q := ⟨[], rfl⟩

/-- The node a neighbour term denotes. -/
def tnode (w : List F) : NT F → List F
  | .y => w.tail
  | .f i => i :: w

/-- Global value of a local atom at a node. -/
def gval (w : List F) : LA F Con Rol → Prop
  | .cx B => Jof st rk q w (.cx B)
  | .cn B n => Jof st rk q (tnode w n) (.cx B)
  | .out R n => roleL st rk q R w (tnode w n)
  | .inn R n => roleL st rk q R (tnode w n) w

/-- A neighbour term denotes a node. -/
def NOK (w : List F) : NT F → Prop
  | .y => w ≠ []
  | .f i => Alive st rk q (i :: w)

def nbrOf : LA F Con Rol → Option (NT F)
  | .cx _ => none
  | .cn _ n => some n
  | .out _ n => some n
  | .inn _ n => some n

variable {st rk q}

theorem Jof_iff {w : List F} {v : Ctx} {J : LA F Con Rol → Prop}
    (h : nodeOf st rk q w = some (v, J)) (a : LA F Con Rol) : Jof st rk q w a ↔ J a := by
  constructor
  · rintro ⟨v', J', h', hJ⟩
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact hJ
  · intro hJ; exact ⟨v, J, h, hJ⟩

theorem child_iff {i : F} {w : List F} {u v : Ctx} {Jp Jc : LA F Con Rol → Prop}
    (hw : nodeOf st rk q w = some (u, Jp)) (hc : nodeOf st rk q (i :: w) = some (v, Jc))
    {a : LA F Con Rol} (ha : a.isV = true) : Jc a ↔ Jp (up i a) := by
  obtain ⟨u', Jp', hw', -, -, rfl⟩ := nodeOf_cons_eq st rk q hc
  rw [hw] at hw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact ItrueOver_of_V _ _ _ _ ha

theorem list_ne_cons_cons (w : List F) (k i : F) : w ≠ k :: i :: w := by
  intro h
  have := congrArg List.length h
  simp only [List.length_cons] at this
  omega

theorem list_ne_cons (w : List F) (k : F) : w ≠ k :: w := by
  intro h
  have := congrArg List.length h
  simp only [List.length_cons] at this
  omega

theorem alive_iff {w : List F} : Alive st rk q w ↔ ∃ v J, nodeOf st rk q w = some (v, J) := by
  unfold Alive
  constructor
  · intro h
    rcases hn : nodeOf st rk q w with _ | ⟨v, J⟩
    · rw [hn] at h; simp at h
    · exact ⟨v, J, rfl⟩
  · rintro ⟨v, J, h⟩; rw [h]; rfl

/-- Local and global values agree at every node. -/
theorem agree {w : List F} {v : Ctx} {J : LA F Con Rol → Prop}
    (h : nodeOf st rk q w = some (v, J)) (a : LA F Con Rol)
    (hn : ∀ n, nbrOf a = some n → NOK st rk q w n) : J a ↔ gval st rk q w a := by
  cases a with
  | cx B => exact (Jof_iff h _).symm
  | cn B n =>
    cases n with
    | f i =>
      obtain ⟨v', Jc, hc⟩ := alive_iff.1 (hn _ rfl)
      show J _ ↔ Jof st rk q (i :: w) _
      rw [Jof_iff hc, child_iff h hc (a := .cx B) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨u, Jp, hp, -, -, -⟩ := nodeOf_cons_eq st rk q h
      show J _ ↔ Jof st rk q p _
      rw [Jof_iff hp, child_iff hp h (a := .cn B .y) rfl]; rfl
  | out R n =>
    cases n with
    | f i =>
      obtain ⟨v', Jc, hc⟩ := alive_iff.1 (hn _ rfl)
      show J _ ↔ roleL st rk q R w (i :: w)
      have : roleL st rk q R w (i :: w) ↔ Jof st rk q (i :: w) (.inn R .y) := by
        constructor
        · rintro (⟨k, hk, -⟩ | ⟨k, hk, hJ⟩)
          · exact absurd hk (list_ne_cons_cons w k i)
          · exact hJ
        · intro hJ; exact Or.inr ⟨i, rfl, hJ⟩
      rw [this, Jof_iff hc, child_iff h hc (a := .inn R .y) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      show J _ ↔ roleL st rk q R (i :: p) p
      have : roleL st rk q R (i :: p) p ↔ Jof st rk q (i :: p) (.out R .y) := by
        constructor
        · rintro (⟨k, hk, hJ⟩ | ⟨k, hk, -⟩)
          · exact hJ
          · exact absurd hk (list_ne_cons_cons p k i)
        · intro hJ; exact Or.inl ⟨i, rfl, hJ⟩
      rw [this, Jof_iff h]
  | inn R n =>
    cases n with
    | f i =>
      obtain ⟨v', Jc, hc⟩ := alive_iff.1 (hn _ rfl)
      show J _ ↔ roleL st rk q R (i :: w) w
      have : roleL st rk q R (i :: w) w ↔ Jof st rk q (i :: w) (.out R .y) := by
        constructor
        · rintro (⟨k, hk, hJ⟩ | ⟨k, hk, -⟩)
          · exact hJ
          · exact absurd hk (list_ne_cons_cons w k i)
        · intro hJ; exact Or.inl ⟨i, rfl, hJ⟩
      rw [this, Jof_iff hc, child_iff h hc (a := .out R .y) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      show J _ ↔ roleL st rk q R p (i :: p)
      have : roleL st rk q R p (i :: p) ↔ Jof st rk q (i :: p) (.inn R .y) := by
        constructor
        · rintro (⟨k, hk, -⟩ | ⟨k, hk, hJ⟩)
          · exact absurd hk (list_ne_cons_cons p k i)
          · exact hJ
        · intro hJ; exact Or.inr ⟨i, rfl, hJ⟩
      rw [this, Jof_iff h]

/-- Two nodes are neighbours. -/
def Bound (w u : List F) : Prop := (∃ k, w = k :: u) ∨ (∃ k, u = k :: w)

open Classical in
/-- The neighbour term naming `u` as seen from `w`. -/
noncomputable def nbrT (w u : List F) : NT F :=
  if ∃ k, w = k :: u then .y else
    match u with
    | i :: _ => .f i
    | [] => .y

theorem tnode_nbrT {w u : List F} (hb : Bound w u) : tnode w (nbrT w u) = u := by
  classical
  unfold nbrT
  by_cases hp : ∃ k, w = k :: u
  · rw [if_pos hp]; obtain ⟨k, rfl⟩ := hp; rfl
  · rw [if_neg hp]
    rcases hb with h | ⟨k, rfl⟩
    · exact absurd h hp
    · rfl

theorem NOK_nbrT {w u : List F} (hb : Bound w u) (hu : Alive st rk q u) :
    NOK st rk q w (nbrT w u) := by
  classical
  unfold nbrT
  by_cases hp : ∃ k, w = k :: u
  · rw [if_pos hp]; obtain ⟨k, rfl⟩ := hp; exact List.cons_ne_nil _ _
  · rw [if_neg hp]
    rcases hb with h | ⟨k, rfl⟩
    · exact absurd h hp
    · exact hu

variable {O : List (OClause F Con Rol)} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}

theorem evalO_val (d : Dom st rk q) (e : ℕ → Dom st rk q) (t : OT F)
    (hz : ∀ j, t = .z j → Bound d.1 (e j).1)
    (hf : ∀ i, t = .f i → Alive st rk q (i :: d.1)) :
    (evalO (model st rk q) d e t).1 = tnode d.1 (instT (fun j => nbrT d.1 (e j).1) t) := by
  classical
  cases t with
  | z j => exact (tnode_nbrT (hz j rfl)).symm
  | f i =>
    show (if h : Alive st rk q (i :: d.1) then (⟨i :: d.1, h⟩ : Dom st rk q) else d).1 = i :: d.1
    rw [dif_pos (hf i rfl)]

theorem holdsO_iff (d : Dom st rk q) (e : ℕ → Dom st rk q) (a : OA F Con Rol)
    (hz : ∀ j, a.term? = some (.z j) → Bound d.1 (e j).1)
    (hf : ∀ i, a.term? = some (.f i) → Alive st rk q (i :: d.1)) :
    holdsO (model st rk q) d e a ↔ gval st rk q d.1 (inst (fun j => nbrT d.1 (e j).1) a) := by
  cases a with
  | cx B => exact Iff.rfl
  | cn B t =>
    have hv := evalO_val d e t (fun j h => hz j (by rw [h]; rfl)) (fun i h => hf i (by rw [h]; rfl))
    show Jof st rk q (evalO (model st rk q) d e t).1 _ ↔ _
    rw [hv]; rfl
  | out R t =>
    have hv := evalO_val d e t (fun j h => hz j (by rw [h]; rfl)) (fun i h => hf i (by rw [h]; rfl))
    show roleL st rk q R d.1 (evalO (model st rk q) d e t).1 ↔ _
    rw [hv]; rfl
  | inn R t =>
    have hv := evalO_val d e t (fun j h => hz j (by rw [h]; rfl)) (fun i h => hf i (by rw [h]; rfl))
    show roleL st rk q R (evalO (model st rk q) d e t).1 d.1 ↔ _
    rw [hv]; rfl

theorem guard_bound (d : Dom st rk q) (e : ℕ → Dom st rk q) {g : OA F Con Rol} {j : ℕ}
    (hg : g.guards j) (hh : holdsO (model st rk q) d e g) : Bound d.1 (e j).1 := by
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

theorem nbrOf_inst (σ : ℕ → NT F) (a : OA F Con Rol) (n : NT F)
    (h : nbrOf (inst σ a) = some n) :
    (∃ j, a.term? = some (.z j) ∧ n = σ j) ∨ (∃ i, a.term? = some (.f i) ∧ n = .f i) := by
  cases a with
  | cx _ => simp [inst, nbrOf] at h
  | cn _ t => cases t <;> simp_all [inst, nbrOf, instT, OA.term?]
  | out _ t => cases t <;> simp_all [inst, nbrOf, instT, OA.term?]
  | inn _ t => cases t <;> simp_all [inst, nbrOf, instT, OA.term?]

theorem inst_isF (σ : ℕ → NT F) (a : OA F Con Rol) (i : F) (h : a.term? = some (.f i)) :
    (inst σ a).isF i = true := by
  cases a with
  | cx _ => simp [OA.term?] at h
  | cn _ t => cases t <;> simp_all [inst, instT, OA.term?, LA.isF]
  | out _ t => cases t <;> simp_all [inst, instT, OA.term?, LA.isF]
  | inn _ t => cases t <;> simp_all [inst, instT, OA.term?, LA.isF]

/-- A true local atom over `f_i(x)` makes the child `f_i :: w` a node. -/
theorem alive_of_true (hcl : ClosedG O st ord) (hsh : Shape st ord rk q)
    {w : List F} {v : Ctx} {J : LA F Con Rol → Prop} (h : nodeOf st rk q w = some (v, J))
    {i : F} {x : LA F Con Rol} (hx : x.isF i = true) (hJ : J x) : Alive st rk q (i :: w) := by
  classical
  by_contra hdead
  have hnone : nodeOf st rk q (i :: w) = none := by
    unfold Alive at hdead
    rcases hn : nodeOf st rk q (i :: w) with _ | p
    · rfl
    · rw [hn] at hdead; simp at hdead
  obtain ⟨hgood, -, -⟩ := node_good hcl hsh w v J h
  rcases nodeOf_cons_none st rk q h hnone with hno | hs
  · exact hno ⟨x, hx, hJ⟩
  · obtain ⟨c, hc, hmax, -, -⟩ := hgood.2 x hJ
    obtain ⟨v', hv', -⟩ := hcl.succ v c hc i x hx hmax
    rw [hs] at hv'; cases hv'

/-- **The unfolding is a model of the ontology.** -/
theorem model_sat (hcl : ClosedG O st ord) (hsh : Shape st ord rk q)
    (hg : ∀ oc ∈ O, oc.Guarded) : Model (model st rk q) O := by
  classical
  intro oc hoc d e hbody
  obtain ⟨v, J, hnode⟩ := alive_iff.1 d.2
  obtain ⟨hgood, -, -⟩ := node_good hcl hsh d.1 v J hnode
  obtain ⟨hnoF, hguard⟩ := hg oc hoc
  let σ : ℕ → NT F := fun j => nbrT d.1 (e j).1
  have hbound : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → Bound d.1 (e j).1 := by
    intro a ha j hj
    obtain ⟨g, hgb, hgj⟩ := hguard a ha j hj
    exact guard_bound d e hgj (hbody g hgb)
  have hnok : ∀ a ∈ oc.body ++ oc.head, (∀ i, a.term? = some (.f i) → Alive st rk q (i :: d.1)) →
      ∀ n, nbrOf (inst σ a) = some n → NOK st rk q d.1 n := by
    intro a ha hfa n hn
    rcases nbrOf_inst σ a n hn with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact NOK_nbrT (hbound a ha j hj) (e j).2
    · exact hfa i hi
  have hbodyJ : ∀ x ∈ instBody σ oc, J x := by
    intro x hx
    simp only [instBody, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_left _ ha
    have hfa : ∀ i, a.term? = some (.f i) → Alive st rk q (i :: d.1) := by
      intro i hi
      have := hnoF a ha
      simp [OA.hasF, hi] at this
    rw [agree hnode _ (hnok a hab hfa)]
    exact (holdsO_iff d e a (hbound a hab) hfa).1 (hbody a ha)
  obtain ⟨x, hx, hJx⟩ := inst_sat (hcl.hyper v) hgood.1 hgood.2 oc hoc σ hbodyJ
  simp only [instHead, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have hab : a ∈ oc.body ++ oc.head := List.mem_append_right _ ha
  have hfa : ∀ i, a.term? = some (.f i) → Alive st rk q (i :: d.1) :=
    fun i hi => alive_of_true hcl hsh hnode (inst_isF σ a i hi) hJx
  refine ⟨a, ha, (holdsO_iff d e a (hbound a hab) hfa).2 ?_⟩
  exact (agree hnode _ (hnok a hab hfa)).1 hJx

/-- The root satisfies the core of the root context. -/
theorem model_core (hcl : ClosedG O st ord) (hsh : Shape st ord rk q) {A : Con}
    (hA : LA.cx A ∈ st.core q) : (model st rk q).conc A (root st rk q) := by
  obtain ⟨hgood, -, -⟩ := node_good hcl hsh [] q _ (nodeOf_nil st rk q)
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.core q _ hA
  obtain ⟨x, hx, hJx⟩ := hgood.1 d hd (fun b hb => by have := hdn hb; simp [unitC] at this)
  have : x = .cx A := by simpa [unitC] using hdp hx
  subst this
  exact (Jof_iff (nodeOf_nil st rk q) _).2 hJx

/-- Readout: a concept whose atom is rank-least among head atoms of the root
clauses is false at the root unless the unit `→ B(x)` is in the root. -/
theorem model_readout {B : Con}
    (hrootBody : ∀ c ∈ st.S q, c.neg = ∅)
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a)
    (hunit : unitC (.cx B) ∉ st.S q) : ¬ (model st rk q).conc B (root st rk q) := by
  intro h
  have hJ := (Jof_iff (nodeOf_nil st rk q) _).1 h
  rw [ItrueOver_def] at hJ
  rcases hJ with ⟨hf, -⟩ | ⟨-, c, hc, hsm, -, -⟩
  · exact hf
  · apply hunit
    have hpos : c.pos = {.cx B} := by
      ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb
        by_contra hne
        have h1 := hmin c hc b hb hne
        have h2 := hsm.2.2 b (mem_lits.2 (Or.inr hb)) hne
        omega
      · rintro rfl; exact hsm.1
    have hneg := hrootBody c hc
    rcases c with ⟨cn, cp⟩
    simp only at hpos hneg
    subst hpos; subst hneg
    exact hc

/-- **Completeness of the closure conditions.**  A closed context structure
whose root context `q` does not contain `⊥` has a model of the ontology in
which the root's core concepts hold at an element; when `B(x)` is rank-least
among the head atoms of the root and the unit `→ B(x)` is absent, `B` fails
there. -/
theorem completeness (hcl : ClosedG O st ord) (hsh : Shape st ord rk q)
    (hg : ∀ oc ∈ O, oc.Guarded) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I O ∧
      (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) →
        unitC (.cx B) ∉ st.S q → ¬ I.conc B d :=
  ⟨Dom st rk q, model st rk q, root st rk q, model_sat hcl hsh hg,
    fun _ hA => model_core hcl hsh hA,
    fun _ hmin hunit => model_readout hsh.rootBody hmin hunit⟩

/-- Completeness for the model's own closure (Succ by hypotheses). -/
theorem completeness_hyp (hcl : Closed O st ord) (hsh : Shape st ord rk q)
    (hg : ∀ oc ∈ O, oc.Guarded) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I O ∧
      (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) →
        unitC (.cx B) ∉ st.S q → ¬ I.conc B d :=
  completeness hcl.toG hsh hg

end Global

end ContextCalculus.CBAlg
