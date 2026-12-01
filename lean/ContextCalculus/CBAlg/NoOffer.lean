import ContextCalculus.CBAlg.Completeness

/-!
# Completeness without the predecessor-label offer

The engine offers the labels `B(y) → B(y)` (r-Succ, `rsucc_pool_eligible`)
only when some clause has a backward role atom `R(s,x)` with `s ≠ x`
(engine.rs `clause_enables_rsucc`); in the model these are exactly the `inn`
atoms.  This file proves that the offer is not needed when no ontology clause
has an `inn` atom: given three clause-shape invariants that the procedure
maintains in that case (`NoOfferInv`), the closure conditions without the
offer already give the model.

The reason: without backward roles, no clause holds `R(f(x),x)` or `R(x,y)`,
so at every node the edge to the predecessor read backwards is false, every
ontology instance that sends a neighbour variable to `y` has a false guard,
and the labels `B(y)` are never resolved.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Closure without the predecessor-label offer. -/
structure Closed0 (O : List (OClause F Con Rol)) (st : CState F Con Rol Ctx)
    (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, Subsumed (unitC a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
    (∀ a ∈ instBody σ oc, prem a ∈ st.S v ∧ MaxIn (ord v) (prem a) a) →
    Set.InjOn prem ↑(instBody σ oc) →
    Subsumed (hyperRes σ oc prem) (st.S v)
  succ : ∀ u, ∀ c ∈ st.S u, ∀ (i : F) (a : LA F Con Rol), a.isF i = true → MaxIn (ord u) c a →
    ∃ v, st.succ u i = some v ∧ Subsumed (hyp (down a)) (st.S v)
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v,
    (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) →
    Subsumed (predRes i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v, Subsumed (unitC (up i a)) (st.S u)

theorem Closed.toClosed0 {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
    {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} (h : Closed O st ord) : Closed0 O st ord :=
  ⟨h.core, h.hyper, h.succ, h.pred, h.coreFact⟩

/-- Closure without the offer, with the generalised Succ condition. -/
structure Closed0G (O : List (OClause F Con Rol)) (st : CState F Con Rol Ctx)
    (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) : Prop where
  core : ∀ v, ∀ a ∈ st.core v, Subsumed (unitC a) (st.S v)
  hyper : ∀ v, ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
    (∀ a ∈ instBody σ oc, prem a ∈ st.S v ∧ MaxIn (ord v) (prem a) a) →
    Set.InjOn prem ↑(instBody σ oc) →
    Subsumed (hyperRes σ oc prem) (st.S v)
  succ : SuccCov st ord
  pred : ∀ u i v, st.succ u i = some v → ∀ c ∈ st.S v,
    (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ st.core v) →
    Subsumed (predRes i c (st.core v) prem) (st.S u)
  coreFact : ∀ u i v, st.succ u i = some v → ∀ a ∈ st.core v, Subsumed (unitC (up i a)) (st.S u)

theorem Closed0.toG {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
    {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} (h : Closed0 O st ord) : Closed0G O st ord :=
  ⟨h.core, h.hyper, fun u c hc i a ha hmax => by
    obtain ⟨v, hv, hsub⟩ := h.succ u c hc i a ha hmax
    exact ⟨v, hv, covers_of_hyp hc ha hmax hsub⟩, h.pred, h.coreFact⟩

theorem ClosedG.toClosed0G {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
    {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} (h : ClosedG O st ord) : Closed0G O st ord :=
  ⟨h.core, h.hyper, h.succ, h.pred, h.coreFact⟩

/-- Atoms of the form `B(y)`. -/
def isCnY : LA F Con Rol → Bool
  | .cn _ .y => true
  | _ => false

/-- Atoms of the form `R(f(x), x)`. -/
def isInnF : LA F Con Rol → Bool
  | .inn _ (.f _) => true
  | _ => false

/-- Atoms of the form `R(x, y)`. -/
def isOutY : LA F Con Rol → Bool
  | .out _ .y => true
  | _ => false

/-- The ontology has no backward role atom. -/
def OClause.NoInn (oc : OClause F Con Rol) : Prop :=
  ∀ a ∈ oc.body ++ oc.head, ∀ R t, a ≠ .inn R t

/-- Shape invariants of runs without the offer: no clause head holds
`R(f(x),x)` or `R(x,y)`. -/
structure NoOfferShape (st : CState F Con Rol Ctx) : Prop where
  noInnF : ∀ v, ∀ c ∈ st.S v, ∀ a ∈ c.pos, isInnF a = false
  noOutY : ∀ v, ∀ c ∈ st.S v, ∀ a ∈ c.pos, isOutY a = false

section

variable {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
  {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} {rk : Ctx → LA F Con Rol → ℕ} {q : Ctx}

/-- What holds at every node without the offer. -/
def Good0 (st : CState F Con Rol Ctx) (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (v : Ctx) (J : LA F Con Rol → Prop) : Prop :=
  (∀ c ∈ st.S v, c.sat J) ∧ (∀ a, J a → isCnY a = false → Supp (ord v) (st.S v) J a) ∧
    (∀ R, ¬ J (.out R .y)) ∧ ∀ R i, ¬ J (.inn R (.f i))

/-- Hyper closure, supports of the atoms other than `B(y)`, and a false
backward edge give every local instance. -/
theorem inst_sat0 {S : Finset (PClause (LA F Con Rol))} {lt : LA F Con Rol → LA F Con Rol → Prop}
    {J : LA F Con Rol → Prop}
    (hhyper : ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
      (∀ a ∈ instBody σ oc, prem a ∈ S ∧ MaxIn lt (prem a) a) →
      Set.InjOn prem ↑(instBody σ oc) → Subsumed (hyperRes σ oc prem) S)
    (hsat : ∀ c ∈ S, c.sat J) (hsupp : ∀ a, J a → isCnY a = false → Supp lt S J a)
    (hout : ∀ R, ¬ J (.out R .y))
    (hg : ∀ oc ∈ O, oc.Guarded) (hni : ∀ oc ∈ O, oc.NoInn) :
    ∀ oc ∈ O, ∀ σ : ℕ → NT F, (∀ a ∈ instBody σ oc, J a) → ∃ a ∈ instHead σ oc, J a := by
  intro oc hoc σ hbody
  have hncy : ∀ a ∈ instBody σ oc, isCnY a = false := by
    intro a ha
    simp only [instBody, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    cases b with
    | cx _ => rfl
    | out _ _ => rfl
    | inn _ _ => rfl
    | cn B t =>
      cases t with
      | f _ => rfl
      | z j =>
        cases hσ : σ j with
        | f _ => simp [inst, instT, hσ, isCnY]
        | y =>
          exfalso
          obtain ⟨g, hgb, hgj⟩ := (hg oc hoc).2 _ (List.mem_append_left _ hb) j rfl
          cases g with
          | cx _ => exact hgj.elim
          | cn _ _ => exact hgj.elim
          | inn R t => exact hni oc hoc _ (List.mem_append_left _ hgb) R t rfl
          | out R t =>
            cases t with
            | f _ => exact hgj.elim
            | z k =>
              have hk : k = j := hgj
              subst hk
              apply hout R
              have := hbody (inst σ (.out R (.z k))) (by
                simp only [instBody, List.mem_toFinset, List.mem_map]; exact ⟨_, hgb, rfl⟩)
              simpa [inst, instT, hσ] using this
  classical
  let prem : LA F Con Rol → PClause (LA F Con Rol) := fun a =>
    if h : J a ∧ isCnY a = false then Classical.choose (hsupp a h.1 h.2) else PClause.bot
  have hprem : ∀ a ∈ instBody σ oc, prem a ∈ S ∧ MaxIn lt (prem a) a ∧
      (∀ b ∈ (prem a).neg, J b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ J b := by
    intro a ha
    have h : J a ∧ isCnY a = false := ⟨hbody a ha, hncy a ha⟩
    have := Classical.choose_spec (hsupp a h.1 h.2)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(instBody σ oc) := by
    intro a ha b hb hab
    exact supp_inj (hprem a ha).2 (hprem b hb).2.1 (hbody b hb) hab
  obtain ⟨d, hd, hdneg, hdpos⟩ := hhyper oc hoc σ prem
    (fun a ha => ⟨(hprem a ha).1, (hprem a ha).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := hsat d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdneg hb)
    exact (hprem a ha).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdpos hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a ha).2.2.2 x hxa.2 hxa.1)
  · exact ⟨x, h, hJx⟩

theorem up_not_cnY (i : F) (a : LA F Con Rol) (ha : a.isV = true) : isCnY (up i a) = false := by
  cases a with
  | cx _ => rfl
  | cn _ n => cases n <;> simp_all [up, LA.isV, isCnY]
  | out _ n => cases n <;> simp_all [up, LA.isV, isCnY]
  | inn _ n => cases n <;> simp_all [up, LA.isV, isCnY]

/-- An atom outside the interface that no clause head holds is false in the
candidate model. -/
theorem not_produced {rk' : LA F Con Rol → ℕ} {S : Finset (PClause (LA F Con Rol))}
    {V : LA F Con Rol → Prop} {α : LA F Con Rol → Prop} {a : LA F Con Rol} (hV : ¬ V a)
    (hno : ∀ c ∈ S, a ∉ c.pos) : ¬ ItrueOver rk' S V α a := by
  intro h
  rw [ItrueOver_def] at h
  rcases h with ⟨h, -⟩ | ⟨-, c, hc, hsm, -, -⟩
  · exact hV h
  · exact hno c hc hsm.1

theorem child_interface0 (hcl : Closed0G O st ord) (hsh : Shape st ord rk q)
    {u v : Ctx} {i : F} {Jp : LA F Con Rol → Prop} (hgood : Good0 st ord u Jp)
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
  let prem : LA F Con Rol → PClause (LA F Con Rol) := fun a =>
    if h : Jp (up i a) ∧ isCnY (up i a) = false then Classical.choose (hgood.2.1 _ h.1 h.2)
    else PClause.bot
  have hprem : ∀ a ∈ c.neg ∪ st.core v, prem a ∈ st.S u ∧ MaxIn (ord u) (prem a) (up i a) ∧
      (∀ b ∈ (prem a).neg, Jp b) ∧ ∀ b ∈ (prem a).pos, b ≠ up i a → ¬ Jp b := by
    intro a ha
    have h : Jp (up i a) ∧ isCnY (up i a) = false := ⟨htrue a ha, up_not_cnY i a (hVall a ha)⟩
    have := Classical.choose_spec (hgood.2.1 _ h.1 h.2)
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑(c.neg ∪ st.core v) := by
    intro a ha b hb hab
    exact up_injOn i (hVall a ha) (hVall b hb)
      (supp_inj (hprem a ha).2 (hprem b hb).2.1 (htrue b hb) hab)
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.pred u i v hs c hc
    (fun a ha => hall a (mem_lits.2 (Or.inl ha))) (fun a ha => hall a (mem_lits.2 (Or.inr ha)))
    prem (fun a ha => ⟨(hprem a ha).1, (hprem a ha).2.1⟩) hinj
  obtain ⟨x, hx, hJx⟩ := hgood.1 d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdn hb)
    exact (hprem a ha).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    exact absurd hJx ((hprem a ha).2.2.2 x hxa.2 hxa.1)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact ⟨b, hb, hJx⟩

theorem deliver0 (hcl : Closed0G O st ord) {u v : Ctx} {i : F} {Jp Jc : LA F Con Rol → Prop}
    (hirr : ∀ a, ¬ ord v a a) (hsatp : ∀ c ∈ st.S u, c.sat Jp)
    (hsatc : ∀ c ∈ st.S v, c.sat Jc) (hJc : ∀ b, b.isV = true → (Jc b ↔ Jp (up i b)))
    (hs : st.succ u i = some v) {a : LA F Con Rol} (ha : a.isV = true) (hcy : isCnY a = false)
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
    | y => simp [isCnY] at hcy
  | out R n =>
    cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [up, LA.isF]) rfl
  | inn R n =>
    cases n with
    | f _ => simp [LA.isV] at ha
    | y => exact viaSucc (by simp [up, LA.isF]) rfl

theorem node_good0 (hcl : Closed0G O st ord) (hsh : Shape st ord rk q) (hno : NoOfferShape st) :
    ∀ (w : List F) (v : Ctx) (J : LA F Con Rol → Prop), nodeOf st rk q w = some (v, J) →
      Good0 st ord v J := by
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
    refine ⟨hsat, fun a ha _ => produced_supp (rk q) (st.S q) _ _ (ord q) (hsh.irrefl q)
      (hsh.ordOK q) (fun h => h) ha, fun R => ?_, fun R i => ?_⟩
    · exact not_produced (fun h => h) (fun c hc hm => by
        have := hno.noOutY q c hc _ hm; simp [isOutY] at this)
    · exact not_produced (fun h => h) (fun c hc hm => by
        have := hno.noInnF q c hc _ hm; simp [isInnF] at this)
  | cons i w ih =>
    intro v Jc h
    obtain ⟨u, Jp, hw, hs, -, rfl⟩ := nodeOf_cons_eq st rk q h
    have hgood := ih u Jp hw
    have hvq : v ≠ q := fun h => hsh.notTarget u i (h ▸ hs)
    have hsat := local_sat (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a))
      (hsh.rkInj v) (hsh.lower v hvq) (hsh.bodyV v hvq)
      (child_interface0 hcl hsh hgood hs)
    refine ⟨hsat, fun a ha hcy => ?_, fun R hJ => ?_, fun R j => ?_⟩
    · by_cases hV : a.isV = true
      · have hJ : Jp (up i a) :=
          (ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a)) hV).1 ha
        exact deliver0 hcl (hsh.irrefl v) hgood.1 hsat
          (fun b hb => ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true)
            (fun a => Jp (up i a)) hb) hs hV hcy (hgood.2.1 _ hJ (up_not_cnY i a hV))
      · exact produced_supp (rk v) (st.S v) _ _ (ord v) (hsh.irrefl v) (hsh.ordOK v) hV ha
    · have hJ' := (ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a))
        (a := .out R .y) rfl).1 hJ
      exact hgood.2.2.2 R i hJ'
    · exact not_produced (by simp [LA.isV]) (fun c hc hm => by
        have := hno.noInnF v c hc _ hm; simp [isInnF] at this)

theorem alive_of_true0 (hcl : Closed0G O st ord) (hsh : Shape st ord rk q) (hno : NoOfferShape st)
    {w : List F} {v : Ctx} {J : LA F Con Rol → Prop} (h : nodeOf st rk q w = some (v, J))
    {i : F} {x : LA F Con Rol} (hx : x.isF i = true) (hJ : J x) : Alive st rk q (i :: w) := by
  classical
  by_contra hdead
  have hnone : nodeOf st rk q (i :: w) = none := by
    unfold Alive at hdead
    rcases hn : nodeOf st rk q (i :: w) with _ | p
    · rfl
    · rw [hn] at hdead; simp at hdead
  have hgood := node_good0 hcl hsh hno w v J h
  have hcy : isCnY x = false := by
    cases x with
    | cx _ => rfl
    | cn _ n => cases n <;> simp_all [LA.isF, isCnY]
    | out _ _ => rfl
    | inn _ _ => rfl
  rcases nodeOf_cons_none st rk q h hnone with hno' | hs
  · exact hno' ⟨x, hx, hJ⟩
  · obtain ⟨c, hc, hmax, -, -⟩ := hgood.2.1 x hJ hcy
    obtain ⟨v', hv', -⟩ := hcl.succ v c hc i x hx hmax
    rw [hs] at hv'; cases hv'

theorem model_sat0 (hcl : Closed0G O st ord) (hsh : Shape st ord rk q) (hno : NoOfferShape st)
    (hg : ∀ oc ∈ O, oc.Guarded) (hni : ∀ oc ∈ O, oc.NoInn) : Model (model st rk q) O := by
  classical
  intro oc hoc d e hbody
  obtain ⟨v, J, hnode⟩ := alive_iff.1 d.2
  have hgood := node_good0 hcl hsh hno d.1 v J hnode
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
  obtain ⟨x, hx, hJx⟩ := inst_sat0 (hcl.hyper v) hgood.1 hgood.2.1 hgood.2.2.1 hg hni oc hoc σ
    hbodyJ
  simp only [instHead, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have hab : a ∈ oc.body ++ oc.head := List.mem_append_right _ ha
  have hfa : ∀ i, a.term? = some (.f i) → Alive st rk q (i :: d.1) :=
    fun i hi => alive_of_true0 hcl hsh hno hnode (inst_isF σ a i hi) hJx
  refine ⟨a, ha, (holdsO_iff d e a (hbound a hab) hfa).2 ?_⟩
  exact (agree hnode _ (hnok a hab hfa)).1 hJx

/-- **Completeness without the label offer**, for ontologies without backward
role atoms and context structures meeting the no-offer shape invariants. -/
theorem completeness0 (hcl : Closed0G O st ord) (hsh : Shape st ord rk q) (hno : NoOfferShape st)
    (hg : ∀ oc ∈ O, oc.Guarded) (hni : ∀ oc ∈ O, oc.NoInn) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I O ∧
      (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) →
        unitC (.cx B) ∉ st.S q → ¬ I.conc B d := by
  refine ⟨Dom st rk q, model st rk q, root st rk q, model_sat0 hcl hsh hno hg hni,
    fun A hA => ?_, fun _ hmin hunit => model_readout hsh.rootBody hmin hunit⟩
  have hgood := node_good0 hcl hsh hno [] q _ (nodeOf_nil st rk q)
  obtain ⟨d, hd, hdn, hdp⟩ := hcl.core q _ hA
  obtain ⟨x, hx, hJx⟩ := hgood.1 d hd (fun b hb => by have := hdn hb; simp [unitC] at this)
  have : x = .cx A := by simpa [unitC] using hdp hx
  subst this
  exact (Jof_iff (nodeOf_nil st rk q) _).2 hJx

/-- Completeness without the offer for the model's own closure. -/
theorem completeness0_hyp (hcl : Closed0 O st ord) (hsh : Shape st ord rk q)
    (hno : NoOfferShape st) (hg : ∀ oc ∈ O, oc.Guarded) (hni : ∀ oc ∈ O, oc.NoInn) :
    ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I O ∧
      (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) →
        unitC (.cx B) ∉ st.S q → ¬ I.conc B d :=
  completeness0 hcl.toG hsh hno hg hni

end

end ContextCalculus.CBAlg
