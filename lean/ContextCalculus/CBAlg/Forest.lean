import ContextCalculus.CBAlg.Completeness

/-!
# A forest of unfoldings below the individuals

The nominal ground context of the engine (engine.rs, `KM_NOMINALS`) holds
clauses over individuals `o` and their Skolem successors `f_i(o)`.  The model
built from a closed state is a forest: one root per individual, whose atoms
are read off the ground context, and below each root the unfolding of
ordinary contexts of `Completeness.lean`, started from the successors the
ground context gives to `f_i(o)`.

This file is generic in the root data: for every individual `o`

* `J0 o` gives the values of the atoms `B(x)`, `B(f_i(x))`, `R(x, f_i(x))`,
  `R(f_i(x), x)` at `o` (read `x ↦ o`);
* `s0 o i` is the context of the successor `f_i(o)`;
* `RI R o o'` gives the role atoms between individuals.

Hypotheses (`ForestOK`): the ordinary contexts are closed (`ClosedG`), the
successors of a root satisfy the Pred and Succ conditions of a parent
(`iface0`, `deliv0`, `alive0`), and every local ontology instance at a root
holds (`rootInst`).  `CBAlg/Ground.lean` proves these from the closure of the
ground context.

Result: `forest_model` is a model of the ontology, and the roots carry the
values `J0` and `RI` (`forest_conc_root`, `forest_role_root`).
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section Forest

variable (st : CState F Con Rol Ctx) (rk : Ctx → LA F Con Rol → ℕ)
  (s0 : Ind → F → Option Ctx) (J0 : Ind → LA F Con Rol → Prop)

/-- The successor map of a node: the root's (`none`) or the context's. -/
def smap (o : Ind) : Option Ctx → F → Option Ctx
  | none => s0 o
  | some u => st.succ u

open Classical in
/-- The node at a path below individual `o` (head = last step): its context
(`none` at the root) and its local model. -/
noncomputable def nodeF (o : Ind) : List F → Option (Option Ctx × (LA F Con Rol → Prop))
  | [] => some (none, J0 o)
  | i :: w =>
    match nodeF o w with
    | none => none
    | some (u, J) =>
      if ∃ a : LA F Con Rol, a.isF i = true ∧ J a then
        match smap st s0 o u i with
        | some v => some (some v, ItrueOver (rk v) (st.S v) (fun a => a.isV = true)
            (fun a => J (up i a)))
        | none => none
      else none

variable {st rk s0 J0}

theorem nodeF_cons_eq {o : Ind} {i : F} {w : List F} {u' : Option Ctx}
    {Jc : LA F Con Rol → Prop} (h : nodeF st rk s0 J0 o (i :: w) = some (u', Jc)) :
    ∃ (u : Option Ctx) (Jp : LA F Con Rol → Prop) (v : Ctx),
      nodeF st rk s0 J0 o w = some (u, Jp) ∧ smap st s0 o u i = some v ∧ u' = some v ∧
      (∃ a : LA F Con Rol, a.isF i = true ∧ Jp a) ∧
      Jc = ItrueOver (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a)) := by
  classical
  simp only [nodeF] at h
  rcases hw : nodeF st rk s0 J0 o w with _ | ⟨u, Jp⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only at h
    by_cases hex : ∃ a : LA F Con Rol, a.isF i = true ∧ Jp a
    · rw [if_pos hex] at h
      rcases hs : smap st s0 o u i with _ | v
      · rw [hs] at h; simp at h
      · rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨u, Jp, v, rfl, hs, rfl, hex, rfl⟩
    · rw [if_neg hex] at h; simp at h

theorem nodeF_cons_none {o : Ind} {i : F} {w : List F} {u : Option Ctx}
    {Jp : LA F Con Rol → Prop}
    (hw : nodeF st rk s0 J0 o w = some (u, Jp)) (h : nodeF st rk s0 J0 o (i :: w) = none) :
    (¬ ∃ a : LA F Con Rol, a.isF i = true ∧ Jp a) ∨ smap st s0 o u i = none := by
  classical
  simp only [nodeF, hw] at h
  by_cases hex : ∃ a : LA F Con Rol, a.isF i = true ∧ Jp a
  · rw [if_pos hex] at h
    rcases hs : smap st s0 o u i with _ | v'
    · exact Or.inr rfl
    · rw [hs] at h; simp at h
  · exact Or.inl hex

theorem nodeF_none_iff {o : Ind} {w : List F} {J : LA F Con Rol → Prop}
    (h : nodeF st rk s0 J0 o w = some (none, J)) : w = [] ∧ J = J0 o := by
  cases w with
  | nil =>
    simp only [nodeF, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.2.symm⟩
  | cons i w =>
    obtain ⟨_, _, _, -, -, h1, -⟩ := nodeF_cons_eq h
    cases h1

theorem nodeF_nil (o : Ind) : nodeF st rk s0 J0 o [] = some (none, J0 o) := rfl

/-- What `Forest` needs. -/
structure ForestOK (O : List (OClause F Con Rol)) (st : CState F Con Rol Ctx)
    (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) (rk : Ctx → LA F Con Rol → ℕ)
    (s0 : Ind → F → Option Ctx) (J0 : Ind → LA F Con Rol → Prop)
    (RI : Rol → Ind → Ind → Prop) (T : Ctx → Prop) : Prop where
  closed : ClosedG O st ord
  tgt0 : ∀ o i v, s0 o i = some v → T v
  tgt : ∀ u i v, st.succ u i = some v → T v
  bodyV : ∀ v, T v → ∀ c ∈ st.S v, ∀ a ∈ c.neg, a.isV = true
  coreV : ∀ v, T v → ∀ a ∈ st.core v, a.isV = true
  irrefl : ∀ v a, ¬ ord v a a
  rkInj : ∀ v, T v → Function.Injective (rk v)
  ordOK : ∀ v, T v → ∀ c ∈ st.S v, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ord v a b → rk v a < rk v b
  lower : ∀ v, T v → LowerSet (rk v) (fun a => a.isV = true)
  iface0 : ∀ o i v, s0 o i = some v → ∀ c ∈ st.S v, (∀ a ∈ lits c, a.isV = true) →
    c.sat (fun a => J0 o (up i a))
  deliv0 : ∀ o i v, s0 o i = some v → ∀ Jc : LA F Con Rol → Prop, (∀ c ∈ st.S v, c.sat Jc) →
    (∀ b, b.isV = true → (Jc b ↔ J0 o (up i b))) →
    ∀ a, a.isV = true → Jc a → Supp (ord v) (st.S v) Jc a
  alive0 : ∀ o i (a : LA F Con Rol), a.isF i = true → J0 o a → (s0 o i).isSome = true

variable {O : List (OClause F Con Rol)} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
  {RI : Rol → Ind → Ind → Prop} {T : Ctx → Prop}

/-- Interface clauses of a child of an ordinary node hold under the parent's
values (Pred); `child_interface` with the target predicate `T`. -/
theorem child_ifaceT (hok : ForestOK O st ord rk s0 J0 RI T)
    {u v : Ctx} {i : F} {Jp : LA F Con Rol → Prop} (hgood : Good (st := st) (ord := ord) u Jp)
    (hs : st.succ u i = some v) :
    ∀ c ∈ st.S v, (∀ a ∈ lits c, a.isV = true) → c.sat (fun a => Jp (up i a)) := by
  classical
  have hcl := hok.closed
  intro c hc hall hbody
  have hTv : T v := hok.tgt u i v hs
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
    · exact hok.coreV v hTv a h
  let prem : LA F Con Rol → PClause (LA F Con Rol) := fun a =>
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

/-- Every node below a root satisfies its context's clauses and supports its
true atoms; the root carries `J0`. -/
theorem nodeF_good (hok : ForestOK O st ord rk s0 J0 RI T) (o : Ind) :
    ∀ (w : List F) (u : Option Ctx) (J : LA F Con Rol → Prop),
      nodeF st rk s0 J0 o w = some (u, J) →
      (u = none → w = [] ∧ J = J0 o) ∧
      ∀ v, u = some v → T v ∧ Good (st := st) (ord := ord) v J := by
  classical
  intro w
  induction w with
  | nil =>
    intro u J h
    rw [nodeF_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro v hv
    exact absurd hv (by simp)
  | cons i w ih =>
    intro u' Jc h
    obtain ⟨u, Jp, v, hw, hs, rfl, -, rfl⟩ := nodeF_cons_eq h
    obtain ⟨ihn, ihs⟩ := ih u Jp hw
    refine ⟨(fun h => nomatch h), fun v' hv' => ?_⟩
    cases hv'
    have hTv : T v := by
      cases u with
      | none => exact hok.tgt0 o i v hs
      | some u => exact hok.tgt u i v hs
    have hiface : ∀ c ∈ st.S v, (∀ a ∈ lits c, a.isV = true) →
        c.sat (fun a => Jp (up i a)) := by
      cases u with
      | none =>
        obtain ⟨-, rfl⟩ := ihn rfl
        exact hok.iface0 o i v hs
      | some u =>
        exact child_ifaceT hok (ihs u rfl).2 hs
    have hsat := local_sat (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a))
      (hok.rkInj v hTv) (hok.lower v hTv) (hok.bodyV v hTv) hiface
    have hJc : ∀ b, b.isV = true →
        (ItrueOver (rk v) (st.S v) (fun a => a.isV = true) (fun a => Jp (up i a)) b ↔
          Jp (up i b)) :=
      fun b hb => ItrueOver_of_V (rk v) (st.S v) (fun a => a.isV = true)
        (fun a => Jp (up i a)) hb
    refine ⟨hTv, hsat, fun a ha => ?_⟩
    by_cases hV : a.isV = true
    · cases u with
      | none =>
        obtain ⟨-, rfl⟩ := ihn rfl
        exact hok.deliv0 o i v hs _ hsat hJc a hV ha
      | some u =>
        have hgood := (ihs u rfl).2
        have hJ : Jp (up i a) := (hJc a hV).1 ha
        exact deliver hok.closed (hok.irrefl v) hgood.1 hsat hJc hs hV ha (hgood.2 _ hJ)
    · exact produced_supp (rk v) (st.S v) _ _ (ord v) (hok.irrefl v) (hok.ordOK v hTv) hV ha

/-! ## The global interpretation -/

variable (st rk s0 J0 RI)

/-- A pair (individual, path) is a node of the forest. -/
def AliveF (p : Ind × List F) : Prop := (nodeF st rk s0 J0 p.1 p.2).isSome = true

/-- Truth of a local atom at a node. -/
def JofF (p : Ind × List F) (a : LA F Con Rol) : Prop :=
  ∃ u J, nodeF st rk s0 J0 p.1 p.2 = some (u, J) ∧ J a

/-- The domain: the nodes of the forest. -/
def DomF := {p : Ind × List F // AliveF st rk s0 J0 p}

/-- Role edges inside the tree of `o`. -/
def roleT (R : Rol) (o : Ind) (d e : List F) : Prop :=
  (∃ i, d = i :: e ∧ JofF st rk s0 J0 (o, d) (.out R .y)) ∨
    (∃ i, e = i :: d ∧ JofF st rk s0 J0 (o, e) (.inn R .y))

/-- Role edges: inside a tree, or between two roots as `RI` says. -/
def roleF (R : Rol) (d e : Ind × List F) : Prop :=
  (d.1 = e.1 ∧ roleT st rk s0 J0 R d.1 d.2 e.2) ∨ (d.2 = [] ∧ e.2 = [] ∧ RI R d.1 e.1)

open Classical in
/-- The forest model. -/
noncomputable def forest : Interp F Con Rol (DomF st rk s0 J0) where
  conc B d := JofF st rk s0 J0 d.1 (.cx B)
  role R d e := roleF st rk s0 J0 RI R d.1 e.1
  fn i d := if h : AliveF st rk s0 J0 (d.1.1, i :: d.1.2) then ⟨(d.1.1, i :: d.1.2), h⟩ else d

/-- The root of individual `o`. -/
def rootF (o : Ind) : DomF st rk s0 J0 := ⟨(o, []), rfl⟩

/-- Global value of a local atom at node `w` of the tree of `o`. -/
def gvalF (o : Ind) (w : List F) : LA F Con Rol → Prop
  | .cx B => JofF st rk s0 J0 (o, w) (.cx B)
  | .cn B n => JofF st rk s0 J0 (o, tnode w n) (.cx B)
  | .out R n => roleT st rk s0 J0 R o w (tnode w n)
  | .inn R n => roleT st rk s0 J0 R o (tnode w n) w

/-- A neighbour term denotes a node. -/
def NOKF (o : Ind) (w : List F) : NT F → Prop
  | .y => w ≠ []
  | .f i => AliveF st rk s0 J0 (o, i :: w)

variable {st rk s0 J0 RI}

theorem JofF_iff {p : Ind × List F} {u : Option Ctx} {J : LA F Con Rol → Prop}
    (h : nodeF st rk s0 J0 p.1 p.2 = some (u, J)) (a : LA F Con Rol) :
    JofF st rk s0 J0 p a ↔ J a := by
  constructor
  · rintro ⟨u', J', h', hJ⟩
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact hJ
  · intro hJ; exact ⟨u, J, h, hJ⟩

theorem childF_iff {o : Ind} {i : F} {w : List F} {u u' : Option Ctx}
    {Jp Jc : LA F Con Rol → Prop}
    (hw : nodeF st rk s0 J0 o w = some (u, Jp)) (hc : nodeF st rk s0 J0 o (i :: w) = some (u', Jc))
    {a : LA F Con Rol} (ha : a.isV = true) : Jc a ↔ Jp (up i a) := by
  obtain ⟨u'', Jp', v, hw', -, -, -, rfl⟩ := nodeF_cons_eq hc
  rw [hw] at hw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact ItrueOver_of_V _ _ _ _ ha

theorem aliveF_iff {p : Ind × List F} :
    AliveF st rk s0 J0 p ↔ ∃ u J, nodeF st rk s0 J0 p.1 p.2 = some (u, J) := by
  unfold AliveF
  constructor
  · intro h
    rcases hn : nodeF st rk s0 J0 p.1 p.2 with _ | ⟨u, J⟩
    · rw [hn] at h; simp at h
    · exact ⟨u, J, rfl⟩
  · rintro ⟨u, J, h⟩; rw [h]; rfl

/-- Local and global values agree at every node, the roots included. -/
theorem agreeF {o : Ind} {w : List F} {u : Option Ctx} {J : LA F Con Rol → Prop}
    (h : nodeF st rk s0 J0 o w = some (u, J)) (a : LA F Con Rol)
    (hn : ∀ n, nbrOf a = some n → NOKF st rk s0 J0 o w n) : J a ↔ gvalF st rk s0 J0 o w a := by
  cases a with
  | cx B => exact (JofF_iff (p := (o, w)) h _).symm
  | cn B n =>
    cases n with
    | f i =>
      obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 (hn _ rfl)
      show J _ ↔ JofF st rk s0 J0 (o, i :: w) _
      rw [JofF_iff (p := (o, i :: w)) hc, childF_iff h hc (a := .cx B) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨u', Jp, -, hp, -, -, -, -⟩ := nodeF_cons_eq h
      show J _ ↔ JofF st rk s0 J0 (o, p) _
      rw [JofF_iff (p := (o, p)) hp, childF_iff hp h (a := .cn B .y) rfl]; rfl
  | out R n =>
    cases n with
    | f i =>
      obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 (hn _ rfl)
      show J _ ↔ roleT st rk s0 J0 R o w (i :: w)
      have : roleT st rk s0 J0 R o w (i :: w) ↔ JofF st rk s0 J0 (o, i :: w) (.inn R .y) := by
        constructor
        · rintro (⟨k, hk, -⟩ | ⟨k, hk, hJ⟩)
          · exact absurd hk (list_ne_cons_cons w k i)
          · exact hJ
        · intro hJ; exact Or.inr ⟨i, rfl, hJ⟩
      rw [this, JofF_iff (p := (o, i :: w)) hc, childF_iff h hc (a := .inn R .y) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      show J _ ↔ roleT st rk s0 J0 R o (i :: p) p
      have : roleT st rk s0 J0 R o (i :: p) p ↔ JofF st rk s0 J0 (o, i :: p) (.out R .y) := by
        constructor
        · rintro (⟨k, hk, hJ⟩ | ⟨k, hk, -⟩)
          · exact hJ
          · exact absurd hk (list_ne_cons_cons p k i)
        · intro hJ; exact Or.inl ⟨i, rfl, hJ⟩
      rw [this, JofF_iff (p := (o, i :: p)) h]
  | inn R n =>
    cases n with
    | f i =>
      obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 (hn _ rfl)
      show J _ ↔ roleT st rk s0 J0 R o (i :: w) w
      have : roleT st rk s0 J0 R o (i :: w) w ↔ JofF st rk s0 J0 (o, i :: w) (.out R .y) := by
        constructor
        · rintro (⟨k, hk, hJ⟩ | ⟨k, hk, -⟩)
          · exact hJ
          · exact absurd hk (list_ne_cons_cons w k i)
        · intro hJ; exact Or.inl ⟨i, rfl, hJ⟩
      rw [this, JofF_iff (p := (o, i :: w)) hc, childF_iff h hc (a := .out R .y) rfl]; rfl
    | y =>
      have hne : w ≠ [] := hn _ rfl
      obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil hne
      show J _ ↔ roleT st rk s0 J0 R o p (i :: p)
      have : roleT st rk s0 J0 R o p (i :: p) ↔ JofF st rk s0 J0 (o, i :: p) (.inn R .y) := by
        constructor
        · rintro (⟨k, hk, -⟩ | ⟨k, hk, hJ⟩)
          · exact absurd hk (list_ne_cons_cons p k i)
          · exact hJ
        · intro hJ; exact Or.inr ⟨i, rfl, hJ⟩
      rw [this, JofF_iff (p := (o, i :: p)) h]

/-- A true local atom over `f_i(x)` makes the child a node. -/
theorem aliveF_of_true (hok : ForestOK O st ord rk s0 J0 RI T)
    {o : Ind} {w : List F} {u : Option Ctx} {J : LA F Con Rol → Prop}
    (h : nodeF st rk s0 J0 o w = some (u, J))
    {i : F} {x : LA F Con Rol} (hx : x.isF i = true) (hJ : J x) :
    AliveF st rk s0 J0 (o, i :: w) := by
  classical
  by_contra hdead
  have hnone : nodeF st rk s0 J0 o (i :: w) = none := by
    unfold AliveF at hdead
    rcases hn : nodeF st rk s0 J0 o (i :: w) with _ | p
    · rfl
    · simp only at hdead; rw [hn] at hdead; simp at hdead
  obtain ⟨hn0, hns⟩ := nodeF_good hok o w u J h
  rcases nodeF_cons_none h hnone with hno | hs
  · exact hno ⟨x, hx, hJ⟩
  · cases u with
    | none =>
      obtain ⟨-, rfl⟩ := hn0 rfl
      have := hok.alive0 o i x hx hJ
      simp only [smap] at hs
      rw [hs] at this; simp at this
    | some u =>
      obtain ⟨-, hgood⟩ := hns u rfl
      obtain ⟨c, hc, hmax, -, -⟩ := hgood.2 x hJ
      obtain ⟨v', hv', -⟩ := hok.closed.succ u c hc i x hx hmax
      simp only [smap] at hs
      rw [hs] at hv'; cases hv'

/-! ## Satisfaction below the roots -/

theorem evalOF_val (d : DomF st rk s0 J0) (e : ℕ → DomF st rk s0 J0) (t : OT F)
    (hz : ∀ j, t = .z j → (e j).1.1 = d.1.1 ∧ Bound d.1.2 (e j).1.2)
    (hf : ∀ i, t = .f i → AliveF st rk s0 J0 (d.1.1, i :: d.1.2)) :
    (evalO (forest st rk s0 J0 RI) d e t).1 =
      (d.1.1, tnode d.1.2 (instT (fun j => nbrT d.1.2 (e j).1.2) t)) := by
  classical
  cases t with
  | z j =>
    obtain ⟨h1, h2⟩ := hz j rfl
    show (e j).1 = _
    rw [show instT (fun j => nbrT d.1.2 (e j).1.2) (.z j) = nbrT d.1.2 (e j).1.2 from rfl,
      tnode_nbrT h2, ← h1]
  | f i =>
    show (if h : AliveF st rk s0 J0 (d.1.1, i :: d.1.2) then
      (⟨(d.1.1, i :: d.1.2), h⟩ : DomF st rk s0 J0) else d).1 = (d.1.1, i :: d.1.2)
    rw [dif_pos (hf i rfl)]

/-- Below a root, the ontology atoms evaluate as the local atoms of the node. -/
theorem holdsOF_iff (d : DomF st rk s0 J0) (hd : d.1.2 ≠ []) (e : ℕ → DomF st rk s0 J0)
    (a : OA F Con Rol)
    (hz : ∀ j, a.term? = some (.z j) → (e j).1.1 = d.1.1 ∧ Bound d.1.2 (e j).1.2)
    (hf : ∀ i, a.term? = some (.f i) → AliveF st rk s0 J0 (d.1.1, i :: d.1.2)) :
    holdsO (forest st rk s0 J0 RI) d e a ↔
      gvalF st rk s0 J0 d.1.1 d.1.2 (inst (fun j => nbrT d.1.2 (e j).1.2) a) := by
  have hrole : ∀ (R : Rol) (p q : Ind × List F), p.1 = q.1 → p.2 ≠ [] ∨ q.2 ≠ [] →
      (roleF st rk s0 J0 RI R p q ↔ roleT st rk s0 J0 R p.1 p.2 q.2) := by
    intro R p q h1 h2
    constructor
    · rintro (⟨-, h⟩ | ⟨hp, hq, -⟩)
      · exact h
      · rcases h2 with h2 | h2 <;> contradiction
    · intro h; exact Or.inl ⟨h1, h⟩
  cases a with
  | cx B => exact Iff.rfl
  | cn B t =>
    have hv := evalOF_val (RI := RI) d e t (fun j h => hz j (by rw [h]; rfl))
      (fun i h => hf i (by rw [h]; rfl))
    show JofF st rk s0 J0 (evalO (forest st rk s0 J0 RI) d e t).1 _ ↔ _
    rw [hv]; rfl
  | out R t =>
    have hv := evalOF_val (RI := RI) d e t (fun j h => hz j (by rw [h]; rfl))
      (fun i h => hf i (by rw [h]; rfl))
    show roleF st rk s0 J0 RI R d.1 (evalO (forest st rk s0 J0 RI) d e t).1 ↔ _
    rw [hv]; exact hrole R d.1 (d.1.1, _) rfl (Or.inl hd)
  | inn R t =>
    have hv := evalOF_val (RI := RI) d e t (fun j h => hz j (by rw [h]; rfl))
      (fun i h => hf i (by rw [h]; rfl))
    show roleF st rk s0 J0 RI R (evalO (forest st rk s0 J0 RI) d e t).1 d.1 ↔ _
    rw [hv]; exact hrole R (d.1.1, _) d.1 rfl (Or.inr hd)

theorem guardF_bound (d : DomF st rk s0 J0) (hd : d.1.2 ≠ []) (e : ℕ → DomF st rk s0 J0)
    {g : OA F Con Rol} {j : ℕ}
    (hg : g.guards j) (hh : holdsO (forest st rk s0 J0 RI) d e g) :
    (e j).1.1 = d.1.1 ∧ Bound d.1.2 (e j).1.2 := by
  cases g with
  | cx _ => exact hg.elim
  | cn _ _ => exact hg.elim
  | out R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨h1, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨h, -, -⟩
      · exact ⟨h1.symm, Or.inl ⟨i, hi⟩⟩
      · exact ⟨h1.symm, Or.inr ⟨i, hi⟩⟩
      · exact absurd h hd
  | inn R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨h1, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨-, h, -⟩
      · exact ⟨h1, Or.inr ⟨i, hi⟩⟩
      · exact ⟨h1, Or.inl ⟨i, hi⟩⟩
      · exact absurd h hd

theorem NOKF_nbrT {o : Ind} {w u : List F} (hb : Bound w u)
    (hu : AliveF st rk s0 J0 (o, u)) : NOKF st rk s0 J0 o w (nbrT w u) := by
  classical
  unfold nbrT
  by_cases hp : ∃ k, w = k :: u
  · rw [if_pos hp]; obtain ⟨k, rfl⟩ := hp; exact List.cons_ne_nil _ _
  · rw [if_neg hp]
    rcases hb with h | ⟨k, rfl⟩
    · exact absurd h hp
    · exact hu

/-- Every ontology instance holds at every node below a root. -/
theorem forest_sat_below (hok : ForestOK O st ord rk s0 J0 RI T)
    (hg : ∀ oc ∈ O, oc.Guarded) (oc : OClause F Con Rol) (hoc : oc ∈ O)
    (d : DomF st rk s0 J0) (hd : d.1.2 ≠ []) (e : ℕ → DomF st rk s0 J0)
    (hbody : ∀ a ∈ oc.body, holdsO (forest st rk s0 J0 RI) d e a) :
    ∃ a ∈ oc.head, holdsO (forest st rk s0 J0 RI) d e a := by
  classical
  obtain ⟨u, J, hnode⟩ := aliveF_iff.1 d.2
  obtain ⟨hn0, hns⟩ := nodeF_good hok d.1.1 d.1.2 u J hnode
  cases u with
  | none => exact absurd (hn0 rfl).1 hd
  | some v =>
  obtain ⟨-, hgood⟩ := hns v rfl
  obtain ⟨hnoF, hguard⟩ := hg oc hoc
  let σ : ℕ → NT F := fun j => nbrT d.1.2 (e j).1.2
  have hbound : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) →
      (e j).1.1 = d.1.1 ∧ Bound d.1.2 (e j).1.2 := by
    intro a ha j hj
    obtain ⟨g, hgb, hgj⟩ := hguard a ha j hj
    exact guardF_bound d hd e hgj (hbody g hgb)
  have hnok : ∀ a ∈ oc.body ++ oc.head,
      (∀ i, a.term? = some (.f i) → AliveF st rk s0 J0 (d.1.1, i :: d.1.2)) →
      ∀ n, nbrOf (inst σ a) = some n → NOKF st rk s0 J0 d.1.1 d.1.2 n := by
    intro a ha hfa n hn
    rcases nbrOf_inst σ a n hn with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨h1, h2⟩ := hbound a ha j hj
      have := (e j).2
      rw [show (e j).1 = (d.1.1, (e j).1.2) from Prod.ext h1 rfl] at this
      exact NOKF_nbrT h2 this
    · exact hfa i hi
  have hbodyJ : ∀ x ∈ instBody σ oc, J x := by
    intro x hx
    simp only [instBody, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_left _ ha
    have hfa : ∀ i, a.term? = some (.f i) → AliveF st rk s0 J0 (d.1.1, i :: d.1.2) := by
      intro i hi
      have := hnoF a ha
      simp [OA.hasF, hi] at this
    rw [agreeF hnode _ (hnok a hab hfa)]
    exact (holdsOF_iff d hd e a (hbound a hab) hfa).1 (hbody a ha)
  obtain ⟨x, hx, hJx⟩ := inst_sat (hok.closed.hyper v) hgood.1 hgood.2 oc hoc σ hbodyJ
  simp only [instHead, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have hab : a ∈ oc.body ++ oc.head := List.mem_append_right _ ha
  have hfa : ∀ i, a.term? = some (.f i) → AliveF st rk s0 J0 (d.1.1, i :: d.1.2) :=
    fun i hi => aliveF_of_true hok hnode (inst_isF σ a i hi) hJx
  refine ⟨a, ha, (holdsOF_iff d hd e a (hbound a hab) hfa).2 ?_⟩
  exact (agreeF hnode _ (hnok a hab hfa)).1 hJx

/-! ## Satisfaction at the roots -/

/-- Neighbours of a root as seen from it: a child `f_k(o)` (`inl k`) or an
individual (`inr o'`). -/
def rval (J0 : Ind → LA F Con Rol → Prop) (RI : Rol → Ind → Ind → Prop) (o : Ind)
    (σ : ℕ → F ⊕ Ind) : OA F Con Rol → Prop
  | .cx B => J0 o (.cx B)
  | .cn B (.f k) => J0 o (.cn B (.f k))
  | .cn B (.z j) => match σ j with
    | .inl k => J0 o (.cn B (.f k))
    | .inr o' => J0 o' (.cx B)
  | .out R (.f k) => J0 o (.out R (.f k))
  | .out R (.z j) => match σ j with
    | .inl k => J0 o (.out R (.f k))
    | .inr o' => RI R o o'
  | .inn R (.f k) => J0 o (.inn R (.f k))
  | .inn R (.z j) => match σ j with
    | .inl k => J0 o (.inn R (.f k))
    | .inr o' => RI R o' o

/-- The neighbour of a root that a node denotes. -/
def rnb (p : Ind × List F) : F ⊕ Ind :=
  match p.2 with
  | [] => .inr p.1
  | k :: _ => .inl k

/-- A neighbour of the root of `o`: one of its children or a root. -/
def RootNb (o : Ind) (p : Ind × List F) : Prop :=
  (∃ k, p = (o, [k])) ∨ p.2 = []

theorem rootF_guard (o : Ind) (e : ℕ → DomF st rk s0 J0) {g : OA F Con Rol} {j : ℕ}
    (hg : g.guards j) (hh : holdsO (forest st rk s0 J0 RI) (rootF st rk s0 J0 o) e g) :
    RootNb o (e j).1 := by
  cases g with
  | cx _ => exact hg.elim
  | cn _ _ => exact hg.elim
  | out R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨h1, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨-, h, -⟩
      · exact absurd hi (List.cons_ne_nil _ _).symm
      · exact Or.inl ⟨i, Prod.ext h1.symm hi⟩
      · exact Or.inr h
  | inn R t =>
    cases t with
    | f _ => exact hg.elim
    | z k =>
      have hk : k = j := hg
      subst hk
      rcases hh with ⟨h1, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨h, -, -⟩
      · exact Or.inl ⟨i, Prod.ext h1 hi⟩
      · exact absurd hi (List.cons_ne_nil _ _).symm
      · exact Or.inr h

/-- At a root, the ontology atoms evaluate as `rval`. -/
theorem holdsO_root_iff (hok : ForestOK O st ord rk s0 J0 RI T) (o : Ind)
    (e : ℕ → DomF st rk s0 J0) (a : OA F Con Rol)
    (hz : ∀ j, a.term? = some (.z j) → RootNb o (e j).1)
    (hf : ∀ i, a.term? = some (.f i) → AliveF st rk s0 J0 (o, [i])) :
    holdsO (forest st rk s0 J0 RI) (rootF st rk s0 J0 o) e a ↔
      rval J0 RI o (fun j => rnb (e j).1) a := by
  classical
  have hr := nodeF_nil (st := st) (rk := rk) (s0 := s0) (J0 := J0) o
  -- values at a living child of the root
  have hcx : ∀ (k : F) (B : Con), AliveF st rk s0 J0 (o, [k]) →
      (JofF st rk s0 J0 (o, [k]) (.cx B) ↔ J0 o (.cn B (.f k))) := by
    intro k B hk
    obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 hk
    rw [JofF_iff (p := (o, [k])) hc, childF_iff hr hc (a := .cx B) rfl]; rfl
  have hout : ∀ (k : F) (R : Rol), AliveF st rk s0 J0 (o, [k]) →
      (roleF st rk s0 J0 RI R (o, []) (o, [k]) ↔ J0 o (.out R (.f k))) := by
    intro k R hk
    obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 hk
    show _ ↔ J0 o (up k (.inn R .y))
    rw [← childF_iff hr hc (a := .inn R .y) rfl, ← JofF_iff (p := (o, [k])) hc]
    constructor
    · rintro (⟨-, ⟨i, hi, -⟩ | ⟨i, hi, hJ⟩⟩ | ⟨-, h, -⟩)
      · cases hi
      · cases hi; exact hJ
      · cases h
    · intro hJ; exact Or.inl ⟨rfl, Or.inr ⟨k, rfl, hJ⟩⟩
  have hinn : ∀ (k : F) (R : Rol), AliveF st rk s0 J0 (o, [k]) →
      (roleF st rk s0 J0 RI R (o, [k]) (o, []) ↔ J0 o (.inn R (.f k))) := by
    intro k R hk
    obtain ⟨u', Jc, hc⟩ := aliveF_iff.1 hk
    show _ ↔ J0 o (up k (.out R .y))
    rw [← childF_iff hr hc (a := .out R .y) rfl, ← JofF_iff (p := (o, [k])) hc]
    constructor
    · rintro (⟨-, ⟨i, hi, hJ⟩ | ⟨i, hi, -⟩⟩ | ⟨h, -, -⟩)
      · cases hi; exact hJ
      · cases hi
      · cases h
    · intro hJ; exact Or.inl ⟨rfl, Or.inl ⟨k, rfl, hJ⟩⟩
  have hroot : ∀ (R : Rol) (o' : Ind),
      (roleF st rk s0 J0 RI R (o, []) (o', []) ↔ RI R o o') := by
    intro R o'
    constructor
    · rintro (⟨-, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨-, -, h⟩)
      · cases hi
      · cases hi
      · exact h
    · intro h; exact Or.inr ⟨rfl, rfl, h⟩
  have hroot' : ∀ (R : Rol) (o' : Ind),
      (roleF st rk s0 J0 RI R (o', []) (o, []) ↔ RI R o' o) := by
    intro R o'
    constructor
    · rintro (⟨-, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨-, -, h⟩)
      · cases hi
      · cases hi
      · exact h
    · intro h; exact Or.inr ⟨rfl, rfl, h⟩
  have hJ0 : ∀ (o' : Ind) (B : Con), JofF st rk s0 J0 (o', []) (.cx B) ↔ J0 o' (.cx B) :=
    fun o' B => JofF_iff (p := (o', [])) (nodeF_nil o') _
  have hfn : ∀ k (hk : AliveF st rk s0 J0 (o, [k])),
      (forest st rk s0 J0 RI).fn k (rootF st rk s0 J0 o) = ⟨(o, [k]), hk⟩ := by
    intro k hk
    show (if h : AliveF st rk s0 J0 (o, [k]) then _ else _) = _
    rw [dif_pos hk]; rfl
  -- a neighbour variable
  have hnb : ∀ j, RootNb o (e j).1 →
      ((∃ k, (e j).1 = (o, [k]) ∧ rnb (e j).1 = .inl k ∧ AliveF st rk s0 J0 (o, [k])) ∨
        (∃ o', (e j).1 = (o', []) ∧ rnb (e j).1 = .inr o')) := by
    intro j hj
    rcases hj with ⟨k, hk⟩ | h
    · have := (e j).2
      rw [hk] at this
      exact Or.inl ⟨k, hk, by rw [hk]; rfl, this⟩
    · refine Or.inr ⟨(e j).1.1, Prod.ext rfl h, ?_⟩
      unfold rnb; rw [h]
  cases a with
  | cx B => exact hJ0 o B
  | cn B t =>
    cases t with
    | f k =>
      have hk := hf k rfl
      show JofF st rk s0 J0 ((forest st rk s0 J0 RI).fn k (rootF st rk s0 J0 o)).1 _ ↔ _
      rw [hfn k hk]; exact hcx k B hk
    | z j =>
      rcases hnb j (hz j rfl) with ⟨k, hk, hr', ha⟩ | ⟨o', ho, hr'⟩
      · show JofF st rk s0 J0 (e j).1 _ ↔ rval J0 RI o _ (.cn B (.z j))
        simp only [rval, hr']; rw [hk]; exact hcx k B ha
      · show JofF st rk s0 J0 (e j).1 _ ↔ rval J0 RI o _ (.cn B (.z j))
        simp only [rval, hr']; rw [ho]; exact hJ0 o' B
  | out R t =>
    cases t with
    | f k =>
      have hk := hf k rfl
      show roleF st rk s0 J0 RI R (o, [])
        ((forest st rk s0 J0 RI).fn k (rootF st rk s0 J0 o)).1 ↔ _
      rw [hfn k hk]; exact hout k R hk
    | z j =>
      rcases hnb j (hz j rfl) with ⟨k, hk, hr', ha⟩ | ⟨o', ho, hr'⟩
      · show roleF st rk s0 J0 RI R (o, []) (e j).1 ↔ rval J0 RI o _ (.out R (.z j))
        simp only [rval, hr']; rw [hk]; exact hout k R ha
      · show roleF st rk s0 J0 RI R (o, []) (e j).1 ↔ rval J0 RI o _ (.out R (.z j))
        simp only [rval, hr']; rw [ho]; exact hroot R o'
  | inn R t =>
    cases t with
    | f k =>
      have hk := hf k rfl
      show roleF st rk s0 J0 RI R
        ((forest st rk s0 J0 RI).fn k (rootF st rk s0 J0 o)).1 (o, []) ↔ _
      rw [hfn k hk]; exact hinn k R hk
    | z j =>
      rcases hnb j (hz j rfl) with ⟨k, hk, hr', ha⟩ | ⟨o', ho, hr'⟩
      · show roleF st rk s0 J0 RI R (e j).1 (o, []) ↔ rval J0 RI o _ (.inn R (.z j))
        simp only [rval, hr']; rw [hk]; exact hinn k R ha
      · show roleF st rk s0 J0 RI R (e j).1 (o, []) ↔ rval J0 RI o _ (.inn R (.z j))
        simp only [rval, hr']; rw [ho]; exact hroot' R o'

/-- **The forest is a model of the ontology**, given that every local
instance at a root holds (`rootInst`, proved from the ground context in
`Ground.lean`). -/
theorem forest_model (hok : ForestOK O st ord rk s0 J0 RI T)
    (hg : ∀ oc ∈ O, oc.Guarded)
    (rootInst : ∀ o, ∀ oc ∈ O, ∀ σ : ℕ → F ⊕ Ind,
      (∀ a ∈ oc.body, rval J0 RI o σ a) → ∃ a ∈ oc.head, rval J0 RI o σ a) :
    Model (forest st rk s0 J0 RI) O := by
  classical
  intro oc hoc d e hbody
  by_cases hd : d.1.2 = []
  · have hdr : d = rootF st rk s0 J0 d.1.1 := Subtype.ext (Prod.ext rfl hd)
    rw [hdr] at hbody ⊢
    obtain ⟨hnoF, hguard⟩ := hg oc hoc
    have hz : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → RootNb d.1.1 (e j).1 := by
      intro a ha j hj
      obtain ⟨g, hgb, hgj⟩ := hguard a ha j hj
      exact rootF_guard d.1.1 e hgj (hbody g hgb)
    have hbody' : ∀ a ∈ oc.body, rval J0 RI d.1.1 (fun j => rnb (e j).1) a := by
      intro a ha
      refine (holdsO_root_iff hok d.1.1 e a (hz a (List.mem_append_left _ ha))
        (fun i hi => ?_)).1 (hbody a ha)
      have := hnoF a ha
      simp [OA.hasF, hi] at this
    obtain ⟨a, ha, hra⟩ := rootInst d.1.1 oc hoc _ hbody'
    refine ⟨a, ha, (holdsO_root_iff hok d.1.1 e a (hz a (List.mem_append_right _ ha))
      (fun i hi => ?_)).2 hra⟩
    -- a head atom over `f_i(x)` that holds at the root makes the child alive
    have hx : ∀ x : LA F Con Rol, x.isF i = true → J0 d.1.1 x →
        AliveF st rk s0 J0 (d.1.1, [i]) :=
      fun x hx hJ => aliveF_of_true hok (nodeF_nil d.1.1) hx hJ
    cases a with
    | cx _ => simp [OA.term?] at hi
    | cn B t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      exact hx (.cn B (.f i)) (by simp [LA.isF]) hra
    | out R t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      exact hx (.out R (.f i)) (by simp [LA.isF]) hra
    | inn R t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      exact hx (.inn R (.f i)) (by simp [LA.isF]) hra
  · exact forest_sat_below hok hg oc hoc d hd e hbody

theorem forest_conc_root (o : Ind) (B : Con) :
    (forest st rk s0 J0 RI).conc B (rootF st rk s0 J0 o) ↔ J0 o (.cx B) :=
  JofF_iff (p := (o, [])) (nodeF_nil o) _

theorem forest_role_root (R : Rol) (o o' : Ind) :
    (forest st rk s0 J0 RI).role R (rootF st rk s0 J0 o) (rootF st rk s0 J0 o') ↔ RI R o o' := by
  show roleF st rk s0 J0 RI R (o, []) (o', []) ↔ _
  constructor
  · rintro (⟨-, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨-, -, h⟩)
    · cases hi
    · cases hi
    · exact h
  · intro h; exact Or.inr ⟨rfl, rfl, h⟩

end Forest

end ContextCalculus.CBAlg
