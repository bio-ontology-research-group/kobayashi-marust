import ContextCalculus.CBAlg.NoOffer

/-!
# The CB saturation procedure: rounds, termination, invariants, soundness

The procedure state assigns a clause set to each context.  The successor
edges are a function of the state, as in the engine: the triggers over
`f_i(x)` of context `u` (maximal head atoms over `f_i(x)`, engine.rs
`propagate_inner`) and the unconditional ones among them (unit clauses, the
`fact_trigger_sets`) are handed to an expansion strategy `strat`, which
returns the successor context.  The engine's central strategy keys the
successor by the fact triggers (its core) and the conditional triggers;
the pay-as-you-go strategy uses one empty-core context per function symbol.
Both satisfy the two strategy conditions used below: the core of the chosen
context is contained in the fact triggers, and the chosen context is not a
query (root) context.

One round adds every clause derivable in one step by Core, Hyper, Succ,
the predecessor-label offer, or Pred.  The round function is inflationary on
a finite lattice, so iterating it a bounded number of times reaches a fixed
point (`saturate_fixed`).  The fixed point is closed under the rules
(`closed_saturate`), every clause in it is valid for the core of its context
(`saturate_valid`), and bodies have the shapes the completeness proof needs.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

instance PClause.instFintype {A : Type} [Fintype A] [DecidableEq A] : Fintype (PClause A) :=
  Fintype.ofEquiv (Finset A × Finset A)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.neg, c.pos)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Parameters of a run: the ontology, the per-context order, the cores, the
query (root) contexts and the expansion strategy. -/
structure Setup (F Con Rol Ctx : Type) where
  O : List (OClause F Con Rol)
  ord : Ctx → LA F Con Rol → LA F Con Rol → Prop
  core : Ctx → Finset (LA F Con Rol)
  isRoot : Ctx → Prop
  /-- `strat u i facts triggers`, both sets in successor coordinates. -/
  strat : Ctx → F → Finset (LA F Con Rol) → Finset (LA F Con Rol) → Ctx
  /-- Whether the predecessor-label offer runs (engine.rs `sig.rsucc`). -/
  offer : Bool

/-- Conditions on the setup. -/
structure Setup.WF (P : Setup F Con Rol Ctx) : Prop where
  guarded : ∀ oc ∈ P.O, oc.Guarded
  coreV : ∀ v, ∀ a ∈ P.core v, a.isV = true
  rootCoreNoY : ∀ v, P.isRoot v → ∀ a ∈ P.core v, a.isY = false
  stratCore : ∀ u i K T, P.core (P.strat u i K T) ⊆ K
  stratNotRoot : ∀ u i K T, ¬ P.isRoot (P.strat u i K T)

variable [Fintype F] [Fintype Con] [Fintype Rol]

section Defs

variable (P : Setup F Con Rol Ctx)

local notation "St" => Ctx → Finset (PClause (LA F Con Rol))

open Classical in
/-- Fact triggers over `f_i(x)` in successor coordinates. -/
noncomputable def facts (S : St) (u : Ctx) (i : F) : Finset (LA F Con Rol) :=
  Finset.univ.filter fun a => ∃ b : LA F Con Rol, b.isF i = true ∧ down b = a ∧ unitC b ∈ S u

open Classical in
/-- All triggers over `f_i(x)` in successor coordinates. -/
noncomputable def trig (S : St) (u : Ctx) (i : F) : Finset (LA F Con Rol) :=
  Finset.univ.filter fun a => ∃ b : LA F Con Rol, b.isF i = true ∧ down b = a ∧
    ∃ c ∈ S u, MaxIn (P.ord u) c b

open Classical in
/-- The successor of `u` along `f_i` in state `S`. -/
noncomputable def succS (S : St) (u : Ctx) (i : F) : Option Ctx :=
  if (trig P S u i).Nonempty then some (P.strat u i (facts S u i) (trig P S u i)) else none

/-- The context structure of a state. -/
noncomputable def stateOf (S : St) : CState F Con Rol Ctx := ⟨S, succS P S, P.core⟩

/-- One-step derivability of `c` in context `v` from state `S`. -/
def Step (S : St) (v : Ctx) (c : PClause (LA F Con Rol)) : Prop :=
  (∃ a ∈ P.core v, c = unitC a) ∨
  (∃ oc ∈ P.O, ∃ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
    (∀ a ∈ instBody σ oc, prem a ∈ S v ∧ MaxIn (P.ord v) (prem a) a) ∧ c = hyperRes σ oc prem) ∨
  (∃ u, ∃ c' ∈ S u, ∃ (i : F) (b : LA F Con Rol), b.isF i = true ∧ MaxIn (P.ord u) c' b ∧
    succS P S u i = some v ∧ c = hyp (down b)) ∨
  (P.offer = true ∧ ∃ u, ∃ c' ∈ S u, ∃ B, MaxIn (P.ord u) c' (.cx B) ∧
    ∃ i, succS P S u i = some v ∧ c = hyp (.cn B .y)) ∨
  (∃ (i : F) (w : Ctx), succS P S v i = some w ∧ ∃ c' ∈ S w, (∀ a ∈ c'.neg, a.isV = true) ∧
    (∀ a ∈ c'.pos, a.isV = true) ∧ ∃ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c'.neg ∪ P.core w, prem a ∈ S v ∧ MaxIn (P.ord v) (prem a) (up i a)) ∧
    c = predRes i c' (P.core w) prem)

open Classical in
/-- One round: add every one-step consequence. -/
noncomputable def round (S : St) : St := fun v => S v ∪ Finset.univ.filter (Step P S v)

/-- The state after `n` rounds from the empty state. -/
noncomputable def run (n : ℕ) : St := (round P)^[n] (fun _ => ∅)

variable [Fintype Ctx]

/-- Number of clauses in a state. -/
def total (S : St) : ℕ := ∑ v, (S v).card

/-- The round bound: the number of contexts times the number of clauses. -/
def bound : ℕ := Fintype.card Ctx * Fintype.card (PClause (LA F Con Rol))

/-- The saturated state. -/
noncomputable def saturate : St := run P (bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx))

end Defs

/-! ## Termination -/

section Termination

variable (P : Setup F Con Rol Ctx)

theorem round_sub (S : Ctx → Finset (PClause (LA F Con Rol))) (v : Ctx) :
    S v ⊆ round P S v := Finset.subset_union_left

theorem run_succ (n : ℕ) : run P (n + 1) = round P (run P n) :=
  Function.iterate_succ_apply' _ _ _

variable [Fintype Ctx]

theorem total_le (S : Ctx → Finset (PClause (LA F Con Rol))) :
    total S ≤ bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx) := by
  unfold total bound
  calc ∑ v, (S v).card ≤ ∑ _v : Ctx, Fintype.card (PClause (LA F Con Rol)) :=
        Finset.sum_le_sum fun v _ => Finset.card_le_univ _
    _ = _ := by simp

/-- A round that changes the state adds a clause. -/
theorem total_lt_of_ne (S : Ctx → Finset (PClause (LA F Con Rol))) (h : round P S ≠ S) :
    total S < total (round P S) := by
  unfold total
  obtain ⟨v, hv⟩ : ∃ v, round P S v ≠ S v := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  apply Finset.sum_lt_sum
  · intro w _; exact Finset.card_le_card (round_sub P S w)
  · exact ⟨v, Finset.mem_univ _, Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨round_sub P S v, fun h => hv h.symm⟩)⟩

/-- **Termination**: within `bound` rounds the procedure reaches a fixed
point. -/
theorem saturate_fixed : round P (saturate P) = saturate P := by
  classical
  have key : ∀ n, (∀ k < n, round P (run P k) ≠ run P k) → n ≤ total (run P n) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 := total_lt_of_ne P (run P n) (h n (Nat.lt_succ_self n))
      rw [run_succ]
      omega
  have hex : ∃ k ≤ bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx),
      round P (run P k) = run P k := by
    by_contra hno
    push Not at hno
    have := key (bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx) + 1)
      (fun k hk => hno k (Nat.lt_succ_iff.1 hk))
    have := total_le (run P (bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx) + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstable : ∀ m, run P (k + m) = run P k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, run_succ, ih, hfix]
  unfold saturate
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, hstable]
  exact hfix

end Termination

/-! ## Closure of the fixed point -/

section Closure

variable {P : Setup F Con Rol Ctx}

theorem step_mem {S : Ctx → Finset (PClause (LA F Con Rol))} (hfix : round P S = S)
    {v : Ctx} {c : PClause (LA F Con Rol)} (h : Step P S v c) : c ∈ S v := by
  classical
  have : c ∈ round P S v := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

theorem subsumed_self {c : PClause (LA F Con Rol)} {S : Finset (PClause (LA F Con Rol))}
    (h : c ∈ S) : Subsumed c S := ⟨c, h, subset_rfl, subset_rfl⟩

/-- **The fixed point is closed under the rules.** -/
theorem closed_of_fixed (hwf : P.WF) (hoff : P.offer = true)
    {S : Ctx → Finset (PClause (LA F Con Rol))}
    (hfix : round P S = S) : Closed P.O (stateOf P S) P.ord := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    exact subsumed_self (step_mem hfix (Or.inl ⟨a, ha, rfl⟩))
  · intro v oc hoc σ prem hprem _
    exact subsumed_self (step_mem hfix (Or.inr (Or.inl ⟨oc, hoc, σ, prem, hprem, rfl⟩)))
  · intro u c hc i a hai hmax
    have hmem : down a ∈ trig P S u i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hai, rfl, c, hc, hmax⟩
    refine ⟨P.strat u i (facts S u i) (trig P S u i), ?_, ?_⟩
    · show succS P S u i = _
      unfold succS; rw [if_pos ⟨_, hmem⟩]
    · have hs : succS P S u i = some (P.strat u i (facts S u i) (trig P S u i)) := by
        unfold succS; rw [if_pos ⟨_, hmem⟩]
      exact subsumed_self (step_mem hfix
        (Or.inr (Or.inr (Or.inl ⟨u, c, hc, i, a, hai, hmax, hs, rfl⟩))))
  · intro u c hc B hmax i v hs
    exact subsumed_self (step_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hoff, u, c, hc, B, hmax, i, hs, rfl⟩)))))
  · intro u i v hs c hc hneg hpos prem hprem _
    exact subsumed_self (step_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, v, hs, c, hc, hneg, hpos, prem, hprem, rfl⟩)))))
  · intro u i v hs a ha
    have hv : v = P.strat u i (facts S u i) (trig P S u i) := by
      have hs' : succS P S u i = some v := hs
      unfold succS at hs'
      split_ifs at hs' with h
      · exact (Option.some.inj hs').symm
    subst hv
    have := hwf.stratCore u i _ _ ha
    obtain ⟨b, hb, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    rw [up_down hb]
    exact subsumed_self hunit

/-- Without the offer, a fixed point is closed under the other rules. -/
theorem closed0_of_fixed (hwf : P.WF) {S : Ctx → Finset (PClause (LA F Con Rol))}
    (hfix : round P S = S) : Closed0 P.O (stateOf P S) P.ord := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    exact subsumed_self (step_mem hfix (Or.inl ⟨a, ha, rfl⟩))
  · intro v oc hoc σ prem hprem _
    exact subsumed_self (step_mem hfix (Or.inr (Or.inl ⟨oc, hoc, σ, prem, hprem, rfl⟩)))
  · intro u c hc i a hai hmax
    have hmem : down a ∈ trig P S u i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hai, rfl, c, hc, hmax⟩
    have hs : succS P S u i = some (P.strat u i (facts S u i) (trig P S u i)) := by
      unfold succS; rw [if_pos ⟨_, hmem⟩]
    exact ⟨_, hs, subsumed_self (step_mem hfix
      (Or.inr (Or.inr (Or.inl ⟨u, c, hc, i, a, hai, hmax, hs, rfl⟩))))⟩
  · intro u i v hs c hc hneg hpos prem hprem _
    exact subsumed_self (step_mem hfix
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, v, hs, c, hc, hneg, hpos, prem, hprem, rfl⟩)))))
  · intro u i v hs a ha
    have hv : v = P.strat u i (facts S u i) (trig P S u i) := by
      have hs' : succS P S u i = some v := hs
      unfold succS at hs'
      split_ifs at hs' with h
      · exact (Option.some.inj hs').symm
    subst hv
    have := hwf.stratCore u i _ _ ha
    obtain ⟨b, hb, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    rw [up_down hb]
    exact subsumed_self hunit

theorem succS_not_root (hwf : P.WF) {S : Ctx → Finset (PClause (LA F Con Rol))} {u v : Ctx}
    {i : F} (h : succS P S u i = some v) : ¬ P.isRoot v := by
  unfold succS at h
  split_ifs at h
  · rw [← Option.some.inj h]; exact hwf.stratNotRoot _ _ _ _

end Closure

/-! ## Invariants -/

section Invariants

variable {P : Setup F Con Rol Ctx}

/-- Shape invariant: bodies of successor contexts are interface atoms; root
clauses have empty bodies and no atom about a predecessor. -/
def ShapeInv (P : Setup F Con Rol Ctx) (S : Ctx → Finset (PClause (LA F Con Rol))) : Prop :=
  (∀ v, ¬ P.isRoot v → ∀ c ∈ S v, ∀ a ∈ c.neg, a.isV = true) ∧
  (∀ v, P.isRoot v → ∀ c ∈ S v, c.neg = ∅ ∧ ∀ a ∈ c.pos, a.isY = false)

theorem inst_not_y_of_guard {oc : OClause F Con Rol} (hg : oc.Guarded) {σ : ℕ → NT F}
    (hbody : ∀ x ∈ instBody σ oc, x.isY = false) :
    ∀ a ∈ oc.body ++ oc.head, (inst σ a).isY = false := by
  intro a ha
  have hz : ∀ j, a.term? = some (.z j) → σ j ≠ .y := by
    intro j hj hσ
    obtain ⟨g, hgb, hgj⟩ := hg.2 a ha j hj
    have hgi : inst σ g ∈ instBody σ oc := by
      simp only [instBody, List.mem_toFinset, List.mem_map]; exact ⟨g, hgb, rfl⟩
    have := hbody _ hgi
    cases g with
    | cx _ => exact hgj.elim
    | cn _ _ => exact hgj.elim
    | out R t =>
      cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        simp [inst, instT, hσ, LA.isY] at this
    | inn R t =>
      cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        simp [inst, instT, hσ, LA.isY] at this
  cases a with
  | cx _ => rfl
  | cn B t =>
    cases t with
    | f _ => rfl
    | z j =>
      have := hz j rfl
      show LA.isY (.cn B (σ j)) = false
      cases h : σ j with
      | y => exact absurd h this
      | f _ => rfl
  | out R t =>
    cases t with
    | f _ => rfl
    | z j =>
      have := hz j rfl
      show LA.isY (.out R (σ j)) = false
      cases h : σ j with
      | y => exact absurd h this
      | f _ => rfl
  | inn R t =>
    cases t with
    | f _ => rfl
    | z j =>
      have := hz j rfl
      show LA.isY (.inn R (σ j)) = false
      cases h : σ j with
      | y => exact absurd h this
      | f _ => rfl

theorem shapeInv_round (hwf : P.WF) {S : Ctx → Finset (PClause (LA F Con Rol))}
    (hS : ShapeInv P S) : ShapeInv P (round P S) := by
  classical
  constructor
  · intro v hv c hc a ha
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hS.1 v hv c hc a ha
    · have hstep := (Finset.mem_filter.1 hc).2
      rcases hstep with ⟨b, -, rfl⟩ | ⟨oc, -, σ, prem, hprem, rfl⟩ |
          ⟨u, c', -, i, b, hb, -, -, rfl⟩ | ⟨-, u, c', -, B, -, i, -, rfl⟩ |
          ⟨i, w, -, c', -, -, -, prem, hprem, rfl⟩
      · simp [unitC] at ha
      · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
        exact hS.1 v hv _ (hprem x hx).1 a hax
      · simp only [hyp, Finset.mem_singleton] at ha; subst ha; exact down_isV hb
      · simp only [hyp, Finset.mem_singleton] at ha; subst ha; rfl
      · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
        exact hS.1 v hv _ (hprem x hx).1 a hax
  · intro v hv c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hS.2 v hv c hc
    · have hstep := (Finset.mem_filter.1 hc).2
      rcases hstep with ⟨b, hb, rfl⟩ | ⟨oc, hoc, σ, prem, hprem, rfl⟩ |
          ⟨u, c', -, i, b, -, -, hs, rfl⟩ | ⟨-, u, c', -, B, -, i, hs, rfl⟩ |
          ⟨i, w, hs, c', -, -, hpos, prem, hprem, rfl⟩
      · refine ⟨rfl, fun a ha => ?_⟩
        simp only [unitC, Finset.mem_singleton] at ha; rw [ha]
        exact hwf.rootCoreNoY v hv b hb
      · have hbody : ∀ x ∈ instBody σ oc, x.isY = false := fun x hx =>
          (hS.2 v hv _ (hprem x hx).1).2 x (hprem x hx).2.1
        refine ⟨?_, fun a ha => ?_⟩
        · show (instBody σ oc).biUnion (fun a => (prem a).neg) = ∅
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
          rw [(hS.2 v hv _ (hprem x hx).1).1] at hax
          simp at hax
        · rcases Finset.mem_union.1 ha with ha | ha
          · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
            exact (hS.2 v hv _ (hprem x hx).1).2 a (Finset.mem_of_mem_erase hax)
          · simp only [instHead, List.mem_toFinset, List.mem_map] at ha
            obtain ⟨b, hb, rfl⟩ := ha
            exact inst_not_y_of_guard (hwf.guarded oc hoc) hbody b (List.mem_append_right _ hb)
      · exact absurd hv (succS_not_root hwf hs)
      · exact absurd hv (succS_not_root hwf hs)
      · refine ⟨?_, fun a ha => ?_⟩
        · show (c'.neg ∪ P.core w).biUnion (fun a => (prem a).neg) = ∅
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
          rw [(hS.2 v hv _ (hprem x hx).1).1] at hax
          simp at hax
        · rcases Finset.mem_union.1 ha with ha | ha
          · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
            exact (hS.2 v hv _ (hprem x hx).1).2 a (Finset.mem_of_mem_erase hax)
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
            exact up_not_isY i (hpos b hb)

theorem shapeInv_run (hwf : P.WF) (n : ℕ) : ShapeInv P (run P n) := by
  induction n with
  | zero => exact ⟨fun _ _ c hc => by simp [run] at hc, fun _ _ c hc => by simp [run] at hc⟩
  | succ n ih => rw [run_succ]; exact shapeInv_round hwf ih

end Invariants

/-! ## Invariants of runs without the offer -/

section NoOfferInv

variable {P : Setup F Con Rol Ctx}

/-- Conditions under which the offer may be off: no backward role atom in the
ontology and no core atom `R(x,y)`. -/
def NoOfferOK (P : Setup F Con Rol Ctx) : Prop :=
  (∀ oc ∈ P.O, oc.NoInn) ∧ ∀ v, ∀ a ∈ P.core v, isOutY a = false

/-- No clause head holds `R(f(x),x)` or `R(x,y)`. -/
def NoOfferInv (S : Ctx → Finset (PClause (LA F Con Rol))) : Prop :=
  ∀ v, ∀ c ∈ S v, ∀ a ∈ c.pos, isInnF a = false ∧ isOutY a = false

theorem noOfferInv_round (hwf : P.WF) (hoff : P.offer = false) (hok : NoOfferOK P)
    {S : Ctx → Finset (PClause (LA F Con Rol))} (hS : NoOfferInv S) :
    NoOfferInv (round P S) := by
  classical
  intro v c hc a ha
  rcases Finset.mem_union.1 hc with hc | hc
  · exact hS v c hc a ha
  rcases (Finset.mem_filter.1 hc).2 with ⟨b, hb, rfl⟩ | ⟨oc, hoc, σ, prem, hprem, rfl⟩ |
      ⟨u, c', hc', i, b, hbi, hmax, -, rfl⟩ | ⟨hon, -⟩ |
      ⟨i, w, -, c', hc', -, hpos, prem, hprem, rfl⟩
  · simp only [unitC, Finset.mem_singleton] at ha
    subst ha
    refine ⟨?_, hok.2 v _ hb⟩
    have := hwf.coreV v _ hb
    cases a with
    | inn R n => cases n <;> simp_all [LA.isV, isInnF]
    | _ => rfl
  · rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
      exact hS v _ (hprem x hx).1 a (Finset.mem_of_mem_erase hax)
    · simp only [instHead, List.mem_toFinset, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have hbn := hok.1 oc hoc b (List.mem_append_right _ hb)
      cases b with
      | cx _ => exact ⟨rfl, rfl⟩
      | cn _ _ => exact ⟨rfl, rfl⟩
      | inn R t => exact absurd rfl (hbn R t)
      | out R t =>
        refine ⟨rfl, ?_⟩
        cases t with
        | f _ => rfl
        | z j =>
          cases hσ : σ j with
          | f _ => simp [inst, instT, hσ, isOutY]
          | y =>
            exfalso
            obtain ⟨g, hgb, hgj⟩ := (hwf.guarded oc hoc).2 _ (List.mem_append_right _ hb) j rfl
            cases g with
            | cx _ => exact hgj.elim
            | cn _ _ => exact hgj.elim
            | inn R' t' => exact hok.1 oc hoc _ (List.mem_append_left _ hgb) R' t' rfl
            | out R' t' =>
              cases t' with
              | f _ => exact hgj.elim
              | z k =>
                have hk : k = j := hgj
                subst hk
                have hmem : inst σ (.out R' (.z k)) ∈ instBody σ oc := by
                  simp only [instBody, List.mem_toFinset, List.mem_map]; exact ⟨_, hgb, rfl⟩
                have := (hS v _ (hprem _ hmem).1 _ (hprem _ hmem).2.1).2
                simp [inst, instT, hσ, isOutY] at this
  · simp only [hyp, Finset.mem_singleton] at ha
    subst ha
    have hb := hS u c' hc' b hmax.1
    cases b with
    | cx _ => simp [LA.isF] at hbi
    | cn B n => cases n <;> simp_all [LA.isF, down, isInnF, isOutY]
    | out R n => cases n <;> simp_all [LA.isF, down, isInnF, isOutY]
    | inn R n => cases n <;> simp_all [LA.isF, down, isInnF, isOutY]
  · rw [hoff] at hon; exact Bool.noConfusion hon
  · rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 ha
      exact hS v _ (hprem x hx).1 a (Finset.mem_of_mem_erase hax)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      have hbV := hpos b hb
      have hbo := (hS w c' hc' b hb).2
      cases b with
      | cx _ => exact ⟨rfl, rfl⟩
      | cn B n => cases n <;> simp_all [LA.isV, up, isInnF, isOutY]
      | out R n => cases n <;> simp_all [LA.isV, up, isInnF, isOutY]
      | inn R n => cases n <;> simp_all [LA.isV, up, isInnF, isOutY]

theorem noOfferInv_run (hwf : P.WF) (hoff : P.offer = false) (hok : NoOfferOK P) (n : ℕ) :
    NoOfferInv (run P n) := by
  induction n with
  | zero => intro v c hc; simp [run] at hc
  | succ n ih => rw [run_succ]; exact noOfferInv_round hwf hoff hok ih

end NoOfferInv

/-! ## Soundness -/

section Soundness

variable {D : Type} (I : Interp F Con Rol D)

theorem holdsO_inst (p d : D) (σ : ℕ → NT F) (a : OA F Con Rol) :
    holdsO I d (fun j => evalN I p d (σ j)) a ↔ holdsL I p d (inst σ a) := by
  cases a with
  | cx _ => exact Iff.rfl
  | cn B t => cases t <;> rfl
  | out R t => cases t <;> rfl
  | inn R t => cases t <;> rfl

theorem holdsL_up (p d : D) (i : F) {a : LA F Con Rol} (ha : a.isV = true) :
    holdsL I d (I.fn i d) a ↔ holdsL I p d (up i a) := by
  cases a with
  | cx _ => exact Iff.rfl
  | cn B n => cases n with
    | y => exact Iff.rfl
    | f _ => simp [LA.isV] at ha
  | out R n => cases n with
    | y => exact Iff.rfl
    | f _ => simp [LA.isV] at ha
  | inn R n => cases n with
    | y => exact Iff.rfl
    | f _ => simp [LA.isV] at ha

variable {O : List (OClause F Con Rol)}

theorem hyper_valid {K : Finset (LA F Con Rol)} {oc : OClause F Con Rol} (hoc : oc ∈ O)
    (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hprem : ∀ a ∈ instBody σ oc, Valid O K (prem a)) : Valid O K (hyperRes σ oc prem) := by
  classical
  intro D I hm p d hK hbody
  by_cases hex : ∃ a ∈ instBody σ oc, ∃ x ∈ (prem a).pos, x ≠ a ∧ holdsL I p d x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩),
      hxt⟩
  · push Not at hex
    have htrue : ∀ a ∈ instBody σ oc, holdsL I p d a := by
      intro a ha
      obtain ⟨x, hx, hxt⟩ := hprem a ha D I hm p d hK (fun b hb =>
        hbody b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
      by_contra hna
      exact hex a ha x hx (by rintro rfl; exact hna hxt) hxt
    obtain ⟨b, hb, hbt⟩ := hm oc hoc d (fun j => evalN I p d (σ j)) (fun b hb => by
      rw [holdsO_inst]
      exact htrue _ (by
        simp only [instBody, List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩))
    refine ⟨inst σ b, Finset.mem_union_right _ ?_, (holdsO_inst I p d σ b).1 hbt⟩
    simp only [instHead, List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩

theorem pred_valid {K Kw : Finset (LA F Con Rol)} (i : F) {c : PClause (LA F Con Rol)}
    (hc : Valid O Kw c) (hneg : ∀ a ∈ c.neg, a.isV = true) (hpos : ∀ a ∈ c.pos, a.isV = true)
    (hKw : ∀ a ∈ Kw, a.isV = true)
    (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hprem : ∀ a ∈ c.neg ∪ Kw, Valid O K (prem a)) : Valid O K (predRes i c Kw prem) := by
  classical
  intro D I hm p d hK hbody
  by_cases hex : ∃ a ∈ c.neg ∪ Kw, ∃ x ∈ (prem a).pos, x ≠ up i a ∧ holdsL I p d x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩),
      hxt⟩
  · push Not at hex
    have htrue : ∀ a ∈ c.neg ∪ Kw, holdsL I p d (up i a) := by
      intro a ha
      obtain ⟨x, hx, hxt⟩ := hprem a ha D I hm p d hK (fun b hb =>
        hbody b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
      by_contra hna
      exact hex a ha x hx (by rintro rfl; exact hna hxt) hxt
    have hV : ∀ a ∈ c.neg ∪ Kw, a.isV = true := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact hneg a h
      · exact hKw a h
    obtain ⟨b, hb, hbt⟩ := hc D I hm d (I.fn i d)
      (fun a ha => (holdsL_up I p d i (hV a (Finset.mem_union_right _ ha))).2
        (htrue a (Finset.mem_union_right _ ha)))
      (fun a ha => (holdsL_up I p d i (hV a (Finset.mem_union_left _ ha))).2
        (htrue a (Finset.mem_union_left _ ha)))
    exact ⟨up i b, Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb, rfl⟩),
      (holdsL_up I p d i (hpos b hb)).1 hbt⟩

end Soundness

end ContextCalculus.CBAlg
