import ContextCalculus.CBAlg.Ground
import ContextCalculus.CBAlg.Classification

/-!
# The saturation procedure with the ground context

`Procedure.lean` extended by the nominal ground context of `Ground.lean`.
A state is the ground context's clause set and the clause sets of the
ordinary contexts.  One round adds

* to the ground context: the ABox units, every Hyper resolvent with
  `σ(x)` an individual, every Pred resolvent from a successor of an
  `f_i(o)`;
* to the ordinary contexts: everything of `Procedure.round`, and the Succ
  hypotheses and the label offers that the ground context sends to the
  successors of the `f_i(o)`.

The successor of `f_i(o)` is chosen by a strategy `gstrat` from the fact
triggers and all triggers over `f_i(o)`, as for ordinary contexts.

* `gsaturate_fixed`: termination within `gbound` rounds.
* `closedGr_of_fixed`, `closedG_of_fixed`: the fixed point is closed.
* `ginv_run`, `gvalid_run`: shape and soundness invariants.
* `gsat_consistent_iff`: the ontology with the ABox is consistent iff the
  saturated ground context does not hold the empty clause.
* `gsat_entails_iff`, `gsat_unsat_iff`: the query contexts of the same run
  give exactly the TBox answers (`Ground.entailsA_iff` turns them into the
  answers with the ABox).
-/

namespace ContextCalculus.CBAlg.Ground

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

instance GT.instFintype [Fintype F] [Fintype Ind] : Fintype (GT F Ind) :=
  Fintype.ofEquiv (Ind ⊕ (F × Ind))
    { toFun := fun x => match x with
        | .inl o => .i o
        | .inr (k, o) => .f k o
      invFun := fun t => match t with
        | .i o => .inl o
        | .f k o => .inr (k, o)
      left_inv := fun x => by rcases x with o | ⟨k, o⟩ <;> rfl
      right_inv := fun t => by rcases t with o | ⟨k, o⟩ <;> rfl }

instance GA.instFintype [Fintype F] [Fintype Ind] [Fintype Con] [Fintype Rol] :
    Fintype (GA F Con Rol Ind) :=
  Fintype.ofEquiv ((Con × GT F Ind) ⊕ (Rol × GT F Ind × GT F Ind))
    { toFun := fun x => match x with
        | .inl (B, t) => .c B t
        | .inr (R, s, t) => .r R s t
      invFun := fun a => match a with
        | .c B t => .inl (B, t)
        | .r R s t => .inr (R, s, t)
      left_inv := fun x => by rcases x with ⟨B, t⟩ | ⟨R, s, t⟩ <;> rfl
      right_inv := fun a => by rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ <;> rfl }

/-- A run with the ground context: the ordinary setup, the ABox facts, the
ground context's order and the strategy for successors of `f_i(o)`. -/
structure GSetup (F Con Rol Ind Ctx : Type) where
  P : Setup F Con Rol Ctx
  A : List (GA F Con Rol Ind)
  ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop
  gstrat : Ind → F → Finset (LA F Con Rol) → Finset (LA F Con Rol) → Ctx

structure GSetup.WF (G : GSetup F Con Rol Ind Ctx) : Prop where
  wf : G.P.WF
  offer : G.P.offer = true
  gstratCore : ∀ o i K T, G.P.core (G.gstrat o i K T) ⊆ K
  gstratNotRoot : ∀ o i K T, ¬ G.P.isRoot (G.gstrat o i K T)

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

section Defs

variable (G : GSetup F Con Rol Ind Ctx)

local notation "St" => Ctx → Finset (PClause (LA F Con Rol))
local notation "XS" => Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))

open Classical in
noncomputable def gfacts (Sg : Finset (GC F Con Rol Ind)) (o : Ind) (i : F) :
    Finset (LA F Con Rol) :=
  Finset.univ.filter fun a => ∃ b, isFG o i b = true ∧ downG b = a ∧ unitG b ∈ Sg

open Classical in
noncomputable def gtrig (Sg : Finset (GC F Con Rol Ind)) (o : Ind) (i : F) :
    Finset (LA F Con Rol) :=
  Finset.univ.filter fun a => ∃ b, isFG o i b = true ∧ downG b = a ∧ ∃ c ∈ Sg, MaxG G.ordG c b

open Classical in
noncomputable def gsucc (Sg : Finset (GC F Con Rol Ind)) (o : Ind) (i : F) : Option Ctx :=
  if (gtrig G Sg o i).Nonempty then some (G.gstrat o i (gfacts Sg o i) (gtrig G Sg o i))
  else none

/-- Clauses the ground context sends to an ordinary context `v`. -/
def StepX (X : XS) (v : Ctx) (c : PClause (LA F Con Rol)) : Prop :=
  (∃ c' ∈ X.1, ∃ o i b, isFG o i b = true ∧ MaxG G.ordG c' b ∧ gsucc G X.1 o i = some v ∧
    c = hyp (downG b)) ∨
  (∃ c' ∈ X.1, ∃ (o : Ind) (B : Con), MaxG G.ordG c' (.c B (.i o)) ∧
    ∃ i, gsucc G X.1 o i = some v ∧ c = hyp (.cn B .y))

/-- One-step derivability in the ground context. -/
def StepG (X : XS) (c : GC F Con Rol Ind) : Prop :=
  (∃ a ∈ G.A, c = unitG a) ∨
  (∃ o, ∃ oc ∈ G.P.O, ∃ (σ : ℕ → GT F Ind) (prem : GA F Con Rol Ind → GC F Con Rol Ind),
    (∀ a ∈ instBodyG o σ oc, prem a ∈ X.1 ∧ MaxG G.ordG (prem a) a) ∧
    c = hyperResG o σ oc prem) ∨
  (∃ o i v, gsucc G X.1 o i = some v ∧ ∃ c' ∈ X.2 v, (∀ a ∈ c'.neg, a.isV = true) ∧
    (∀ a ∈ c'.pos, a.isV = true) ∧ ∃ prem : LA F Con Rol → GC F Con Rol Ind,
    (∀ a ∈ c'.neg ∪ G.P.core v, prem a ∈ X.1 ∧ MaxG G.ordG (prem a) (upG o i a)) ∧
    c = predResG o i c' (G.P.core v) prem)

open Classical in
noncomputable def groundRound (X : XS) : XS :=
  (X.1 ∪ Finset.univ.filter (StepG G X),
    fun v => round G.P X.2 v ∪ Finset.univ.filter (StepX G X v))

noncomputable def grun (n : ℕ) : XS := (groundRound G)^[n] (∅, fun _ => ∅)

variable [Fintype Ctx]

def gtotal (X : XS) : ℕ := X.1.card + total X.2

def gbound : ℕ := Fintype.card (GC F Con Rol Ind) +
  bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx)

noncomputable def gsaturate : XS := grun G (gbound (F := F) (Con := Con) (Rol := Rol)
  (Ind := Ind) (Ctx := Ctx))

end Defs

/-! ## Termination -/

section Termination

variable (G : GSetup F Con Rol Ind Ctx)

theorem groundRound_sub (X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))) :
    X.1 ⊆ (groundRound G X).1 ∧ ∀ v, X.2 v ⊆ (groundRound G X).2 v :=
  ⟨Finset.subset_union_left, fun v => (round_sub G.P X.2 v).trans Finset.subset_union_left⟩

theorem grun_succ (n : ℕ) : grun G (n + 1) = groundRound G (grun G n) :=
  Function.iterate_succ_apply' _ _ _

variable [Fintype Ctx]

theorem gtotal_le (X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))) :
    gtotal X ≤ gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx) := by
  unfold gtotal gbound
  have h1 := Finset.card_le_univ X.1
  have h2 := total_le X.2
  omega

theorem gtotal_lt_of_ne (X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol))))
    (h : groundRound G X ≠ X) : gtotal X < gtotal (groundRound G X) := by
  classical
  unfold gtotal
  obtain ⟨h1, h2⟩ := groundRound_sub G X
  have hmono : total X.2 ≤ total (groundRound G X).2 :=
    Finset.sum_le_sum fun v _ => Finset.card_le_card (h2 v)
  by_cases hg : (groundRound G X).1 = X.1
  · have hne : (groundRound G X).2 ≠ X.2 := by
      intro h'
      exact h (Prod.ext hg h')
    obtain ⟨v, hv⟩ : ∃ v, (groundRound G X).2 v ≠ X.2 v := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have : total X.2 < total (groundRound G X).2 := by
      unfold total
      apply Finset.sum_lt_sum
      · intro w _; exact Finset.card_le_card (h2 w)
      · exact ⟨v, Finset.mem_univ _, Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨h2 v, fun h => hv h.symm⟩)⟩
    rw [hg]; omega
  · have : X.1.card < (groundRound G X).1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h1, fun h => hg h.symm⟩)
    omega

/-- **Termination** with the ground context. -/
theorem gsaturate_fixed : groundRound G (gsaturate G) = gsaturate G := by
  classical
  have key : ∀ n, (∀ k < n, groundRound G (grun G k) ≠ grun G k) → n ≤ gtotal (grun G n) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 := gtotal_lt_of_ne G (grun G n) (h n (Nat.lt_succ_self n))
      rw [grun_succ]
      omega
  have hex : ∃ k ≤ gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx),
      groundRound G (grun G k) = grun G k := by
    by_contra hno
    push Not at hno
    have := key (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx) + 1)
      (fun k hk => hno k (Nat.lt_succ_iff.1 hk))
    have := gtotal_le (grun G (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
      (Ctx := Ctx) + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstable : ∀ m, grun G (k + m) = grun G k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, grun_succ, ih, hfix]
  unfold gsaturate
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, hstable]
  exact hfix

end Termination

/-! ## Closure of the fixed point -/

section Closure

variable {G : GSetup F Con Rol Ind Ctx}
  {X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))}

theorem stepG_mem (hfix : groundRound G X = X) {c : GC F Con Rol Ind} (h : StepG G X c) :
    c ∈ X.1 := by
  classical
  have : c ∈ (groundRound G X).1 :=
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

theorem stepX_mem (hfix : groundRound G X = X) {v : Ctx} {c : PClause (LA F Con Rol)}
    (h : StepX G X v c) : c ∈ X.2 v := by
  classical
  have : c ∈ (groundRound G X).2 v :=
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

/-- The ordinary part of a fixed point is a fixed point of `round`. -/
theorem round_fixed (hfix : groundRound G X = X) : round G.P X.2 = X.2 := by
  funext v
  apply le_antisymm
  · intro c hc
    have : c ∈ (groundRound G X).2 v := Finset.mem_union_left _ hc
    rwa [hfix] at this
  · exact round_sub G.P X.2 v

theorem closedG_of_fixed (hwf : G.WF) (hfix : groundRound G X = X) :
    ClosedG G.P.O (stateOf G.P X.2) G.P.ord :=
  (closed_of_fixed (P := G.P) hwf.wf hwf.offer (round_fixed hfix)).toG

theorem subG_self {c : GC F Con Rol Ind} {S : Finset (GC F Con Rol Ind)} (h : c ∈ S) :
    SubG c S := ⟨c, h, subset_rfl, subset_rfl⟩

theorem closedGr_of_fixed (hwf : G.WF) (hfix : groundRound G X = X) :
    ClosedGr G.P.O G.A (stateOf G.P X.2) G.P.ord ⟨X.1, gsucc G X.1⟩ G.ordG := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact subG_self (stepG_mem hfix (Or.inl ⟨a, ha, rfl⟩))
  · intro o oc hoc σ prem hprem _
    exact subG_self (stepG_mem hfix (Or.inr (Or.inl ⟨o, oc, hoc, σ, prem, hprem, rfl⟩)))
  · intro c hc o i a hai hmax
    have hmem : downG a ∈ gtrig G X.1 o i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hai, rfl, c, hc, hmax⟩
    have hs : gsucc G X.1 o i = some (G.gstrat o i (gfacts X.1 o i) (gtrig G X.1 o i)) := by
      unfold gsucc; rw [if_pos ⟨_, hmem⟩]
    refine ⟨_, hs, hyp (downG a), stepX_mem hfix (Or.inl ⟨c, hc, o, i, a, hai, hmax, hs, rfl⟩),
      ?_, ?_, ?_⟩
    · intro b hb
      simp only [hyp, Finset.mem_singleton] at hb
      subst hb
      refine ⟨downG_isV hai, c, hc, ?_, subset_rfl, ?_⟩
      · rw [upG_downG hai]; exact hmax
      · rw [upG_downG hai]
    · intro b hb hne
      simp only [hyp, Finset.mem_singleton] at hb
      exact absurd hb hne
    · intro b hb hne
      simp only [hyp, Finset.mem_singleton] at hb
      exact absurd hb hne
  · intro c hc o B hmax i v hs
    exact subsumed_self (stepX_mem hfix (Or.inr ⟨c, hc, o, B, hmax, i, hs, rfl⟩))
  · intro o i v hs c hc hneg hpos prem hprem _
    exact subG_self (stepG_mem hfix
      (Or.inr (Or.inr ⟨o, i, v, hs, c, hc, hneg, hpos, prem, hprem, rfl⟩)))
  · intro o i v hs a ha
    have hv : v = G.gstrat o i (gfacts X.1 o i) (gtrig G X.1 o i) := by
      have hs' : gsucc G X.1 o i = some v := hs
      unfold gsucc at hs'
      split_ifs at hs' with h
      · exact (Option.some.inj hs').symm
    subst hv
    have := hwf.gstratCore o i _ _ ha
    obtain ⟨b, hb, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    rw [upG_downG hb]
    exact subG_self hunit

theorem gsucc_not_root (hwf : G.WF) {Sg : Finset (GC F Con Rol Ind)} {o : Ind} {i : F} {v : Ctx}
    (h : gsucc G Sg o i = some v) : ¬ G.P.isRoot v := by
  unfold gsucc at h
  split_ifs at h
  · rw [← Option.some.inj h]; exact hwf.gstratNotRoot _ _ _ _

end Closure

/-! ## Invariants -/

section Invariants

variable {G : GSetup F Con Rol Ind Ctx}

/-- Shape invariant: `ShapeInv` for the ordinary contexts, empty bodies in
the ground context. -/
def GInv (G : GSetup F Con Rol Ind Ctx)
    (X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))) : Prop :=
  ShapeInv G.P X.2 ∧ ∀ c ∈ X.1, c.neg = ∅

theorem ginv_round (hwf : G.WF)
    {X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))}
    (hX : GInv G X) : GInv G (groundRound G X) := by
  classical
  have hr := shapeInv_round hwf.wf hX.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv c hc a ha
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hr.1 v hv c hc a ha
    · rcases (Finset.mem_filter.1 hc).2 with ⟨c', -, o, i, b, hb, -, -, rfl⟩ |
          ⟨c', -, o, B, -, i, -, rfl⟩
      · simp only [hyp, Finset.mem_singleton] at ha; subst ha; exact downG_isV hb
      · simp only [hyp, Finset.mem_singleton] at ha; subst ha; rfl
  · intro v hv c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hr.2 v hv c hc
    · rcases (Finset.mem_filter.1 hc).2 with ⟨c', -, o, i, b, -, -, hs, -⟩ |
          ⟨c', -, o, B, -, i, hs, -⟩
      · exact absurd hv (gsucc_not_root hwf hs)
      · exact absurd hv (gsucc_not_root hwf hs)
  · intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hX.2 c hc
    · rcases (Finset.mem_filter.1 hc).2 with ⟨a, -, rfl⟩ | ⟨o, oc, -, σ, prem, hprem, rfl⟩ |
          ⟨o, i, v, -, c', -, -, -, prem, hprem, rfl⟩
      · rfl
      · show (instBodyG o σ oc).biUnion (fun a => (prem a).neg) = ∅
        apply Finset.eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 hb
        rw [hX.2 _ (hprem a ha).1] at hb; simp at hb
      · show (c'.neg ∪ G.P.core v).biUnion (fun a => (prem a).neg) = ∅
        apply Finset.eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 hb
        rw [hX.2 _ (hprem a ha).1] at hb; simp at hb

theorem ginv_run (hwf : G.WF) (n : ℕ) : GInv G (grun G n) := by
  induction n with
  | zero => exact ⟨⟨fun _ _ c hc => by simp [grun] at hc, fun _ _ c hc => by simp [grun] at hc⟩,
      fun c hc => by simp [grun] at hc⟩
  | succ n ih => rw [grun_succ]; exact ginv_round hwf ih

/-- Soundness invariant: ordinary clauses valid for their cores, ground
clauses valid for the TBox and the ABox. -/
def GValid (G : GSetup F Con Rol Ind Ctx)
    (X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))) : Prop :=
  ValidInv G.P X.2 ∧ ∀ c ∈ X.1, ValidG G.P.O G.A c

theorem gvalid_round (hwf : G.WF)
    {X : Finset (GC F Con Rol Ind) × (Ctx → Finset (PClause (LA F Con Rol)))}
    (hX : GValid G X) : GValid G (groundRound G X) := by
  classical
  have hr := validInv_round hwf.wf hX.1
  refine ⟨?_, ?_⟩
  · intro v c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hr v c hc
    · rcases (Finset.mem_filter.1 hc).2 with ⟨c', -, o, i, b, -, -, -, rfl⟩ |
          ⟨c', -, o, B, -, i, -, rfl⟩
      · exact hyp_valid _ _ _
      · exact hyp_valid _ _ _
  · intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hX.2 c hc
    · rcases (Finset.mem_filter.1 hc).2 with ⟨a, ha, rfl⟩ | ⟨o, oc, hoc, σ, prem, hprem, rfl⟩ |
          ⟨o, i, v, -, c', hc', hneg, hpos, prem, hprem, rfl⟩
      · exact abox_valid ha
      · exact hyperG_valid o hoc σ prem (fun a ha => hX.2 _ (hprem a ha).1)
      · exact predG_valid o i (hX.1 v c' hc') hneg hpos (hwf.wf.coreV v) prem
          (fun a ha => hX.2 _ (hprem a ha).1)

theorem gvalid_run (hwf : G.WF) (n : ℕ) : GValid G (grun G n) := by
  induction n with
  | zero => exact ⟨fun v c hc => by simp [grun] at hc, fun c hc => by simp [grun] at hc⟩
  | succ n ih => rw [grun_succ]; exact gvalid_round hwf ih

end Invariants

/-! ## Exact readouts of one run -/

section Readout

variable {G : GSetup F Con Rol Ind Ctx} [Fintype Ctx]

/-- The shape of the ordinary contexts of the saturated state. -/
theorem gsat_shapeT (hwf : G.WF) (ho : OrdSpec G.P) :
    ShapeT (stateOf G.P (gsaturate G).2) G.P.ord (rankV ho) (fun v => ¬ G.P.isRoot v) := by
  have hsh := (ginv_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))).1
  refine ⟨fun u i v h => succS_not_root hwf.wf h, fun v hv c hc a ha => hsh.1 v hv c hc a ha,
    fun v _ a ha => hwf.wf.coreV v a ha, ho.irrefl, fun v _ => (rankV_spec ho v).1,
    fun v _ c _ a _ b _ hab => (rankV_spec ho v).2.1 a b hab,
    fun v _ => (rankV_spec ho v).2.2⟩

/-- **Consistency with an ABox from one run.**  For a guarded TBox and ABox
facts over individuals, the ontology is consistent iff the saturated ground
context does not hold the empty clause. -/
theorem gsat_consistent_iff (hwf : G.WF) (ho : OrdSpec G.P)
    {rkG : GA F Con Rol Ind → ℕ} (hirr : ∀ a, ¬ G.ordG a a) (hinj : Function.Injective rkG)
    (hext : ∀ a b, G.ordG a b → rkG a < rkG b) (hA : ∀ a ∈ G.A, IndAtom a) :
    ConsistentA G.P.O G.A ↔ PClause.bot ∉ (gsaturate G).1 := by
  have hfix := gsaturate_fixed G
  have hinv := ginv_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hval := gvalid_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  exact ground_consistent_iff (closedGr_of_fixed hwf hfix) (closedG_of_fixed hwf hfix)
    (gsat_shapeT hwf ho) (fun o i v hs => gsucc_not_root hwf hs) hwf.wf.guarded hA
    hinv.2 hirr hinj (fun _ _ a _ b _ hab => hext a b hab) hval.2

/-- The model of a root context of the saturated state (as
`Classification.saturate_model`, for the combined run). -/
theorem gsat_model (hwf : G.WF) (ho : OrdSpec G.P) {r : Ctx} (hr : G.P.isRoot r)
    (hbot : PClause.bot ∉ (gsaturate G).2 r) (W : LA F Con Rol → Prop)
    (hW : ∀ a b, rootLt G.P r a b → W b → W a) :
    ∃ rkr : LA F Con Rol → ℕ, Function.Injective rkr ∧ LowerSet rkr W ∧
      ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I G.P.O ∧
        (∀ A, LA.cx A ∈ G.P.core r → I.conc A d) ∧
        ∀ B, (∀ c ∈ (gsaturate G).2 r, ∀ a ∈ c.pos, a ≠ .cx B → rkr (.cx B) < rkr a) →
          unitC (.cx B) ∉ (gsaturate G).2 r → ¬ I.conc B d := by
  classical
  obtain ⟨rkr, hinj, hext, hlow⟩ := exists_root_rank ho r W hW
  refine ⟨rkr, hinj, hlow, ?_⟩
  let S := (gsaturate G).2
  have hfix := gsaturate_fixed G
  have hsh := (ginv_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))).1
  let rk : Ctx → LA F Con Rol → ℕ := fun v => if v = r then rkr else rankV ho v
  have hshape : Shape (stateOf G.P S) G.P.ord rk r := by
    refine ⟨?_, ?_, hbot, ?_, ?_, ho.irrefl, ?_, ?_, ?_⟩
    · intro u i h
      exact succS_not_root hwf.wf h hr
    · intro c hc; exact (hsh.2 r hr c hc).1
    · intro v _ c hc a ha
      by_cases hvr : G.P.isRoot v
      · have := (hsh.2 v hvr c hc).1
        simp [stateOf] at hc
        rw [this] at ha; simp at ha
      · exact hsh.1 v hvr c hc a ha
    · intro v _ a ha; exact hwf.wf.coreV v a ha
    · intro v
      by_cases hvr : v = r
      · simp only [rk, hvr, if_true]; exact hinj
      · simp only [rk, hvr, if_false]; exact (rankV_spec ho v).1
    · intro v c hc a ha b hb hab
      by_cases hvr : v = r
      · subst hvr
        simp only [rk, if_true]
        have hy := (hsh.2 v hr c hc).2
        exact hext a b ⟨hab, hy a ha, hy b hb⟩
      · simp only [rk, hvr, if_false]
        exact (rankV_spec ho v).2.1 a b hab
    · intro v hvr
      simp only [rk, hvr, if_false]
      exact (rankV_spec ho v).2.2
  obtain ⟨D, I, d, hm, hcore, hread⟩ :=
    completeness (closedG_of_fixed hwf hfix) hshape hwf.wf.guarded
  refine ⟨D, I, d, hm, hcore, fun B hmin hunit => hread B ?_ hunit⟩
  intro c hc a ha hne
  have : rk r = rkr := by simp [rk]
  rw [this]
  exact hmin c hc a ha hne

/-- **Exact TBox subsumption readout of the combined run.** -/
theorem gsat_entails_iff (hwf : G.WF) (ho : OrdSpec G.P) {r : Ctx} (hr : G.P.isRoot r)
    {A B : Con} (hcore : G.P.core r = {.cx A})
    (hmin : ∀ a, a.isY = false → ¬ G.P.ord r a (.cx B)) :
    (PClause.bot ∈ (gsaturate G).2 r ∨ unitC (.cx B) ∈ (gsaturate G).2 r) ↔
      Entails G.P.O A B := by
  classical
  have hval := (gvalid_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))).1
  have hK : ∀ {D : Type} (I : Interp F Con Rol D) (d : D), I.conc A d →
      ∀ a ∈ G.P.core r, holdsL I d d a := by
    intro D I d hA a ha
    rw [hcore, Finset.mem_singleton] at ha; subst ha; exact hA
  constructor
  · rintro (h | h) D I hm d hA
    · obtain ⟨x, hx, -⟩ := hval r _ h D I hm d d (hK I d hA)
        (fun b hb => by simp [PClause.bot] at hb)
      simp [PClause.bot] at hx
    · obtain ⟨x, hx, hxt⟩ := hval r _ h D I hm d d (hK I d hA)
        (fun b hb => by simp [unitC] at hb)
      simp only [unitC, Finset.mem_singleton] at hx
      subst hx
      exact hxt
  · intro hE
    by_contra hno
    push Not at hno
    obtain ⟨hbot, hunit⟩ := hno
    obtain ⟨rkr, hinj, hlow, D, I, d, hm, hc, hread⟩ :=
      gsat_model hwf ho hr hbot (fun a => a = .cx B)
        (fun a b h hb => by
          subst hb
          exact absurd h.1 (hmin a h.2.1))
    have hA : I.conc A d := hc A (by rw [hcore]; exact Finset.mem_singleton_self _)
    refine hread B (fun c _ a _ hne => ?_) hunit (hE D I hm d hA)
    rcases lt_trichotomy (rkr (.cx B)) (rkr a) with h | h | h
    · exact h
    · exact absurd (hinj h).symm hne
    · exact absurd (hlow _ _ rfl h) hne

/-- **Exact TBox unsatisfiability readout of the combined run.** -/
theorem gsat_unsat_iff (hwf : G.WF) (ho : OrdSpec G.P) {r : Ctx} (hr : G.P.isRoot r)
    {A : Con} (hcore : G.P.core r = {.cx A}) :
    PClause.bot ∈ (gsaturate G).2 r ↔ Unsat G.P.O A := by
  classical
  have hval := (gvalid_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))).1
  constructor
  · intro h D I hm d hA
    obtain ⟨x, hx, -⟩ := hval r _ h D I hm d d (by
      rw [hcore]; intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hA)
      (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx
  · intro hU
    by_contra hbot
    obtain ⟨-, -, -, D, I, d, hm, hc, -⟩ :=
      gsat_model hwf ho hr hbot (fun _ => False) (fun _ _ _ h => h)
    exact hU D I hm d (hc A (by rw [hcore]; exact Finset.mem_singleton_self _))

/-- **Subsumption with an ABox from one run**: `A ⊑ B` holds with the ABox
iff the ground context holds the empty clause, or the query context of `A`
holds the empty clause or `→ B(x)`. -/
theorem gsat_entailsA_iff (hwf : G.WF) (ho : OrdSpec G.P)
    {rkG : GA F Con Rol Ind → ℕ} (hirr : ∀ a, ¬ G.ordG a a) (hinj : Function.Injective rkG)
    (hext : ∀ a b, G.ordG a b → rkG a < rkG b) (hA : ∀ a ∈ G.A, IndAtom a)
    {r : Ctx} (hr : G.P.isRoot r) {A B : Con} (hcore : G.P.core r = {.cx A})
    (hmin : ∀ a, a.isY = false → ¬ G.P.ord r a (.cx B)) :
    EntailsA G.P.O G.A A B ↔
      (PClause.bot ∈ (gsaturate G).1 ∨ PClause.bot ∈ (gsaturate G).2 r ∨
        unitC (.cx B) ∈ (gsaturate G).2 r) := by
  rw [entailsA_iff hwf.wf.guarded, gsat_consistent_iff hwf ho hirr hinj hext hA,
    ← gsat_entails_iff hwf ho hr hcore hmin, not_not]

end Readout

end ContextCalculus.CBAlg.Ground
