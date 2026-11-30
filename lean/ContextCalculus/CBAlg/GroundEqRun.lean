import ContextCalculus.CBAlg.GroundEqSound
import ContextCalculus.CBAlg.GroundEqBody
import ContextCalculus.CBAlg.EqProc
import ContextCalculus.CBAlg.GroundProc

/-!
# H5, step 5: KM's run with equality in the ground context

The procedure: a state is KM's ground clause set `KS` (clauses over `KA`) and
the clause sets of the successor contexts.  One round adds, in the ground
context, the ABox units, KM's Eq rules into equations, inequations and atoms
and Factor (premises maximal in KM's order read through the canonical
encoding, `IsMaxKC`), Hyper with equality at every individual (premises
strictly maximal, no trivial head equation, trivial head inequations
dropped), Pred from the successor context of `(o, k)` and the core facts of
that context; in every successor context the rules of `EqProc` and the
hypotheses pushed from the ground context (Succ of a maximal atom over
`f_k(o)`, the offer of a maximal `B(o)`).  The successor of `(o, k)` is
chosen by `gstrat` from the facts and the triggers over `f_k(o)`.

* `ksat_fixed`: the run reaches a fixed point after `card KC + card Ctx ×
  card GC` rounds.
* At a fixed point the state is closed (`kclosed_of_fixed`,
  `khyp_of_fixed`, `kforest_of_fixed`, and `EqProc.closedE_of_fixed` for the
  successor contexts), every clause is sound (`kvalid_run`, `lvalid_run`),
  and the shape conditions hold (`kinv_run`, `EqProc.shInv` for the
  combined run).
* **`km_eq_run_consistent_iff`**: for a guarded ontology with equality
  meeting `IneqOK` and an ABox of facts between individuals, if KM's
  saturated ground state has no head equation with an individual as larger
  side (no merge of two individuals) and is local (`KLocal`), the ontology
  and the ABox are consistent iff the saturated ground state has no empty
  clause.
-/

namespace ContextCalculus.CBAlg.GroundEqRun

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

instance KA.instFintype [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] :
    Fintype (KA F Con Rol Ind) :=
  Fintype.ofEquiv (GA F Con Rol Ind ⊕ (GT F Ind × GT F Ind))
    { toFun := fun x => match x with
        | .inl a => .a a
        | .inr (s, t) => .e s t
      invFun := fun x => match x with
        | .a a => .inl a
        | .e s t => .inr (s, t)
      left_inv := fun x => by rcases x with a | ⟨s, t⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Local atoms and clauses of the successor contexts. -/
abbrev LAg (F Con Rol : Type) := EqGlobal.GA F Con Rol
abbrev LCg (F Con Rol : Type) := EqGlobal.GC F Con Rol

/-- Parameters of KM's run with an ABox and equality. -/
structure KSetup (F Con Rol Ind Ctx : Type) where
  /-- The successor contexts (ontology, function ranks, maximality, cores,
  context choice between successor contexts). -/
  P : EqProc.SetupE F Con Rol Ctx
  /-- The ABox. -/
  A : List (GA F Con Rol Ind)
  /-- KM's term rank and literal rank in the ground context. -/
  tr : GT F Ind → ℕ
  lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  /-- The successor context of `(o, k)` from its facts and triggers (in
  successor coordinates). -/
  gstrat : Ind → F → Finset (LAg F Con Rol) → Finset (LAg F Con Rol) → Ctx

structure KSetup.WF (K : KSetup F Con Rol Ind Ctx) : Prop where
  P : K.P.WF
  gstratNotRoot : ∀ o k Kf T, ¬ K.P.isRoot (K.gstrat o k Kf T)
  trInj : Function.Injective K.tr
  low : IndLow K.tr
  abox : ∀ a ∈ K.A, IndFact a
  gstratCore : ∀ o k Kf T, K.P.core (K.gstrat o k Kf T) ⊆ Kf

abbrev XK (F Con Rol Ind Ctx : Type) := Finset (KC F Con Rol Ind) × (Ctx → Finset (LCg F Con Rol))

section Defs

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] (K : KSetup F Con Rol Ind Ctx)

open Classical in
/-- Facts over `f_k(o)`, in successor coordinates. -/
noncomputable def gfactsK (KS : Finset (KC F Con Rol Ind)) (o : Ind) (k : F) :
    Finset (LAg F Con Rol) :=
  Finset.univ.filter fun a => ∃ x, OverF o k x ∧ a = downE x ∧
    (⟨∅, {.a x}⟩ : KC F Con Rol Ind) ∈ KS

open Classical in
/-- Triggers over `f_k(o)`, in successor coordinates. -/
noncomputable def gtrigK (KS : Finset (KC F Con Rol Ind)) (o : Ind) (k : F) :
    Finset (LAg F Con Rol) :=
  Finset.univ.filter fun a => ∃ x, OverF o k x ∧ a = downE x ∧
    ∃ c ∈ KS, IsMaxKC K.tr K.lr c (true, .a x)

open Classical in
noncomputable def gsuccK (KS : Finset (KC F Con Rol Ind)) (o : Ind) (k : F) : Option Ctx :=
  if (gtrigK K KS o k).Nonempty then some (K.gstrat o k (gfactsK KS o k) (gtrigK K KS o k))
  else none

/-- One step in the ground context. -/
def StepK (X : XK F Con Rol Ind Ctx) (c : KC F Con Rol Ind) : Prop :=
  (∃ a ∈ K.A, c = ⟨∅, {.a a}⟩) ∨
  (∃ c₀ ∈ X.1, ∃ c₁ ∈ X.1, ∃ s t u, IsMaxKC K.tr K.lr c₀ (true, .e s t) ∧
    IsMaxKC K.tr K.lr c₁ (true, .e s u) ∧ u ≠ t ∧ c = supPK K.tr c₀ c₁ s t u) ∨
  (∃ c₀ ∈ X.1, ∃ c₁ ∈ X.1, ∃ s t u, IsMaxKC K.tr K.lr c₀ (true, .e s t) ∧
    IsMaxKC K.tr K.lr c₁ (false, .e s u) ∧ c = supNK K.tr c₀ c₁ s t u) ∨
  (∃ c₁ ∈ X.1, ∃ s t t', IsMaxKC K.tr K.lr c₁ (true, .e s t) ∧ KA.e s t' ∈ c₁.pos ∧ t' ≠ t ∧
    c = factK K.tr c₁ s t t') ∨
  (∃ c₀ ∈ X.1, ∃ c₁ ∈ X.1, ∃ s t x, IsMaxKC K.tr K.lr c₀ (true, .e s t) ∧
    IsMaxKC K.tr K.lr c₁ (true, .a x) ∧ OnS s x ∧ c = supRK c₀ c₁ s t x) ∨
  (∃ o, ∃ oc ∈ K.P.O, ∃ (σ : ℕ → GT F Ind) (prem : OA F Con Rol → KC F Con Rol Ind),
    (∀ a ∈ oc.body, prem a ∈ X.1 ∧
      StrictMaxR (fun y => EqPred.rk K.lr (canonC K.tr y)) (prem a) (.a (instG o σ a))) ∧
    (∀ p ∈ oc.heq, instTG o σ p.1 ≠ instTG o σ p.2) ∧ c = hypResK K.tr o σ oc prem) ∨
  (∃ o k v, gsuccK K X.1 o k = some v ∧ ∃ c' ∈ X.2 v, (∀ a ∈ c'.neg ∪ c'.pos, EqGlobal.IsI a) ∧
    ∃ prem : LAg F Con Rol → KC F Con Rol Ind,
    (∀ a ∈ c'.neg ∪ K.P.core v, prem a ∈ X.1 ∧ StrictMaxR (rkK K.tr K.lr) (prem a) (upE o k a)) ∧
    c = predK o k c' (K.P.core v) prem) ∨
  (∃ o k v, gsuccK K X.1 o k = some v ∧ ∃ a ∈ K.P.core v, c = ⟨∅, {upE o k a}⟩) ∨
  (∃ o k v, gsuccK K X.1 o k = some v ∧ ∃ c' ∈ X.2 v, ∃ B : Con,
    (.p (.c B) (some .y) : LAg F Con Rol) ∈ c'.pos ∧
    c = ⟨{.a (.c B (.i o))}, {.a (.c B (.i o))}⟩)

/-- Hypotheses pushed from the ground context into a successor context. -/
def StepL (X : XK F Con Rol Ind Ctx) (v : Ctx) (c : LCg F Con Rol) : Prop :=
  (∃ c' ∈ X.1, ∃ o k x, IsMaxKC K.tr K.lr c' (true, .a x) ∧ OverF o k x ∧
    gsuccK K X.1 o k = some v ∧ c = EqGlobal.hypC (downE x)) ∨
  (∃ c' ∈ X.1, ∃ o B, IsMaxKC K.tr K.lr c' (true, .a (.c B (.i o))) ∧
    ∃ k, gsuccK K X.1 o k = some v ∧ c = EqGlobal.hypC (.p (.c B) (some .y)))

open Classical in
noncomputable def roundK (X : XK F Con Rol Ind Ctx) : XK F Con Rol Ind Ctx :=
  (X.1 ∪ Finset.univ.filter (StepK K X),
    fun v => EqProc.roundE K.P X.2 v ∪ Finset.univ.filter (StepL K X v))

noncomputable def runK (n : ℕ) : XK F Con Rol Ind Ctx := (roundK K)^[n] (∅, fun _ => ∅)

variable [Fintype Ctx]

def kbound : ℕ := Fintype.card (KC F Con Rol Ind) + Fintype.card Ctx * Fintype.card (LCg F Con Rol)

/-- KM's saturated state. -/
noncomputable def ksat : XK F Con Rol Ind Ctx :=
  runK K (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx))

end Defs

/-! ## Termination -/

section Termination

/-- A round that only adds clauses reaches a fixed point within the number of
possible clauses. -/
theorem iterate_fixed2 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype Ctx] (r : Finset α × (Ctx → Finset β) → Finset α × (Ctx → Finset β))
    (hinf : ∀ X, X.1 ⊆ (r X).1 ∧ ∀ v, X.2 v ⊆ (r X).2 v) :
    r (r^[Fintype.card α + Fintype.card Ctx * Fintype.card β] (∅, fun _ => ∅)) =
      r^[Fintype.card α + Fintype.card Ctx * Fintype.card β] (∅, fun _ => ∅) := by
  classical
  set N := Fintype.card α + Fintype.card Ctx * Fintype.card β
  let tot : Finset α × (Ctx → Finset β) → ℕ := fun X => X.1.card + ∑ v, (X.2 v).card
  have hle : ∀ X, tot X ≤ N := by
    intro X
    have h1 := Finset.card_le_univ X.1
    have h2 : ∑ v, (X.2 v).card ≤ Fintype.card Ctx * Fintype.card β := by
      calc ∑ v, (X.2 v).card ≤ ∑ _v : Ctx, Fintype.card β :=
            Finset.sum_le_sum (fun v _ => Finset.card_le_univ _)
        _ = _ := by simp
    show X.1.card + ∑ v, (X.2 v).card ≤ N
    omega
  have hlt : ∀ X, r X ≠ X → tot X < tot (r X) := by
    intro X hne
    obtain ⟨h1, h2⟩ := hinf X
    have hmono : ∑ v, (X.2 v).card ≤ ∑ v, ((r X).2 v).card :=
      Finset.sum_le_sum fun v _ => Finset.card_le_card (h2 v)
    show X.1.card + ∑ v, (X.2 v).card < (r X).1.card + ∑ v, ((r X).2 v).card
    by_cases hg : (r X).1 = X.1
    · have hne2 : (r X).2 ≠ X.2 := fun h' => hne (Prod.ext hg h')
      obtain ⟨v, hv⟩ : ∃ v, (r X).2 v ≠ X.2 v := by
        by_contra hall
        push Not at hall
        exact hne2 (funext hall)
      have : ∑ v, (X.2 v).card < ∑ v, ((r X).2 v).card := by
        apply Finset.sum_lt_sum
        · intro w _; exact Finset.card_le_card (h2 w)
        · exact ⟨v, Finset.mem_univ _, Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨h2 v, fun h => hv h.symm⟩)⟩
      rw [hg]; omega
    · have : X.1.card < (r X).1.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h1, fun h => hg h.symm⟩)
      omega
  have key : ∀ n, (∀ k < n, r (r^[k] (∅, fun _ => ∅)) ≠ r^[k] (∅, fun _ => ∅)) →
      n ≤ tot (r^[n] (∅, fun _ => ∅)) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 := hlt _ (h n (Nat.lt_succ_self n))
      rw [Function.iterate_succ_apply']
      omega
  have hex : ∃ k ≤ N, r (r^[k] (∅, fun _ => ∅)) = r^[k] (∅, fun _ => ∅) := by
    by_contra hno
    push Not at hno
    have := key (N + 1) (fun k hk => hno k (Nat.lt_succ_iff.1 hk))
    have := hle (r^[N + 1] (∅, fun _ => ∅))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstable : ∀ m, r^[k + m] (∅, fun _ => ∅) = r^[k] (∅, fun _ => ∅) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, hstable]
  exact hfix

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] (K : KSetup F Con Rol Ind Ctx)

theorem roundK_sub (X : XK F Con Rol Ind Ctx) :
    X.1 ⊆ (roundK K X).1 ∧ ∀ v, X.2 v ⊆ (roundK K X).2 v :=
  ⟨Finset.subset_union_left, fun v => (EqProc.roundE_sub X.2 v).trans Finset.subset_union_left⟩

/-- **Termination.** -/
theorem ksat_fixed [Fintype Ctx] : roundK K (ksat K) = ksat K :=
  iterate_fixed2 (roundK K) (roundK_sub K)

theorem runK_succ (n : ℕ) : runK K (n + 1) = roundK K (runK K n) :=
  Function.iterate_succ_apply' _ _ _

end Termination

/-! ## Closure of a fixed point -/

section Closure

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}
  {X : XK F Con Rol Ind Ctx}

theorem stepK_mem (hfix : roundK K X = X) {c : KC F Con Rol Ind} (h : StepK K X c) : c ∈ X.1 := by
  classical
  have : c ∈ (roundK K X).1 := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

theorem stepL_mem (hfix : roundK K X = X) {v : Ctx} {c : LCg F Con Rol} (h : StepL K X v c) :
    c ∈ X.2 v := by
  classical
  have : c ∈ (roundK K X).2 v :=
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rwa [hfix] at this

theorem roundE_fix (hfix : roundK K X = X) : EqProc.roundE K.P X.2 = X.2 := by
  funext v
  refine Finset.Subset.antisymm (fun c hc => ?_) (EqProc.roundE_sub X.2 v)
  have : c ∈ (roundK K X).2 v := Finset.mem_union_left _ hc
  rwa [hfix] at this

theorem subK_self {c : KC F Con Rol Ind} {S : Finset (KC F Con Rol Ind)} (h : c ∈ S) :
    SubsumedK c S := ⟨c, h, subset_rfl, subset_rfl⟩

theorem kclosed_of_fixed (hfix : roundK K X = X) : KClosedC K.tr K.lr X.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    exact subK_self (stepK_mem hfix (Or.inr (Or.inl ⟨c₀, h₀, c, h, s, t, u, hM₀, hM, hne, rfl⟩)))
  · intro c₀ h₀ c h s t u hM₀ hM
    exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inl ⟨c₀, h₀, c, h, s, t, u, hM₀, hM, rfl⟩))))
  · intro c h s t t' hM ht' hne
    exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, h, s, t, t', hM, ht', hne, rfl⟩)))))
  · intro c₀ h₀ c h s t x hM₀ hM hon
    exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c₀, h₀, c, h, s, t, x, hM₀, hM, hon, rfl⟩))))))

theorem khyp_of_fixed (hfix : roundK K X = X) : KHypClosed K.tr K.lr K.P.O X.1 := by
  intro o oc hoc σ prem hprem htr
  exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩)))))))

theorem gsuccK_of_max {KS : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind} (hc : c ∈ KS)
    {o : Ind} {k : F} {x : GA F Con Rol Ind} (hM : IsMaxKC K.tr K.lr c (true, .a x))
    (hO : OverF o k x) :
    gsuccK K KS o k = some (K.gstrat o k (gfactsK KS o k) (gtrigK K KS o k)) := by
  classical
  have hmem : downE x ∈ gtrigK K KS o k :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hO, rfl, c, hc, hM⟩
  unfold gsuccK; rw [if_pos ⟨_, hmem⟩]

theorem gsuccK_some {KS : Finset (KC F Con Rol Ind)} {o : Ind} {k : F} {v : Ctx}
    (h : gsuccK K KS o k = some v) : v = K.gstrat o k (gfactsK KS o k) (gtrigK K KS o k) := by
  unfold gsuccK at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem kforest_of_fixed (hfix : roundK K X = X) :
    KForestClosed K.tr K.lr (EqProc.stateE K.P X.2) (gsuccK K X.1) X.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc o k x hM hO
    have hs := gsuccK_of_max hc hM hO
    exact ⟨_, hs, EqProc.subsE_self (stepL_mem hfix (Or.inl ⟨c, hc, o, k, x, hM, hO, hs, rfl⟩))⟩
  · intro c hc o B hM k v hv
    exact EqProc.subsE_self (stepL_mem hfix (Or.inr ⟨c, hc, o, B, hM, k, hv, rfl⟩))
  · intro o k v hv c hc hI prem hprem _
    exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨o, k, v, hv, c, hc, hI, prem, hprem, rfl⟩))))))))
  · intro o k v hv a ha
    exact subK_self (stepK_mem hfix (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨o, k, v, hv, a, ha, rfl⟩)))))))))

end Closure

/-! ## Invariants of the run -/

section Inv

/-- A body literal of KM's ground state: an oriented equation. -/
def GoodN (tr : GT F Ind → ℕ) : KA F Con Rol Ind → Prop
  | .a x => GAOK x
  | .e s t => tr t < tr s

/-- A head literal: an atom with an individual end, or an oriented equation. -/
def GoodP (tr : GT F Ind → ℕ) : KA F Con Rol Ind → Prop
  | .a x => GAOK x
  | .e s t => tr t < tr s

def ClOK (tr : GT F Ind → ℕ) (c : KC F Con Rol Ind) : Prop :=
  (∀ y ∈ c.neg, GoodN tr y) ∧ ∀ y ∈ c.pos, GoodP tr y

/-- KM's ground clause shape (`KShape` without `noind` and `nobot`). -/
def KInv (tr : GT F Ind → ℕ) (KS : Finset (KC F Con Rol Ind)) : Prop := ∀ c ∈ KS, ClOK tr c

theorem ori_lt {tr : GT F Ind → ℕ} (hinj : Function.Injective tr) {t u : GT F Ind} (h : t ≠ u) :
    tr (EqFlat.ori tr t u).2 < tr (EqFlat.ori tr t u).1 := by
  unfold EqFlat.ori
  split_ifs with h'
  · exact h'
  · have : tr t ≠ tr u := fun e => h (hinj e)
    simp only; omega

theorem oriK_lt {tr : GT F Ind → ℕ} (hinj : Function.Injective tr) {t u a b : GT F Ind} (h : t ≠ u)
    (he : (oriK (Con := Con) (Rol := Rol) tr t u) = KA.e a b) : tr b < tr a := by
  simp only [oriK, KA.e.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ori_lt hinj h

theorem mem_pos_of_max {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    {c : KC F Con Rol Ind} {y : KA F Con Rol Ind} (h : IsMaxKC tr lr c (true, y)) : y ∈ c.pos := by
  have := h.1; simp [mlitsK] at this; exact this

theorem overF_ok {o : Ind} {k : F} {x : GA F Con Rol Ind} (h : OverF o k x) :
    EqGlobal.IsI (downE x) ∧ EqProc.NotSelf (downE x) := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · rcases u with a | ⟨k', o'⟩
    · exact h.elim
    · exact ⟨trivial, fun q t he => by
        simp only [downE, MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩
  · rcases u with a | ⟨k', o'⟩ <;> rcases v with b | ⟨k'', o''⟩
    · exact h.elim
    · exact ⟨trivial, fun q t he => by
        simp only [downE, MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩
    · exact ⟨trivial, fun q t he => by
        simp only [downE, MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩
    · exact h.elim

theorem upE_downE_over {o : Ind} {k : F} {x : GA F Con Rol Ind} (h : OverF o k x) :
    upE o k (downE x) = .a x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · rcases u with a | ⟨k', o'⟩
    · exact h.elim
    · obtain ⟨rfl, rfl⟩ := h; rfl
  · rcases u with a | ⟨k', o'⟩ <;> rcases v with b | ⟨k'', o''⟩
    · exact h.elim
    · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · exact h.elim

/-- Eq into an atom keeps an individual end: the rewritten term `s` is above
its replacement `t`, and individuals lie below Skolem terms. -/
theorem gaok_rwG {tr : GT F Ind → ℕ} (hlow : IndLow tr) {s t : GT F Ind} (hst : tr t < tr s)
    {x : GA F Con Rol Ind} (hx : GAOK x) : GAOK (rwG s t x) := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · have key : ∀ w : GT F Ind, (∃ a, w = .i a) → ∃ a, (if w = s then t else w) = .i a := by
      rintro w ⟨a, rfl⟩
      split_ifs with h
      · subst h
        rcases t with b | ⟨k, o⟩
        · exact ⟨b, rfl⟩
        · exact absurd hst (not_lt.2 (le_of_lt (hlow a k o)))
      · exact ⟨a, rfl⟩
    rcases u with a | ⟨k, o⟩ <;> rcases v with b | ⟨k', o'⟩
    · show GAOK (.r R (if GT.i a = s then t else .i a) (if GT.i b = s then t else .i b))
      obtain ⟨a', ha'⟩ := key (.i a) ⟨a, rfl⟩
      rw [ha']; trivial
    · show GAOK (.r R (if GT.i a = s then t else .i a) (if GT.f k' o' = s then t else .f k' o'))
      obtain ⟨a', ha'⟩ := key (.i a) ⟨a, rfl⟩
      rw [ha']; trivial
    · show GAOK (.r R (if GT.f k o = s then t else .f k o) (if GT.i b = s then t else .i b))
      obtain ⟨b', hb'⟩ := key (.i b) ⟨b, rfl⟩
      rw [hb']; split_ifs
      · rcases t with _ | _ <;> trivial
      · trivial
    · exact hx.elim

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}

theorem shInv_runK (hwf : K.WF) (n : ℕ) : EqProc.ShInv K.P (runK K n).2 := by
  classical
  induction n with
  | zero => intro v c hc; simp [runK] at hc
  | succ n ih =>
    intro v c hc
    rw [runK_succ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ih v c h
      · exact EqProc.csh_step hwf.P ih (Finset.mem_filter.1 h).2
    · rcases (Finset.mem_filter.1 h).2 with ⟨c', -, o, k, x, -, hO, hv, rfl⟩ |
        ⟨c', -, o, B, -, k, hv, rfl⟩
      · rw [gsuccK_some hv]
        exact EqProc.atOK_hyp (P := K.P) (hwf.gstratNotRoot _ _ _ _) (overF_ok hO).1 (overF_ok hO).2
      · rw [gsuccK_some hv]
        exact EqProc.atOK_hyp (P := K.P) (hwf.gstratNotRoot _ _ _ _) trivial (fun q t he => by
          simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP])

theorem iface_of_csh {v : Ctx} {c : LCg F Con Rol} (hc : EqProc.CSh K.P v c)
    (hI : ∀ a ∈ c.neg ∪ c.pos, EqGlobal.IsI a) : ∀ a ∈ c.neg ∪ c.pos, IfaceA a := by
  intro a ha
  refine ⟨hI a ha, ?_⟩
  rcases Finset.mem_union.1 ha with h | h
  · exact (hc.1 a h).1.2.2
  · exact (hc.2 a h).2.2

theorem goodP_ori {tr : GT F Ind → ℕ} (hinj : Function.Injective tr) {t u : GT F Ind} (h : t ≠ u) :
    GoodP (Con := Con) (Rol := Rol) tr (oriK tr t u) := ori_lt hinj h

theorem goodN_ori {tr : GT F Ind → ℕ} (hinj : Function.Injective tr) {t u : GT F Ind} (h : t ≠ u) :
    GoodN (Con := Con) (Rol := Rol) tr (oriK tr t u) := ori_lt hinj h

theorem kinv_step (hwf : K.WF) {X : XK F Con Rol Ind Ctx} (hX : KInv K.tr X.1)
    (hS : EqProc.ShInv K.P X.2) {c : KC F Con Rol Ind} (h : StepK K X c) : ClOK K.tr c := by
  classical
  have hinj := hwf.trInj
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · have hf := hwf.abox a ha
    refine ⟨fun y hy => by simp at hy, fun y hy => ?_⟩
    simp only [Finset.mem_singleton] at hy
    subst hy
    rcases a with ⟨B, u⟩ | ⟨R, u, w⟩
    · trivial
    · rcases u with _ | _ <;> rcases w with _ | _ <;> trivial
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).1 y h
      · exact (hX c₁ h₁).1 y h
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).2 y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact goodP_ori hinj (Ne.symm hut)
        · exact (hX c₁ h₁).2 y (Finset.mem_of_mem_erase h)
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).1 y h
      · split_ifs at h with hut
        · exact (hX c₁ h₁).1 y (Finset.mem_of_mem_erase h)
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact goodN_ori hinj (Ne.symm hut)
          · exact (hX c₁ h₁).1 y (Finset.mem_of_mem_erase h)
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).2 y (Finset.mem_of_mem_erase h)
      · exact (hX c₁ h₁).2 y h
  · refine ⟨fun y hy => ?_, fun y hy => (hX c₁ h₁).2 y (Finset.mem_of_mem_erase hy)⟩
    rcases Finset.mem_insert.1 hy with rfl | h
    · exact goodN_ori hinj (Ne.symm hne)
    · exact (hX c₁ h₁).1 y h
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).1 y h
      · exact (hX c₁ h₁).1 y h
    · rcases Finset.mem_union.1 hy with h | h
      · exact (hX c₀ h₀).2 y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · have hst : K.tr t < K.tr s := (hX c₀ h₀).2 _ (mem_pos_of_max hM₀)
          exact gaok_rwG hwf.low hst ((hX c₁ h₁).2 _ (mem_pos_of_max hM₁))
        · exact (hX c₁ h₁).2 y (Finset.mem_of_mem_erase h)
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact (hX _ (hprem a (List.mem_toFinset.1 ha)).1).1 y hya
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact goodN_ori hinj (by simpa using (List.mem_filter.1 hq).2)
    · rcases Finset.mem_union.1 hy with h | h
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
          exact (hX _ (hprem a (List.mem_toFinset.1 ha)).1).2 y (Finset.mem_of_mem_erase hya)
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
          exact gaok_instG o σ a
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact goodP_ori hinj (htr q hq)
  · have hIf := iface_of_csh (hS v c' hc') hI
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
      exact (hX _ (hprem a ha).1).1 y hya
    · rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact (hX _ (hprem a ha).1).2 y (Finset.mem_of_mem_erase hya)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨g, hg, hok⟩ := upE_ok o k (hIf a (Finset.mem_union_right _ ha))
        rw [hg]; exact hok
  · refine ⟨fun y hy => by simp at hy, fun y hy => ?_⟩
    simp only [Finset.mem_singleton] at hy
    subst hy
    obtain ⟨g, hg, hok⟩ := upE_ok o k (hwf.P.coreI v a ha)
    rw [hg]; exact hok
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> simp only [Finset.mem_singleton] at hy <;>
      subst hy <;> trivial

theorem kinv_runK (hwf : K.WF) (n : ℕ) : KInv K.tr (runK K n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runK] at hc
  | succ n ih =>
    intro c hc
    rw [runK_succ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · exact ih c h
    · exact kinv_step hwf ih (shInv_runK hwf n) (Finset.mem_filter.1 h).2

end Inv

/-! ## Soundness of the run -/

section Valid

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}

/-- The run's invariant: every ground clause is valid for the ontology and
the ABox, every clause of a successor context is valid for its core. -/
def VInv (K : KSetup F Con Rol Ind Ctx) (X : XK F Con Rol Ind Ctx) : Prop :=
  (∀ c ∈ X.1, ValidK K.P.O K.A c) ∧ ∀ v, ∀ c ∈ X.2 v, EqGlobal.ValidG K.P.O (K.P.core v) c

theorem mem_neg_of_max {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    {c : KC F Con Rol Ind} {y : KA F Con Rol Ind} (h : IsMaxKC tr lr c (false, y)) : y ∈ c.neg := by
  have := h.1; simp [mlitsK] at this; exact this

theorem kvalid_step (hwf : K.WF) {X : XK F Con Rol Ind Ctx} (hS : EqProc.ShInv K.P X.2)
    (hV : VInv K X) {c : KC F Con Rol Ind} (h : StepK K X c) : ValidK K.P.O K.A c := by
  classical
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · exact aboxK_valid ha
  · exact supPK_valid _ (hV.1 c₀ h₀) (hV.1 c₁ h₁) (mem_pos_of_max hM₀) (mem_pos_of_max hM₁)
  · exact supNK_valid _ (hV.1 c₀ h₀) (hV.1 c₁ h₁) (mem_pos_of_max hM₀)
  · exact factK_valid _ (hV.1 c₁ h₁) ht' hne
  · exact supRK_valid (hV.1 c₀ h₀) (hV.1 c₁ h₁) (mem_pos_of_max hM₁)
  · exact hypResK_valid _ hoc o σ prem (fun a ha => hV.1 _ (hprem a ha).1)
  · have hIf := iface_of_csh (hS v c' hc') hI
    exact predK_valid o k prem (hV.2 v c' hc') hIf (fun a ha => hwf.P.coreI v a ha)
      (fun a ha => hV.1 _ (hprem a ha).1)
  · have hv' := gsuccK_some hv
    subst hv'
    have := hwf.gstratCore o k _ _ ha
    obtain ⟨x, hO, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    rw [upE_downE_over hO]
    exact hV.1 _ hunit
  · intro D I ind _ hneg
    exact ⟨_, Finset.mem_singleton_self _, hneg _ (Finset.mem_singleton_self _)⟩

theorem vinv_runK (hwf : K.WF) (n : ℕ) : VInv K (runK K n) := by
  classical
  induction n with
  | zero => exact ⟨fun c hc => by simp [runK] at hc, fun v c hc => by simp [runK] at hc⟩
  | succ n ih =>
    refine ⟨fun c hc => ?_, fun v c hc => ?_⟩
    · rw [runK_succ] at hc
      rcases Finset.mem_union.1 hc with h | h
      · exact ih.1 c h
      · exact kvalid_step hwf (shInv_runK hwf n) ih (Finset.mem_filter.1 h).2
    · rw [runK_succ] at hc
      rcases Finset.mem_union.1 hc with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact ih.2 v c h
        · exact EqProc.valid_step hwf.P (shInv_runK hwf n) ih.2 (Finset.mem_filter.1 h).2
      · rcases (Finset.mem_filter.1 h).2 with ⟨-, -, -, -, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, -, rfl⟩
        · exact EqProc.hypC_valid _ _
        · exact EqProc.hypC_valid _ _

end Valid

/-! ## The end-to-end readout -/

section Readout

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {K : KSetup F Con Rol Ind Ctx}

theorem shapeF_of (hwf : K.WF) {S : Ctx → Finset (LCg F Con Rol)} (hS : EqProc.ShInv K.P S)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v)) :
    EqGlobal.ShapeF (EqProc.stateE K.P S) K.P.fr lrC := by
  refine ⟨hwf.P.frInj, hordC, fun v c hc q' t hm => ?_, fun v a ha => hwf.P.coreI v a ha,
    fun v c hc s t hm => ?_, fun v c hc q' t hm => ?_⟩
  · exact (((hS v c hc).1 _ hm).2 q' t rfl).1
  · rcases Finset.mem_union.1 hm with h | h
    · exact ((hS v c hc).1 _ h).1.2.1 s t rfl
    · exact ((hS v c hc).2 _ h).2.1 s t rfl
  · rcases Finset.mem_union.1 hm with h | h
    · exact ((hS v c hc).1 _ h).1.2.2 q' t rfl
    · exact ((hS v c hc).2 _ h).2.2 q' t rfl

theorem kshape_of (hX : KInv K.tr (ksat K).1)
    (hnoind : ∀ c ∈ (ksat K).1, ∀ o t, KA.e (.i o) t ∉ c.pos) (hb : PClause.bot ∉ (ksat K).1) :
    KShape K.tr (GroundEqNBody.noBody (ksat K).1) := by
  refine ⟨fun c hc x hx => ?_, fun c hc x hx => (GroundEqNBody.mem_noBody.1 hc).2 x hx,
    fun c hc s t hx => ?_, fun c hc => hnoind c (GroundEqNBody.noBody_sub _ hc),
    fun h => hb (GroundEqNBody.noBody_sub _ h)⟩
  all_goals replace hc := GroundEqNBody.noBody_sub _ hc
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hX c hc).1 _ h
    · exact (hX c hc).2 _ h
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hX c hc).1 _ h
    · exact (hX c hc).2 _ h

/-- **H5 end to end: KM's run with equality decides consistency.** For a
guarded ontology with equality meeting `IneqOK` and an ABox of facts between
individuals, with KM's ground order an `OrdOK` rank read through the
canonical encoding and the successor contexts' maximality compatible with
an `OrdOK` rank: if KM's saturated ground state merges no two individuals
(no head equation with an individual as larger side) and is local
(`KLocal`), the ontology and the ABox are consistent iff the saturated
ground state has no empty clause. -/
theorem km_eq_run_consistent_iff (hwf : K.WF) (hord : OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    (hloc : KLocal (ksat K).1) (hnoind : ∀ c ∈ (ksat K).1, ∀ o t, KA.e (.i o) t ∉ c.pos) :
    ConsistentK K.P.O K.A ↔ PClause.bot ∉ (ksat K).1 := by
  have hfix := ksat_fixed K
  have hS := shInv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hV := vinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hX := kinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  -- the ground state also holds the hypothesis clauses offered by successor
  -- contexts; the model is built on its body-free part
  have hbot : PClause.bot ∉ (ksat K).1 ↔ PClause.bot ∉ GroundEqNBody.noBody (ksat K).1 :=
    ⟨fun h h' => h (GroundEqNBody.noBody_sub _ h'),
      fun h h' => h (GroundEqNBody.mem_noBody.2 ⟨h', fun x hx => by simp [PClause.bot] at hx⟩)⟩
  rw [hbot]
  exact km_eq_consistent_iff (st := EqProc.stateE K.P (ksat K).2) (fr := K.P.fr) (lrC := lrC)
    (gsucc := gsuccK K (ksat K).1) hord hwf.low
    (GroundEqNBody.kclosedC_noBody (kclosed_of_fixed hfix))
    (GroundEqNBody.khyp_noBody (khyp_of_fixed hfix))
    (fun hb => kshape_of hX hnoind (hbot.2 hb))
    (fun c hc => hloc c (GroundEqNBody.noBody_sub _ hc))
    (GroundEqNBody.kforest_noBody (kforest_of_fixed hfix)) (shapeF_of hwf hS hordC)
    (EqProc.closedE_of_fixed hwf.P hc (roundE_fix hfix)) hwf.P.guarded hineq
    (fun c hc => hV.1 c (GroundEqNBody.noBody_sub _ hc))
    (fun a ha => ⟨hwf.abox a ha, GroundEqNBody.subsumed_noBody
      (subK_self (stepK_mem hfix (Or.inl ⟨a, ha, rfl⟩))) (fun x hx => by simp at hx)⟩)

end Readout

/-! ## Locality without role assertions -/

section Loc

/-- A ground atom of KM's run without role assertions: a concept atom, or a
role atom between `o` and some `f_k(o)`. -/
def LocA : GA F Con Rol Ind → Prop
  | .c _ _ => True
  | .r _ (.i o) (.f _ o') => o = o'
  | .r _ (.f _ o) (.i o') => o = o'
  | _ => False

/-- An equation between two Skolem terms of the same individual. -/
def LocE : GT F Ind → GT F Ind → Prop
  | .f _ o, .f _ o' => o = o'
  | _, _ => False

def LocK : KA F Con Rol Ind → Prop
  | .a x => LocA x
  | .e s t => LocE s t

def LInv (KS : Finset (KC F Con Rol Ind)) : Prop := ∀ c ∈ KS, ∀ y ∈ c.neg ∪ c.pos, LocK y

theorem locE_symm {s t : GT F Ind} (h : LocE s t) : LocE t s := by
  rcases s with _ | ⟨_, o⟩ <;> rcases t with _ | ⟨_, o'⟩ <;> simp_all [LocE]

theorem locE_trans {s t u : GT F Ind} (h₁ : LocE s t) (h₂ : LocE s u) : LocE t u := by
  rcases s with _ | ⟨_, o⟩ <;> rcases t with _ | ⟨_, o'⟩ <;> rcases u with _ | ⟨_, o''⟩ <;>
    simp_all [LocE]

theorem locK_oriK (tr : GT F Ind → ℕ) {t u : GT F Ind} (h : LocE t u) :
    LocK (Con := Con) (Rol := Rol) (oriK tr t u) := by
  simp only [oriK, LocK, EqFlat.ori]
  split_ifs
  · exact h
  · exact locE_symm h

theorem locE_of_f {k k' : F} {o : Ind} : LocE (GT.f k o : GT F Ind) (.f k' o) := rfl

theorem locA_rwG {s t : GT F Ind} (hst : LocE s t) {x : GA F Con Rol Ind} (hx : LocA x) :
    LocA (rwG s t x) := by
  rcases s with a | ⟨k, o⟩
  · exact hst.elim
  rcases t with b | ⟨k', o'⟩
  · exact hst.elim
  have ho : o = o' := hst
  subst ho
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · rcases u with a | ⟨k₁, o₁⟩ <;> rcases v with b | ⟨k₂, o₂⟩
    · exact hx.elim
    · show LocA (.r R (if GT.i a = GT.f k o then GT.f k' o else GT.i a)
        (if GT.f k₂ o₂ = GT.f k o then GT.f k' o else GT.f k₂ o₂))
      have h1 : (GT.i a : GT F Ind) ≠ GT.f k o := by simp
      rw [if_neg h1]
      split_ifs with h2
      · simp only [GT.f.injEq] at h2; obtain ⟨-, rfl⟩ := h2; exact hx
      · exact hx
    · show LocA (.r R (if GT.f k₁ o₁ = GT.f k o then GT.f k' o else GT.f k₁ o₁)
        (if GT.i b = GT.f k o then GT.f k' o else GT.i b))
      have h1 : (GT.i b : GT F Ind) ≠ GT.f k o := by simp
      rw [if_neg h1]
      split_ifs with h2
      · simp only [GT.f.injEq] at h2; obtain ⟨-, rfl⟩ := h2; exact hx
      · exact hx
    · exact hx.elim

theorem locK_upE (o : Ind) (k : F) {a : GroundEqForest.LA F Con Rol} (ha : IfaceA a) :
    LocK (upE (Ind := Ind) o k a) := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hI.elim
  · rcases t with _ | _ | j
    · cases q with
      | c B => trivial
      | o R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
      | i R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
    · cases q <;> simp [upE, LocK, LocA]
    · exact hI.elim

/-- A guarded neighbour variable at `o` denotes some `f_k(o)` when the body
atom guarding it is a local atom. -/
theorem guard_loc {o : Ind} {σ : ℕ → GT F Ind} {g : OA F Con Rol} {j : ℕ} (hg : g.guards j)
    (hl : LocA (instG o σ g)) : ∃ k, σ j = .f k o := by
  rcases g with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact hg.elim
  · exact hg.elim
  · rcases t with j' | k
    · have hj : j' = j := hg
      subst hj
      revert hl; show LocA (.r R (.i o) (σ j')) → _
      rcases σ j' with a | ⟨k, o'⟩
      · intro h; exact h.elim
      · intro h; have : o = o' := h; subst this; exact ⟨k, rfl⟩
    · exact hg.elim
  · rcases t with j' | k
    · have hj : j' = j := hg
      subst hj
      revert hl; show LocA (.r R (σ j') (.i o)) → _
      rcases σ j' with a | ⟨k, o'⟩
      · intro h; exact h.elim
      · intro h; have : o' = o := h; subst this; exact ⟨k, rfl⟩
    · exact hg.elim

theorem locA_instG {o : Ind} {σ : ℕ → GT F Ind} (a : OA F Con Rol)
    (h : ∀ j, a.term? = some (.z j) → ∃ k, σ j = .f k o) : LocA (instG o σ a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · trivial
  · rcases t with j | k <;> trivial
  · rcases t with j | k
    · obtain ⟨k, hk⟩ := h j rfl
      show LocA (.r R (.i o) (σ j)); rw [hk]; rfl
    · show LocA (.r R (.i o) (.f k o)); rfl
  · rcases t with j | k
    · obtain ⟨k, hk⟩ := h j rfl
      show LocA (.r R (σ j) (.i o)); rw [hk]; rfl
    · show LocA (.r R (.f k o) (.i o)); rfl

theorem instTG_loc {o : Ind} {σ : ℕ → GT F Ind} (t : OT F)
    (h : ∀ j, t = .z j → ∃ k, σ j = .f k o) : ∃ k, instTG o σ t = .f k o := by
  rcases t with j | k
  · exact h j rfl
  · exact ⟨k, rfl⟩

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}

theorem linv_step (hwf : K.WF) (hA : ∀ a ∈ K.A, ∃ B o, a = .c B (.i o))
    {X : XK F Con Rol Ind Ctx} (hX : LInv X.1) (hS : EqProc.ShInv K.P X.2)
    {c : KC F Con Rol Ind} (h : StepK K X c) : ∀ y ∈ c.neg ∪ c.pos, LocK y := by
  classical
  have hl : ∀ c ∈ X.1, ∀ y ∈ c.neg, LocK y := fun c hc y hy => hX c hc y (Finset.mem_union_left _ hy)
  have hr : ∀ c ∈ X.1, ∀ y ∈ c.pos, LocK y := fun c hc y hy => hX c hc y (Finset.mem_union_right _ hy)
  intro y hy
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · obtain ⟨B, o, rfl⟩ := hA a ha
    simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy; trivial
  · have hst : LocE s t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    have hsu : LocE s u := hr c₁ h₁ _ (mem_pos_of_max hM₁)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · exact hl c₁ h₁ y h
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact locK_oriK _ (locE_trans hst hsu)
        · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · have hst : LocE s t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    have hsu : LocE s u := hl c₁ h₁ _ (mem_neg_of_max hM₁)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · split_ifs at h with hut
        · exact hl c₁ h₁ y (Finset.mem_of_mem_erase h)
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact locK_oriK _ (locE_trans hst hsu)
          · exact hl c₁ h₁ y (Finset.mem_of_mem_erase h)
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · exact hr c₁ h₁ y h
  · have hst : LocE s t := hr c₁ h₁ _ (mem_pos_of_max hM₁)
    have hst' : LocE s t' := hr c₁ h₁ _ ht'
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact locK_oriK _ (locE_trans hst hst')
      · exact hl c₁ h₁ y h
    · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · have hst : LocE s t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · exact hl c₁ h₁ y h
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact locA_rwG hst (hr c₁ h₁ _ (mem_pos_of_max hM₁))
        · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · obtain ⟨-, hgh, hgq⟩ := hwf.P.guarded oc hoc
    have hσ : ∀ j, (∃ g ∈ oc.body, g.guards j) → ∃ k, σ j = .f k o := by
      rintro j ⟨g, hg, hgj⟩
      exact guard_loc hgj (hr _ (hprem g hg).1 _ (hprem g hg).2.1)
    have hq : ∀ p ∈ oc.heq ++ oc.hne, LocE (instTG o σ p.1) (instTG o σ p.2) := by
      intro p hp
      obtain ⟨k₁, h₁⟩ := instTG_loc (o := o) (σ := σ) p.1 (fun j hj => hσ j (hgq p hp j (Or.inl hj)))
      obtain ⟨k₂, h₂⟩ := instTG_loc (o := o) (σ := σ) p.2 (fun j hj => hσ j (hgq p hp j (Or.inr hj)))
      rw [h₁, h₂]; rfl
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact hl _ (hprem a (List.mem_toFinset.1 ha)).1 y hya
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact locK_oriK _ (hq q (List.mem_append_right _ (List.mem_filter.1 hq').1))
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
          exact hr _ (hprem a (List.mem_toFinset.1 ha)).1 y (Finset.mem_of_mem_erase hya)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
          exact locA_instG a (fun j hj => hσ j (hgh a (List.mem_append_right _ ha) j hj))
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact locK_oriK _ (hq q (List.mem_append_left _ hq'))
  · have hIf := iface_of_csh (hS v c' hc') hI
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
      exact hl _ (hprem a ha).1 y hya
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact hr _ (hprem a ha).1 y (Finset.mem_of_mem_erase hya)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact locK_upE o k (hIf a (Finset.mem_union_right _ ha))
  · simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy
    exact locK_upE o k (hwf.P.coreI v a ha)
  · simp only [Finset.union_self, Finset.mem_singleton] at hy
    subst hy; trivial

theorem linv_runK (hwf : K.WF) (hA : ∀ a ∈ K.A, ∃ B o, a = .c B (.i o)) (n : ℕ) :
    LInv (runK K n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runK] at hc
  | succ n ih =>
    intro c hc
    rw [runK_succ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · exact ih c h
    · exact linv_step hwf hA ih (shInv_runK hwf n) (Finset.mem_filter.1 h).2

theorem klocal_of_linv {KS : Finset (KC F Con Rol Ind)} (h : LInv KS) : KLocal KS := by
  intro c hc x hx
  have := h c hc _ hx
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · rcases u with a | ⟨k, o⟩ <;> rcases v with b | ⟨k', o'⟩
    · trivial
    · exact this
    · exact (this : o = b).symm
    · trivial

theorem noind_of_linv {KS : Finset (KC F Con Rol Ind)} (h : LInv KS) :
    ∀ c ∈ KS, ∀ o t, KA.e (.i o) t ∉ c.pos := fun c hc o t ht =>
  (h c hc _ (Finset.mem_union_right _ ht) : LocE (.i o) t)

variable [Fintype Ctx]

/-- **H5 end to end for ABoxes of concept assertions**: for a guarded
ontology with equality meeting `IneqOK` and an ABox of concept assertions on
individuals, the ontology and the ABox are consistent iff KM's saturated
ground state has no empty clause.  No hypothesis on the run: without role
assertions KM's ground state is local and never merges two individuals
(`linv_runK`). -/
theorem km_eq_run_conc_consistent_iff (hwf : K.WF) (hA : ∀ a ∈ K.A, ∃ B o, a = .c B (.i o))
    (hord : OrdOK K.tr K.lr) {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ}
    (hc : EqProc.Compat K.P lrC) (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v))
    (hineq : EqGlobal.IneqOK K.P.O) :
    ConsistentK K.P.O K.A ↔ PClause.bot ∉ (ksat K).1 :=
  km_eq_run_consistent_iff hwf hord hc hordC hineq (klocal_of_linv (linv_runK hwf hA _))
    (noind_of_linv (linv_runK hwf hA _))

end Loc

end ContextCalculus.CBAlg.GroundEqRun
