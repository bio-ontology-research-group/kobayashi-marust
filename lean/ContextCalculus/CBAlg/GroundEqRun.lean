import ContextCalculus.CBAlg.GroundEqSound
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
  noRoot : ∀ v, ¬ K.P.isRoot v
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
  (∃ o k v, gsuccK K X.1 o k = some v ∧ ∃ a ∈ K.P.core v, c = ⟨∅, {upE o k a}⟩)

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
      ⟨o, k, v, hv, a, ha, rfl⟩))))))))

end Closure

end ContextCalculus.CBAlg.GroundEqRun
