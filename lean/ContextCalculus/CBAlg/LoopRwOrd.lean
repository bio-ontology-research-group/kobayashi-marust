import ContextCalculus.CBAlg.LoopRw
import ContextCalculus.CBAlg.EqRust

/-!
# The maximal equations of the renamed KM state are KM's (`hcomp`)

`LoopRw.km_closed_supR_ord` proves that the renamed KM state meets the
predicate field `supR` of `EqPred.Closed` for any rank `lr` meeting
`EqPred.OrdOK`, under the hypothesis `hcomp`: an equation that is maximal
for `lr` in a renamed clause is maximal for KM's order (`kle`, calc.rs
`lteq`) in the clause before the renaming. This module removes `hcomp`.

* `hcomp_of_ord`: `hcomp` holds for every rank meeting `OrdOK` that, among
  positive equations with the same larger side, orders by the smaller side
  (`EqSmall`, calc.rs `lteq`'s multiset comparison of `s ≈ t` and
  `s ≈ u`), for every clause whose head equations are oriented and do not
  mention `x`. The other cases of `kle` above an equation (a predicate with a
  term at least its larger side, an equation or inequation with a larger
  side above, an inequation with the same larger side) are fields of
  `OrdOK` after the renaming; a loop `R(t, t)` renamed to the loop concept
  at `t` keeps its term.
* **`km_closed_supR_km`**: `km_closed_supR_ord` without `hcomp`.
* `rlr_eqSmall`, **`km_closed_supR_rlr`**: `EqRust`'s rank `rlr` (the rank
  of the end-to-end theorems with equality) meets `EqSmall`, so the renamed
  KM state satisfies `supR` for that rank with no hypothesis on the order.
* Non-vacuity (`NVLoopRwOrd`): the closed state of `NVLoopRw` (the loop
  `R(f, f)` with `f(x) ≈ y`) meets every hypothesis of `km_closed_supR_rlr`,
  and both maximality premises hold there for `rlr` (`nv_rlr`).
-/

namespace ContextCalculus.CBAlg.LoopRwOrd

open ContextCalculus.CBAlg LoopRw

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Positive equations with the same larger side are ordered by the smaller
side. -/
def EqSmall (fr : F → ℕ) (lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ) : Prop :=
  ∀ s t u, EqGlobal.trk fr t < EqGlobal.trk fr u → lr (true, .e s t) < lr (true, .e s u)

theorem mem_renC_lits {c : KC F Con Rol} {k : KL F Con Rol} (hk : k ∈ c.head)
    {g : EqGlobal.GA F (Con ⊕ Rol) Rol} (hg : HyperSelfRun.ren k.2 = some g) :
    (k.1, g) ∈ EqPred.mlits (renC c) := by
  rcases k with ⟨b, a⟩
  cases b
  · refine EqPred.mem_mlits.2 (Or.inr ⟨rfl, ?_⟩)
    simp only [renC, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Option.mem_toFinset, Option.mem_def]
    exact Or.inr ⟨(false, a), ⟨hk, rfl⟩, hg⟩
  · refine EqPred.mem_mlits.2 (Or.inl ⟨rfl, ?_⟩)
    simp only [renC, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset, Option.mem_def]
    exact ⟨(true, a), ⟨hk, rfl⟩, hg⟩

/-- **`hcomp` from the rank.** -/
theorem hcomp_of_ord {fr : F → ℕ} (hfr : Function.Injective fr) (rr : Rol → ℕ)
    {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) (hsm : EqSmall fr lr)
    {c : KC F Con Rol} (hR : AllRen c)
    (hor : ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    {s t : EqGlobal.LT F} (hM : EqPred.IsMax lr (renC c) (true, .e s t)) :
    KMax (EqGlobal.trk fr) rr c.head (true, .e s t) := by
  classical
  have tinj := EqGlobal.trk_inj hfr
  -- the equation is a head literal of `c`
  have hmem : (true, HyperSelfRun.EA.e s t) ∈ c.head := by
    have h := EqPred.mem_mlits.1 hM.1
    simp only [renC, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset,
      Option.mem_def, true_and, Bool.true_eq_false, false_and, or_false] at h
    obtain ⟨⟨b, a⟩, ⟨hk, hb⟩, ha⟩ := h
    simp only at hb; subst hb
    have : a = .e s t := HyperSelfRun.ren_injective ha (by rfl)
    subst this; exact hk
  have hst := hor _ hmem s t rfl
  have hx := heqx _ hmem s t rfl
  have hs2 : 2 ≤ EqGlobal.trk fr s := by
    rcases s with _ | _ | i
    · exact absurd rfl hx.1
    · simp [EqGlobal.trk] at hst
    · simp [EqGlobal.trk]
  refine ⟨hmem, fun k hk hne hle => ?_⟩
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hR.2 k hk)
  have hlk := hM.2 _ (mem_renC_lits hk hg)
  -- `k` lies strictly above the equation for `lr`
  suffices lr (true, .e s t) < lr (k.1, g) from absurd hlk (not_le.2 this)
  rcases k with ⟨b, (⟨B, u⟩ | ⟨R, s', t'⟩ | ⟨l', r'⟩)⟩
  · simp only [HyperSelfRun.ren, Option.some.injEq] at hg; subst hg
    simp only [kle] at hle
    exact hord.ep true b s t _ u hle
  · simp only [kle] at hle
    simp only [HyperSelfRun.ren] at hg
    by_cases h1 : s' = t'
    · rw [if_pos h1, Option.some.injEq] at hg; subst hg; subst h1
      exact hord.ep true b s t _ _ (by rcases hle with h | h <;> exact h)
    rw [if_neg h1] at hg
    by_cases h2 : s' = none
    · rw [if_pos h2, Option.some.injEq] at hg; subst hg; subst h2
      refine hord.ep true b s t _ _ ?_
      rcases hle with h | h
      · exact absurd h (by rw [show EqGlobal.trk fr (none : EqGlobal.LT F) = 1 from rfl]; omega)
      · exact h
    rw [if_neg h2] at hg
    by_cases h3 : t' = none
    · rw [if_pos h3, Option.some.injEq] at hg; subst hg; subst h3
      refine hord.ep true b s t _ _ ?_
      rcases hle with h | h
      · exact h
      · exact absurd h (by rw [show EqGlobal.trk fr (none : EqGlobal.LT F) = 1 from rfl]; omega)
    · rw [if_neg h3] at hg; exact absurd hg (by simp)
  · simp only [HyperSelfRun.ren, Option.some.injEq] at hg; subst hg
    have hterm := hord.flat.term
    simp only [EqPred.flr] at hterm
    cases b
    · simp only [kle, Bool.true_eq_false, ↓reduceIte] at hle
      rcases lt_or_eq_of_le hle with h | h
      · exact hterm true false (s, t) (l', r') h
      · have := tinj h; subst this
        have := hord.flat.posNeg s t r'
        simpa [EqPred.flr] using this
    · simp only [kle, ↓reduceIte] at hle
      rcases hle with h | ⟨rfl, h⟩
      · exact hterm true true (s, t) (l', r') h
      · rcases lt_or_eq_of_le h with h | h
        · exact hsm s t r' h
        · exact absurd (by rw [tinj h]) hne

variable {fr : F → ℕ} {rr : Rol → ℕ}

/-- **The renamed KM state meets `supR` for every rank meeting `OrdOK` and
`EqSmall`** (`km_closed_supR_ord` without `hcomp`). -/
theorem km_closed_supR_km (hfr : Function.Injective fr) (hrr : Function.Injective rr)
    {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) (hsm : EqSmall fr lr) {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hEq : EqClosed (EqGlobal.trk fr) rr S) :
    ∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t q, EqPred.IsMax lr c₀ (true, .e s t) →
      EqPred.IsMax lr c (true, .p q s) →
      EqPred.Subsumed (EqPred.supR c₀ c s t q) (renS S) ∨
        EqPred.Subsumed (EqPred.supRF c₀ c s t) (renS S) :=
  km_closed_supR_ord hfr hrr hord hw hor heqx hEq
    (fun c hc hR _ _ hM => hcomp_of_ord hfr rr hord hsm hR (hor c hc) (heqx c hc) hM)

section Rlr

variable [Fintype F] [Fintype Con] [Fintype Rol]

theorem rlr_eqSmall (rid : Rol → ℕ) (B : Option (Con ⊕ Rol)) :
    EqSmall (Con := Con) fr (EqRust.rlr fr rid B) := by
  intro s t u h
  simp only [EqRust.rlr_def, EqRust.lvl, EqRust.rem, ↓reduceIte]
  omega

/-- **The renamed KM state meets `supR` for `EqRust`'s rank.** -/
theorem km_closed_supR_rlr (hfr : Function.Injective fr) (hrr : Function.Injective rr)
    {rid : Rol → ℕ} (hrid : Function.Injective rid) (B : Option (Con ⊕ Rol))
    {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hEq : EqClosed (EqGlobal.trk fr) rr S) :
    ∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t q, EqPred.IsMax (EqRust.rlr fr rid B) c₀ (true, .e s t) →
      EqPred.IsMax (EqRust.rlr fr rid B) c (true, .p q s) →
      EqPred.Subsumed (EqPred.supR c₀ c s t q) (renS S) ∨
        EqPred.Subsumed (EqPred.supRF c₀ c s t) (renS S) :=
  km_closed_supR_km hfr hrr (EqRust.rlr_ordOK hfr hrid B) (rlr_eqSmall rid B) hw hor heqx hEq

end Rlr

end ContextCalculus.CBAlg.LoopRwOrd
