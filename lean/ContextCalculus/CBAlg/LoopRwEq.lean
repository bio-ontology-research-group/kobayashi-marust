import ContextCalculus.CBAlg.LoopRwOrd

/-!
# Eq into equations and Factor on the renamed KM state

`LoopRwOrd` gives the predicate field `supR` of `EqPred.Closed` for the
renamed KM state. This module gives the other three fields, for KM's Eq into
an equation or an inequation and KM's Factor (engine.rs `build_eq` with an
equation or inequation target, `factor_with_evidence`), transcribed as
closure modulo subsumption (`EqEClosed`): with `s ≈ t` maximal in `c₀` and
`s ≈ u` (resp. `s ≉ u`) maximal in `c`, the conclusion has `t ≈ u` (resp.
`t ≉ u`, dropped when `t = u`) in place of the target and the side literals
of both; Factor of `s ≈ t` (maximal) with `s ≈ t'` replaces `s ≈ t` by
`t ≉ t'`.

* `kmax_of_isMax`: a head (in)equation that is maximal for the rank in the
  renamed clause is maximal for KM's order (`kle`) in the clause, for ranks
  meeting `OrdOK` and ordering (in)equations with the same larger side by
  the smaller side (`EqSmall`, `EqSmallN`); bodies hold no equations.
* **`km_closed_eq`**: the renamed state of a KM state closed under
  `EqEClosed` meets the fields `supP`, `supN` and `fact` of `EqPred.Closed`.
* **`km_closed_rlr`**: with `LoopRwOrd.km_closed_supR_rlr`, the renamed
  state meets **every** field of `EqPred.Closed` for `EqRust`'s rank `rlr`.
-/

namespace ContextCalculus.CBAlg.LoopRwEq

open ContextCalculus.CBAlg LoopRw LoopRwOrd

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Inequations with the same larger side are ordered by the smaller side. -/
def EqSmallN (fr : F → ℕ) (lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ) : Prop :=
  ∀ s t u, EqGlobal.trk fr t < EqGlobal.trk fr u → lr (false, .e s t) < lr (false, .e s u)

section Closure

variable (tk : EqGlobal.LT F → ℕ) (rr : Rol → ℕ)

/-- Eq of `s ≈ t` into the equation `s ≈ u` (engine.rs `build_eq`). -/
def eqE (c₀ c : KC F Con Rol) (s t u : EqGlobal.LT F) : KC F Con Rol :=
  ⟨c₀.body ∪ c.body, c₀.head.erase (true, .e s t) ∪
    insert (true, .e (EqFlat.ori tk t u).1 (EqFlat.ori tk t u).2) (c.head.erase (true, .e s u))⟩

/-- Eq of `s ≈ t` into the inequation `s ≉ u`; `t ≉ t` is dropped. -/
def eqN (c₀ c : KC F Con Rol) (s t u : EqGlobal.LT F) : KC F Con Rol :=
  ⟨c₀.body ∪ c.body, c₀.head.erase (true, .e s t) ∪
    (if u = t then c.head.erase (false, .e s u) else
      insert (false, .e (EqFlat.ori tk t u).1 (EqFlat.ori tk t u).2) (c.head.erase (false, .e s u)))⟩

/-- Factor (engine.rs `factor_with_evidence`). -/
def facK (c : KC F Con Rol) (s t t' : EqGlobal.LT F) : KC F Con Rol :=
  ⟨c.body, insert (false, .e (EqFlat.ori tk t t').1 (EqFlat.ori tk t t').2) (c.head.erase (true, .e s t))⟩

/-- **KM's Eq into (in)equations and Factor, closed modulo subsumption.** -/
structure EqEClosed (S : Finset (KC F Con Rol)) : Prop where
  sp : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, KMax tk rr c₀.head (true, .e s t) →
    KMax tk rr c.head (true, .e s u) → u ≠ t → KSub (eqE tk c₀ c s t u) S
  sn : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, KMax tk rr c₀.head (true, .e s t) →
    KMax tk rr c.head (false, .e s u) → KSub (eqN tk c₀ c s t u) S
  fa : ∀ c ∈ S, ∀ s t t', KMax tk rr c.head (true, .e s t) → (true, .e s t') ∈ c.head → t' ≠ t →
    KSub (facK tk c s t t') S

end Closure

theorem mem_renC_pos {c : KC F Con Rol} {g : EqGlobal.GA F (Con ⊕ Rol) Rol} :
    g ∈ (renC c).pos ↔ ∃ k ∈ c.head, k.1 = true ∧ HyperSelfRun.ren k.2 = some g := by
  simp [renC, and_assoc]

theorem mem_renC_neg {c : KC F Con Rol} {g : EqGlobal.GA F (Con ⊕ Rol) Rol} :
    g ∈ (renC c).neg ↔ (∃ a ∈ c.body, HyperSelfRun.ren a = some g) ∨
      ∃ k ∈ c.head, k.1 = false ∧ HyperSelfRun.ren k.2 = some g := by
  simp [renC, and_assoc]

open Classical in
/-- A KM clause subsumed in the state, made of context atoms, with renaming
inside `X`: `X` is subsumed in the renamed state. -/
theorem sub_of_ksub {S : Finset (KC F Con Rol)} {d : KC F Con Rol} (hd : KSub d S) (hR : AllRen d)
    {X : EqGlobal.GC F (Con ⊕ Rol) Rol} (hn : (renC d).neg ⊆ X.neg) (hp : (renC d).pos ⊆ X.pos) :
    EqPred.Subsumed X (renS S) := by
  obtain ⟨e, he, hb, hh⟩ := hd
  have hRe : AllRen e := ⟨fun a ha => hR.1 a (hb ha), fun k hk => hR.2 k (hh hk)⟩
  refine ⟨renC e, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hRe⟩, rfl⟩, ?_, ?_⟩
  · intro g hg
    apply hn
    rcases mem_renC_neg.1 hg with ⟨a, ha, hga⟩ | ⟨k, hk, hk1, hgk⟩
    · exact mem_renC_neg.2 (Or.inl ⟨a, hb ha, hga⟩)
    · exact mem_renC_neg.2 (Or.inr ⟨k, hh hk, hk1, hgk⟩)
  · intro g hg
    apply hp
    obtain ⟨k, hk, hk1, hgk⟩ := mem_renC_pos.1 hg
    exact mem_renC_pos.2 ⟨k, hh hk, hk1, hgk⟩

/-- **Maximal (in)equations of the renamed clause are KM's.** -/
theorem kmax_of_isMax {fr : F → ℕ} (hfr : Function.Injective fr) (rr : Rol → ℕ)
    {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) (hsm : EqSmall fr lr) (hsn : EqSmallN fr lr)
    {c : KC F Con Rol} (hR : AllRen c) (hbe : ∀ a ∈ c.body, isP a = true)
    (hor : ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    {b : Bool} {s t : EqGlobal.LT F} (hM : EqPred.IsMax lr (renC c) (b, .e s t)) :
    KMax (EqGlobal.trk fr) rr c.head (b, .e s t) := by
  classical
  cases b
  swap
  · exact hcomp_of_ord hfr rr hord hsm hR hor heqx hM
  have tinj := EqGlobal.trk_inj hfr
  have hmem : (false, HyperSelfRun.EA.e s t) ∈ c.head := by
    rcases mem_renC_neg.1 (EqPred.mem_mlits.1 hM.1 |>.resolve_left (by simp)).2 with
      ⟨a, ha, hga⟩ | ⟨⟨b, a⟩, hk, hk1, hga⟩
    · have : a = .e s t := HyperSelfRun.ren_injective hga (by rfl)
      subst this; exact absurd (hbe _ ha) (by simp [isP])
    · simp only at hk1; subst hk1
      have : a = .e s t := HyperSelfRun.ren_injective hga (by rfl)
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
  suffices lr (false, .e s t) < lr (k.1, g) from absurd hlk (not_le.2 this)
  rcases k with ⟨b, (⟨B, u⟩ | ⟨R, s', t'⟩ | ⟨l', r'⟩)⟩
  · simp only [HyperSelfRun.ren, Option.some.injEq] at hg; subst hg
    simp only [kle] at hle
    exact hord.ep false b s t _ u hle
  · simp only [kle] at hle
    simp only [HyperSelfRun.ren] at hg
    by_cases h1 : s' = t'
    · rw [if_pos h1, Option.some.injEq] at hg; subst hg; subst h1
      exact hord.ep false b s t _ _ (by rcases hle with h | h <;> exact h)
    rw [if_neg h1] at hg
    by_cases h2 : s' = none
    · rw [if_pos h2, Option.some.injEq] at hg; subst hg; subst h2
      refine hord.ep false b s t _ _ ?_
      rcases hle with h | h
      · exact absurd h (by rw [show EqGlobal.trk fr (none : EqGlobal.LT F) = 1 from rfl]; omega)
      · exact h
    rw [if_neg h2] at hg
    by_cases h3 : t' = none
    · rw [if_pos h3, Option.some.injEq] at hg; subst hg; subst h3
      refine hord.ep false b s t _ _ ?_
      rcases hle with h | h
      · exact h
      · exact absurd h (by rw [show EqGlobal.trk fr (none : EqGlobal.LT F) = 1 from rfl]; omega)
    · rw [if_neg h3] at hg; exact absurd hg (by simp)
  · simp only [HyperSelfRun.ren, Option.some.injEq] at hg; subst hg
    have hterm := hord.flat.term
    simp only [EqPred.flr] at hterm
    cases b
    · simp only [kle, ↓reduceIte] at hle
      rcases hle with h | ⟨rfl, h⟩
      · exact hterm false false (s, t) (l', r') h
      · rcases lt_or_eq_of_le h with h | h
        · exact hsn s t r' h
        · exact absurd (by rw [tinj h]) hne
    · simp only [kle, Bool.false_eq_true, ↓reduceIte] at hle
      exact hterm false true (s, t) (l', r') hle

variable {fr : F → ℕ} {rr : Rol → ℕ}

/-- **Eq into (in)equations and Factor on the renamed state.** -/
theorem km_closed_eq (hfr : Function.Injective fr)
    {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) (hsm : EqSmall fr lr) (hsn : EqSmallN fr lr)
    {S : Finset (KC F Con Rol)} (hbe : ∀ c ∈ S, ∀ a ∈ c.body, isP a = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hE : EqEClosed (EqGlobal.trk fr) rr S) :
    (∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t u, EqPred.IsMax lr c₀ (true, .e s t) →
      EqPred.IsMax lr c (true, .e s u) → u ≠ t →
      EqPred.Subsumed (EqPred.supP (EqGlobal.trk fr) c₀ c s t u) (renS S)) ∧
    (∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t u, EqPred.IsMax lr c₀ (true, .e s t) →
      EqPred.IsMax lr c (false, .e s u) →
      EqPred.Subsumed (EqPred.supN (EqGlobal.trk fr) c₀ c s t u) (renS S)) ∧
    (∀ c ∈ renS S, ∀ s t t', EqPred.IsMax lr c (true, .e s t) → EqPred.MA.e s t' ∈ c.pos →
      t' ≠ t → EqPred.Subsumed (EqPred.fact (EqGlobal.trk fr) c s t t') (renS S)) := by
  classical
  have kmx := fun {c} (hc : c ∈ S) (hR : AllRen c) {b s t} hM =>
    kmax_of_isMax (b := b) (s := s) (t := t) hfr rr hord hsm hsn hR (hbe c hc) (hor c hc) (heqx c hc) hM
  have unren : ∀ {X}, X ∈ renS S → ∃ c ∈ S, AllRen c ∧ renC c = X := by
    intro X hX
    obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.1 hX
    exact ⟨c, (Finset.mem_filter.1 hcf).1, (Finset.mem_filter.1 hcf).2, rfl⟩
  -- a head literal of `c` other than `k₀` renames to something other than `ren k₀`
  have ne_of : ∀ {k k₀ : KL F Con Rol} {g},
      HyperSelfRun.ren k.2 = some g → HyperSelfRun.ren k₀.2 = some g → k.1 = k₀.1 → k = k₀ := by
    intro k k₀ g h h₀ h1
    rcases k with ⟨b, a⟩; rcases k₀ with ⟨b₀, a₀⟩
    simp only at h1; subst h1
    have := HyperSelfRun.ren_injective (a := a) (b := a₀) h h₀
    subst this; rfl
  have ren_e : ∀ a b : EqGlobal.LT F, HyperSelfRun.ren (F := F) (Con := Con) (Rol := Rol) (.e a b) =
      some (.e a b) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro X₀ hX₀ X hX s t u hM₀ hM hut
    obtain ⟨c₀, hc₀, hR₀, rfl⟩ := unren hX₀
    obtain ⟨c, hc, hR, rfl⟩ := unren hX
    have hd := hE.sp c₀ hc₀ c hc s t u (kmx hc₀ hR₀ hM₀) (kmx hc hR hM) hut
    refine sub_of_ksub hd ⟨?_, ?_⟩ ?_ ?_
    · intro a ha
      rcases Finset.mem_union.1 ha with h | h
      exacts [hR₀.1 a h, hR.1 a h]
    · intro k hk
      simp only [eqE, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with ⟨-, h⟩ | rfl | ⟨-, h⟩
      exacts [hR₀.2 k h, by simp [ren_e], hR.2 k h]
    · intro g hg
      rcases mem_renC_neg.1 hg with ⟨a, ha, hga⟩ | ⟨k, hk, hk1, hgk⟩
      · rcases Finset.mem_union.1 ha with h | h
        · exact Finset.mem_union.2 (Or.inl (mem_renC_neg.2 (Or.inl ⟨a, h, hga⟩)))
        · exact Finset.mem_union.2 (Or.inr (mem_renC_neg.2 (Or.inl ⟨a, h, hga⟩)))
      · simp only [eqE, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hk
        rcases hk with ⟨-, h⟩ | rfl | ⟨-, h⟩
        · exact Finset.mem_union.2 (Or.inl (mem_renC_neg.2 (Or.inr ⟨k, h, hk1, hgk⟩)))
        · simp at hk1
        · exact Finset.mem_union.2 (Or.inr (mem_renC_neg.2 (Or.inr ⟨k, h, hk1, hgk⟩)))
    · intro g hg
      obtain ⟨k, hk, hk1, hgk⟩ := mem_renC_pos.1 hg
      simp only [EqPred.supP, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      simp only [eqE, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with ⟨hne, h⟩ | rfl | ⟨hne, h⟩
      · refine Or.inl ⟨fun he => hne ?_, mem_renC_pos.2 ⟨k, h, hk1, hgk⟩⟩
        subst he; exact ne_of hgk (ren_e s t) hk1
      · simp only [ren_e, Option.some.injEq] at hgk; exact Or.inr (Or.inl hgk.symm)
      · refine Or.inr (Or.inr ⟨fun he => hne ?_, mem_renC_pos.2 ⟨k, h, hk1, hgk⟩⟩)
        subst he; exact ne_of hgk (ren_e s u) hk1
  · intro X₀ hX₀ X hX s t u hM₀ hM
    obtain ⟨c₀, hc₀, hR₀, rfl⟩ := unren hX₀
    obtain ⟨c, hc, hR, rfl⟩ := unren hX
    have hd := hE.sn c₀ hc₀ c hc s t u (kmx hc₀ hR₀ hM₀) (kmx hc hR hM)
    have hsub : ∀ k ∈ (eqN (EqGlobal.trk fr) c₀ c s t u).head,
        (k ∈ c₀.head ∧ k ≠ (true, .e s t)) ∨ (k ∈ c.head ∧ k ≠ (false, .e s u)) ∨
          (u ≠ t ∧ k = (false, .e (EqFlat.ori (EqGlobal.trk fr) t u).1
            (EqFlat.ori (EqGlobal.trk fr) t u).2)) := by
      intro k hk
      simp only [eqN, Finset.mem_union] at hk
      rcases hk with h | h
      · exact Or.inl ⟨(Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1⟩
      · split_ifs at h with hut
        · exact Or.inr (Or.inl ⟨(Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1⟩)
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact Or.inr (Or.inr ⟨hut, rfl⟩)
          · exact Or.inr (Or.inl ⟨(Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1⟩)
    refine sub_of_ksub hd ⟨?_, ?_⟩ ?_ ?_
    · intro a ha
      rcases Finset.mem_union.1 ha with h | h
      exacts [hR₀.1 a h, hR.1 a h]
    · intro k hk
      rcases hsub k hk with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
      exacts [hR₀.2 k h, hR.2 k h, by simp [ren_e]]
    · intro g hg
      simp only [EqPred.supN, Finset.mem_union]
      rcases mem_renC_neg.1 hg with ⟨a, ha, hga⟩ | ⟨k, hk, hk1, hgk⟩
      · rcases Finset.mem_union.1 ha with h | h
        · exact Or.inl (mem_renC_neg.2 (Or.inl ⟨a, h, hga⟩))
        · right
          have hm : g ∈ (renC c).neg := mem_renC_neg.2 (Or.inl ⟨a, h, hga⟩)
          have hgn : g ≠ .e s u := by
            rintro rfl
            have : a = .e s u := HyperSelfRun.ren_injective hga (ren_e s u)
            subst this; exact absurd (hbe c hc _ h) (by simp [isP])
          split_ifs
          · exact Finset.mem_erase.2 ⟨hgn, hm⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hgn, hm⟩)
      · rcases hsub k hk with ⟨h, -⟩ | ⟨h, hne⟩ | ⟨hut, rfl⟩
        · exact Or.inl (mem_renC_neg.2 (Or.inr ⟨k, h, hk1, hgk⟩))
        · right
          have hm : g ∈ (renC c).neg := mem_renC_neg.2 (Or.inr ⟨k, h, hk1, hgk⟩)
          have hgn : g ≠ .e s u := by
            rintro rfl; exact hne (ne_of hgk (ren_e s u) hk1)
          split_ifs
          · exact Finset.mem_erase.2 ⟨hgn, hm⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hgn, hm⟩)
        · right
          simp only [ren_e, Option.some.injEq] at hgk
          rw [if_neg hut]; exact Finset.mem_insert.2 (Or.inl hgk.symm)
    · intro g hg
      obtain ⟨k, hk, hk1, hgk⟩ := mem_renC_pos.1 hg
      simp only [EqPred.supN, Finset.mem_union, Finset.mem_erase]
      rcases hsub k hk with ⟨h, hne⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
      · refine Or.inl ⟨fun he => hne ?_, mem_renC_pos.2 ⟨k, h, hk1, hgk⟩⟩
        subst he; exact ne_of hgk (ren_e s t) hk1
      · exact Or.inr (mem_renC_pos.2 ⟨k, h, hk1, hgk⟩)
      · simp at hk1
  · intro X hX s t t' hM ht' htt
    obtain ⟨c, hc, hR, rfl⟩ := unren hX
    have ht'' : (true, HyperSelfRun.EA.e s t') ∈ c.head := by
      obtain ⟨k, hk, hk1, hgk⟩ := mem_renC_pos.1 ht'
      have := ne_of (k₀ := (true, .e s t')) hgk (ren_e s t') hk1
      subst this; exact hk
    have hd := hE.fa c hc s t t' (kmx hc hR hM) ht'' htt
    refine sub_of_ksub hd ⟨hR.1, ?_⟩ ?_ ?_
    · intro k hk
      simp only [facK, Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with rfl | ⟨-, h⟩
      exacts [by simp [ren_e], hR.2 k h]
    · intro g hg
      simp only [EqPred.fact, Finset.mem_insert]
      rcases mem_renC_neg.1 hg with ⟨a, ha, hga⟩ | ⟨k, hk, hk1, hgk⟩
      · exact Or.inr (mem_renC_neg.2 (Or.inl ⟨a, ha, hga⟩))
      · simp only [facK, Finset.mem_insert, Finset.mem_erase] at hk
        rcases hk with rfl | ⟨-, h⟩
        · simp only [ren_e, Option.some.injEq] at hgk; exact Or.inl hgk.symm
        · exact Or.inr (mem_renC_neg.2 (Or.inr ⟨k, h, hk1, hgk⟩))
    · intro g hg
      obtain ⟨k, hk, hk1, hgk⟩ := mem_renC_pos.1 hg
      simp only [EqPred.fact, Finset.mem_erase]
      simp only [facK, Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with rfl | ⟨hne, h⟩
      · simp at hk1
      · refine ⟨fun he => hne ?_, mem_renC_pos.2 ⟨k, h, hk1, hgk⟩⟩
        subst he; exact ne_of hgk (ren_e s t) hk1

section Rlr

variable [Fintype F] [Fintype Con] [Fintype Rol]

theorem rlr_eqSmallN (rid : Rol → ℕ) (B : Option (Con ⊕ Rol)) :
    EqSmallN (Con := Con) fr (EqRust.rlr fr rid B) := by
  intro s t u h
  simp only [EqRust.rlr_def, EqRust.lvl, EqRust.rem, Bool.false_eq_true, ↓reduceIte]
  omega

/-- **The renamed KM state is closed in the sense of `EqPred.Closed`** for
`EqRust`'s rank, when KM's state is closed under its Eq (into predicates,
equations and inequations) and Factor. -/
theorem km_closed_rlr (hfr : Function.Injective fr) (hrr : Function.Injective rr)
    {rid : Rol → ℕ} (hrid : Function.Injective rid) (B : Option (Con ⊕ Rol))
    {S : Finset (KC F Con Rol)} (hbe : ∀ c ∈ S, ∀ a ∈ c.body, isP a = true)
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hEq : EqClosed (EqGlobal.trk fr) rr S) (hE : EqEClosed (EqGlobal.trk fr) rr S) :
    EqPred.Closed (EqGlobal.trk fr) (EqRust.rlr fr rid B) (renS S) := by
  obtain ⟨h1, h2, h3⟩ := km_closed_eq hfr (EqRust.rlr_ordOK hfr hrid B) (rlr_eqSmall rid B)
    (rlr_eqSmallN rid B) hbe hor heqx hE
  exact ⟨h1, h2, h3, km_closed_supR_rlr hfr hrr hrid B hw hor heqx hEq⟩

end Rlr

end ContextCalculus.CBAlg.LoopRwEq
