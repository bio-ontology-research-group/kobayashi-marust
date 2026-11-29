import ContextCalculus.CBAlg.EqRust

/-!
# The engine's literal order with equality and a concept tie

`EqRust.engLt` has the concepts over one term mutually incomparable (the
default regime).  `engLtT fr rid ct` takes the tie between concepts over one
term as a Boolean function `ct`, as `Cert.kmOrdT` does without equality, so
that the Sequoia regime (`Cert.seqB`: internal definers by iri id above
named concepts) is a second instance; `ct = fun _ _ => false` gives `engLt`
(`engLtT_false`).

For every `B` below no concept (`∀ C, ct C B = false`, e.g. a named concept
under `seqB`) and for `B = none`, `rlrT B` is a literal rank that extends
`engLtT` (`rlrT_ext`), meets the order conditions of the completeness proof
(`rlrT_ordOK`) and puts `B(x)` below every other concept atom over `x`
(`rlrT_least`).  The concepts other than `B` are ranked by the number of
concepts below them (`crk`), which a strict partial order raises.
-/

set_option linter.unusedSectionVars false

namespace ContextCalculus.CBAlg.EqRustT

open ContextCalculus.PropRes ContextCalculus.CBAlg.EqPred ContextCalculus.CBAlg.EqGlobal
  ContextCalculus.CBAlg.EqProc ContextCalculus.CBAlg.EqRust

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section Order

variable (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

/-- Predicate atoms over one term, concepts compared by `ct`. -/
def ppLtT : PS Con Rol → PS Con Rol → EqGlobal.LT F → Prop
  | .c C, .c C', _ => ct C C' = true
  | .c _, _, _ => True
  | _, .c _, _ => False
  | q, q', u => EqRust.lex3 (EqRust.rkey fr rid q u) (EqRust.rkey fr rid q' u)

/-- Literals with the same larger term. -/
def sameLtT : Bool × GA F Con Rol → Bool × GA F Con Rol → Prop
  | (b, .e _ t), (b', .e _ t') => (b = b' ∧ trk fr t < trk fr t') ∨ (b = true ∧ b' = false)
  | (_, .e _ _), (_, .p _ _) => True
  | (_, .p _ _), (_, .e _ _) => False
  | (_, .p q u), (_, .p q' _) => u ≠ some .y ∧ ppLtT fr rid ct q q' u

/-- The engine's strict literal order with the concept tie `ct`. -/
def engLtT (l l' : Bool × GA F Con Rol) : Prop :=
  lvl fr l.2 < lvl fr l'.2 ∨ (lvl fr l.2 = lvl fr l'.2 ∧ sameLtT fr rid ct l l')

theorem engLtT_false (l l' : Bool × GA F Con Rol) :
    engLtT fr rid (fun _ _ => false) l l' ↔ engLt fr rid l l' := by
  unfold engLtT engLt
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩ <;> rcases l' with ⟨b', ⟨s', t'⟩ | ⟨q', u'⟩⟩ <;>
    simp only [sameLtT, sameLt]
  cases q <;> cases q' <;> simp [ppLtT, ppLt]

end Order

/-! ## The rank -/

section Rank

variable [Fintype F] [Fintype Con] [Fintype Rol] (fr : F → ℕ) (rid : Rol → ℕ) (ct : Con → Con → Bool)

/-- The number of concepts below `C`. -/
def cnt (C : Con) : ℕ := (Finset.univ.filter (fun D => ct D C = true)).card

/-- The concept rank: by `cnt`, ties by an enumeration of `Con`. -/
noncomputable def crk (C : Con) : ℕ := Fintype.card Con * cnt ct C + (Fintype.equivFin Con C : ℕ)

/-- A bound on the concept slots. -/
def cK (C : Type) [Fintype C] : ℕ := Fintype.card C * Fintype.card C + Fintype.card C + 1

theorem crk_lt (C : Con) : crk ct C < cK Con := by
  have h1 : cnt ct C ≤ Fintype.card Con := Finset.card_le_univ _
  have h2 := (Fintype.equivFin Con C).isLt
  have h3 : Fintype.card Con * cnt ct C ≤ Fintype.card Con * Fintype.card Con :=
    Nat.mul_le_mul_left _ h1
  unfold crk cK; omega

theorem crk_inj {C C' : Con} (h : crk ct C = crk ct C') : C = C' := by
  unfold crk at h
  obtain ⟨-, h2⟩ := lexW_inj (Fintype.equivFin Con C).isLt (Fintype.equivFin Con C').isLt h
  exact (Fintype.equivFin Con).injective (Fin.ext h2)

variable {ct}

theorem cnt_lt (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) {C C' : Con}
    (h : ct C C' = true) : cnt ct C < cnt ct C' := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C, by simp [h], by simp [hirr C]⟩
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
    exact htr D C C' hD h

theorem crk_mono (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) {C C' : Con}
    (h : ct C C' = true) : crk ct C < crk ct C' := by
  unfold crk
  exact lexW (Fintype.equivFin Con C).isLt (cnt_lt hirr htr h)

variable (ct)

/-- Slots of the predicate atoms over one term: `B` first, the other
concepts by `crk`, then the roles in calc.rs key order. -/
noncomputable def slotT (B : Option Con) : PS Con Rol → EqGlobal.LT F → ℕ
  | .c C, _ => if some C = B then 0 else 1 + crk ct C
  | .o R, u => cK Con + 1 + (if u = none then 2 * rid R else rid R)
  | .i R, u => cK Con + 1 + (if u = none then 2 * rid R + 1 else rB rid + rid R)

/-- The width of one term's block. -/
def tWT (C : Type) [Fintype C] : ℕ := 2 * tM fr + (cK C + 1 + 2 * rB rid)

noncomputable def remT (B : Option Con) : Bool × GA F Con Rol → ℕ
  | (b, .e _ t) => (if b then 0 else tM fr) + trk fr t
  | (_, .p q u) => 2 * tM fr + slotT rid ct B q u

/-- The rank: term-major, then the position in the block. -/
noncomputable def rlrT (B : Option Con) (l : Bool × GA F Con Rol) : ℕ :=
  tWT fr rid Con * lvl fr l.2 + remT fr rid ct B l

theorem slotT_lt (B : Option Con) (q : PS Con Rol) (u : EqGlobal.LT F) :
    slotT rid ct B q u < cK Con + 1 + 2 * rB rid := by
  cases q with
  | c C =>
    have := crk_lt ct C
    simp only [slotT]; split_ifs <;> omega
  | o R =>
    have := rid_lt_rB rid R
    simp only [slotT]; split_ifs <;> omega
  | i R =>
    have := rid_lt_rB rid R
    simp only [slotT]; split_ifs <;> omega

theorem remT_lt (B : Option Con) (l : Bool × GA F Con Rol) : remT fr rid ct B l < tWT fr rid Con := by
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩
  · have := trk_lt_tM fr t
    simp only [remT, tWT]; split_ifs <;> omega
  · have := slotT_lt rid ct B q u
    simp only [remT, tWT]; omega

variable {fr rid ct}

theorem slotT_inj (hrid : Function.Injective rid) (B : Option Con) {q q' : PS Con Rol}
    {u : EqGlobal.LT F} (h : slotT rid ct B q u = slotT rid ct B q' u) : q = q' := by
  have hc := fun C => crk_lt ct C
  cases q with
  | c C =>
    cases q' with
    | c C' =>
      simp only [slotT] at h
      split_ifs at h with h1 h2 h2
      · rw [← h2] at h1; exact congrArg _ (Option.some.inj h1)
      · omega
      · omega
      · exact congrArg _ (crk_inj ct (by omega))
    | o R => have := hc C; simp only [slotT] at h; split_ifs at h <;> omega
    | i R => have := hc C; simp only [slotT] at h; split_ifs at h <;> omega
  | o R =>
    cases q' with
    | c C => have := hc C; simp only [slotT] at h; split_ifs at h <;> omega
    | o R' =>
      simp only [slotT] at h; split_ifs at h <;> exact congrArg _ (hrid (by omega))
    | i R' =>
      have := rid_lt_rB rid R; simp only [slotT] at h; split_ifs at h <;> omega
  | i R =>
    cases q' with
    | c C => have := hc C; simp only [slotT] at h; split_ifs at h <;> omega
    | o R' =>
      have := rid_lt_rB rid R'; simp only [slotT] at h; split_ifs at h <;> omega
    | i R' =>
      simp only [slotT] at h; split_ifs at h <;> exact congrArg _ (hrid (by omega))

theorem rlrT_def (B : Option Con) (l : Bool × GA F Con Rol) :
    rlrT fr rid ct B l = tWT fr rid Con * lvl fr l.2 + remT fr rid ct B l := rfl

/-- `B` is below no concept (or absent). -/
def BMin (ct : Con → Con → Bool) (B : Option Con) : Prop := ∀ C D, B = some D → ct C D = false

theorem bmin_none : BMin ct none := by intro _ _ h; cases h

/-- **The rank extends the engine's order.** -/
theorem rlrT_ext (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    {B : Option Con} (hB : BMin ct B) {l l' : Bool × GA F Con Rol}
    (h : engLtT fr rid ct l l') : rlrT fr rid ct B l < rlrT fr rid ct B l' := by
  rw [rlrT_def, rlrT_def, lexW_iff (remT_lt fr rid ct B l) (remT_lt fr rid ct B l')]
  rcases h with h | ⟨hl, h⟩
  · exact Or.inl h
  refine Or.inr ⟨hl, ?_⟩
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩ <;> rcases l' with ⟨b', ⟨s', t'⟩ | ⟨q', u'⟩⟩
  · have := trk_lt_tM fr t; have := trk_lt_tM fr t'
    simp only [sameLtT] at h
    simp only [remT]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · split_ifs <;> omega
    · simp only [if_true, Bool.false_eq_true, if_false]; omega
  · have := trk_lt_tM fr t
    simp only [remT]; split_ifs <;> omega
  · simp [sameLtT] at h
  · have huu : u = u' := trk_inj hfr (by simpa [lvl] using hl)
    subst huu
    obtain ⟨hy, h⟩ := h
    simp only [remT]
    suffices slotT rid ct B q u < slotT rid ct B q' u by omega
    have hc := fun C => crk_lt ct C
    have h1 := trk_pos (fr := fr) hy
    cases q with
    | c C =>
      cases q' with
      | c C' =>
        simp only [ppLtT] at h
        simp only [slotT]
        split_ifs with h1 h2 h2
        · rw [← h2] at h1
          have := Option.some.inj h1; subst this
          rw [hirr C] at h; exact absurd h (by simp)
        · omega
        · rw [hB C C' h2.symm] at h; exact absurd h (by simp)
        · have := crk_mono hirr htr h; omega
      | o R => have := hc C; simp only [slotT]; split_ifs <;> omega
      | i R => have := hc C; simp only [slotT]; split_ifs <;> omega
    | o R =>
      cases q' with
      | c C => exact absurd h (by simp [ppLtT])
      | o R' =>
        simp only [ppLtT, EqRust.lex3, EqRust.rkey] at h
        simp only [slotT]; split_ifs <;> omega
      | i R' =>
        simp only [ppLtT, EqRust.lex3, EqRust.rkey] at h
        have := rid_lt_rB rid R
        by_cases hu : u = none
        · subst hu; simp only [trk] at h; simp only [slotT, if_true]; omega
        · have : trk fr u ≠ 1 := fun e => hu (trk_one.1 e)
          simp only [slotT, if_neg hu]; omega
    | i R =>
      cases q' with
      | c C => exact absurd h (by simp [ppLtT])
      | o R' =>
        simp only [ppLtT, EqRust.lex3, EqRust.rkey] at h
        by_cases hu : u = none
        · subst hu; simp only [trk] at h; simp only [slotT, if_true]; omega
        · have : trk fr u ≠ 1 := fun e => hu (trk_one.1 e)
          exfalso; omega
      | i R' =>
        simp only [ppLtT, EqRust.lex3, EqRust.rkey] at h
        simp only [slotT]; split_ifs <;> omega

theorem engLtT_irrefl (hfr : Function.Injective fr) (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (l : Bool × GA F Con Rol) :
    ¬ engLtT fr rid ct l l := fun h => lt_irrefl _ (rlrT_ext hfr hirr htr bmin_none h)

/-- **The rank meets the order conditions of the completeness proof.** -/
theorem rlrT_ordOK (hfr : Function.Injective fr) (hrid : Function.Injective rid) (B : Option Con) :
    OrdOK (trk fr) (rlrT fr rid ct B) := by
  have hW := fun l => remT_lt (F := F) (Con := Con) fr rid ct B l
  refine ⟨⟨trk_inj hfr, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, s, t⟩ ⟨b', s', t'⟩ h
    simp only [flr, rlrT_def] at h
    obtain ⟨h1, h2⟩ := lexW_inj (hW _) (hW _) h
    simp only [lvl] at h1
    have hs := trk_inj hfr h1
    have := trk_lt_tM fr t; have := trk_lt_tM fr t'
    simp only [remT] at h2
    have hb : b = b' := by cases b <;> cases b' <;> simp at h2 ⊢ <;> omega
    subst hb hs
    have ht : trk fr t = trk fr t' := by cases b <;> simp at h2 <;> omega
    rw [trk_inj hfr ht]
  · rintro σ τ ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [flr, rlrT_def]
    exact lexW (hW _) (by simpa [lvl] using h)
  · intro s t u
    simp only [flr, rlrT_def, lvl]
    rw [lexW_iff (hW _) (hW _)]
    have := trk_lt_tM fr t
    exact Or.inr ⟨rfl, by simp [remT]; omega⟩
  · intro b b' q q' u u' h
    simp only [rlrT_def] at h
    obtain ⟨h1, h2⟩ := lexW_inj (hW _) (hW _) h
    simp only [lvl] at h1
    have hu := trk_inj hfr h1
    subst hu
    have h3 : slotT rid ct B q u = slotT rid ct B q' u := by
      have e1 : remT fr rid ct B (b, .p q u) = 2 * tM fr + slotT rid ct B q u := rfl
      have e2 : remT fr rid ct B (b', .p q' u) = 2 * tM fr + slotT rid ct B q' u := rfl
      rw [e1, e2] at h2; omega
    exact ⟨slotT_inj hrid B (u := u) h3, rfl⟩
  · intro b b' a c q u h
    simp only [rlrT_def, lvl]
    rw [lexW_iff (hW _) (hW _)]
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · have := trk_lt_tM fr c
      exact Or.inr ⟨h, by simp only [remT]; split_ifs <;> omega⟩
  · intro b b' a c q u h
    simp only [rlrT_def, lvl]
    exact lexW (hW _) h
  · intro b b' q q' u u' h
    simp only [rlrT_def, lvl]
    exact lexW (hW _) h

/-- **`B(x)` is least among the concept atoms over `x`.** -/
theorem rlrT_least (B : Con) (C : Con) (hC : C ≠ B) (b b' : Bool) :
    rlrT fr rid ct (some B) (b, .p (.c B) none) < rlrT fr rid ct (some B) (b', .p (.c C) none) := by
  simp only [rlrT_def, lvl, remT, slotT, Option.some.injEq, if_neg hC, ↓reduceIte]
  omega

end Rank

end ContextCalculus.CBAlg.EqRustT
