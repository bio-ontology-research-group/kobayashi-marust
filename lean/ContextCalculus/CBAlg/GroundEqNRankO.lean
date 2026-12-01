import ContextCalculus.CBAlg.GroundEqNRank
import ContextCalculus.CBAlg.GroundEqNOwner

/-!
# H5 (d): the realisable order over the owner-major term rank

`glrO` is `GroundEqNRank.glrS` with the owner-major term rank
`GroundEqNOwner.gtrO` (KM's composite term ids after the forty-fourth
session) in place of the function-major `gtrN`: **`glrO_ord`**
(`EqPred.OrdOK`), **`glrO_sym`** (`GroundEqNK.SymMono`), with
`gtrO_low` (`IndLow`) and `gtrO_owner` (`OwnerMajor`) all the order
conditions of `km_model_n` and `owner_rep` hold for one order.
-/

namespace ContextCalculus.CBAlg.GroundEqNRankO

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred GroundEq EqRust GroundEqRoute
  GroundEqNK GroundEqNRank GroundEqNOwner

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

theorem gtrO_lt (t : GT F Ind) : gtrO t < MN F Ind := by
  have hI : ∀ o : Ind, (Fintype.equivFin Ind o).val < Fintype.card Ind := fun o =>
    (Fintype.equivFin Ind o).isLt
  cases t with
  | i o => have := hI o; simp only [gtrO, MN]; rw [Nat.mul_succ]; omega
  | f k o =>
    have hk := (Fintype.equivFin F k).isLt
    have h3 : Fintype.card F * ((Fintype.equivFin Ind o).val + 1) ≤ Fintype.card F * Fintype.card Ind :=
      Nat.mul_le_mul_left _ (hI o)
    rw [Nat.mul_succ] at h3
    simp only [gtrO, MN]
    rw [Nat.mul_succ, Nat.mul_comm (Fintype.card Ind) (Fintype.card F)]
    omega

/-- **`glrS` over the owner-major rank `gtrO`.** -/
noncomputable def glrO : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  | (b, .e a c) => WS F Con Rol Ind * gtrO a + ((if b then 0 else MN F Ind) + gtrO c)
  | (_, .p q u) => WS F Con Rol Ind * gtrO u + (2 * MN F Ind + codeS q)

theorem remEO_lt (b : Bool) (c : GT F Ind) :
    (if b then 0 else MN F Ind) + gtrO c < WS F Con Rol Ind := by
  have := gtrO_lt c
  simp only [WS]; split_ifs <;> omega

theorem remPO_lt (q : GP Con Rol Ind) : 2 * MN F Ind + codeS q < WS F Con Rol Ind := by
  have := codeS_lt q
  simp only [WS]; omega

/-- **`glrO` meets `OrdOK` for `gtrO`.** -/
theorem glrO_ord : OrdOK (gtrO : GT F Ind → ℕ) (glrO (Con := Con) (Rol := Rol)) := by
  refine ⟨⟨gtrO_inj, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, a, c⟩ ⟨b', a', c'⟩ h
    simp only [flr, glrO] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remEO_lt b c) (remEO_lt b' c') h
    have hc := gtrO_lt c
    have hc' := gtrO_lt c'
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h2 <;> first | rfl | omega
    subst hb
    have h3 : gtrO c = gtrO c' := by cases b <;> simp at h2 <;> omega
    rw [gtrO_inj h1, gtrO_inj h3]
  · rintro σ τ ⟨a, c⟩ ⟨a', c'⟩ h
    exact lexW (remEO_lt σ c) h
  · intro s t u
    have := gtrO_lt t
    simp only [flr, glrO, if_true, Bool.false_eq_true, if_false]
    omega
  · intro b b' q q' u u' h
    simp only [glrO] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remPO_lt q) (remPO_lt q') h
    exact ⟨codeS_inj (by omega), gtrO_inj h1⟩
  · intro b b' a c q u h
    simp only [glrO]
    rcases lt_or_eq_of_le h with h | h
    · exact lexW (remEO_lt b c) h
    · rw [h]
      have := gtrO_lt c
      have : (if b = true then 0 else MN F Ind) + gtrO c < 2 * MN F Ind + codeS q := by
        split_ifs <;> omega
      omega
  · intro b b' a c q u h
    simp only [glrO]
    exact lexW (remPO_lt q) h
  · intro b b' q q' u u' h
    simp only [glrO]
    exact lexW (remPO_lt q) h

/-- **`glrO` orders role symbols by their individual.** -/
theorem glrO_sym : SymMono (gtrO : GT F Ind → ℕ) (glrO (F := F) (Con := Con) (Rol := Rol)) := by
  intro u R o o' q q' hq hq' hlt
  have hR : 0 < Fintype.card Rol := Fintype.card_pos_iff.2 ⟨R⟩
  have hlt' : (Fintype.equivFin Ind o').val < (Fintype.equivFin Ind o).val := by
    simpa [gtrO] using hlt
  have h3 : Fintype.card Rol * ((Fintype.equivFin Ind o').val + 1) ≤
      Fintype.card Rol * (Fintype.equivFin Ind o).val := Nat.mul_le_mul_left _ hlt'
  rw [Nat.mul_succ] at h3
  have hc : codeS q' < codeS q := by
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp only [codeS, rcode] <;> omega
  simp only [glrO]
  omega

end ContextCalculus.CBAlg.GroundEqNRankO
