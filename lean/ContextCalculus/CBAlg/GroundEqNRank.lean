import ContextCalculus.CBAlg.GroundEqNK
import ContextCalculus.CBAlg.GroundEqRoute

/-!
# H5 (d): a realisable order with `SymMono`

`GroundEqRoute.glrN` ranks the predicate symbols by an arbitrary
enumeration.  `glrS` is the same term-major rank with the role symbols
ordered by their individual first (`codeS`), so it meets
`EqPred.OrdOK` (**`glrS_ord`**) and `GroundEqNK.SymMono`
(**`glrS_sym`**): the order that `GroundEqNK.km_model_n` asks for exists
for every finite signature.
-/

namespace ContextCalculus.CBAlg.GroundEqNRank

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred GroundEq EqRust GroundEqRoute
  GroundEqNK

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

variable (Con Rol Ind) in
/-- The bound of the symbol codes. -/
noncomputable def NS : ℕ := Fintype.card Con + 2 * (Fintype.card Rol * Fintype.card Ind) + 1

/-- The code of a role symbol's individual and role. -/
noncomputable def rcode (R : Rol) (o : Ind) : ℕ :=
  Fintype.card Rol * (Fintype.equivFin Ind o).val + (Fintype.equivFin Rol R).val

/-- Symbol codes: concepts first, then role symbols ordered by their
individual. -/
noncomputable def codeS : GP Con Rol Ind → ℕ
  | .c B => (Fintype.equivFin Con B).val
  | .out R o => Fintype.card Con + 2 * rcode R o
  | .inn R o => Fintype.card Con + 2 * rcode R o + 1
  | .junk => Fintype.card Con + 2 * (Fintype.card Rol * Fintype.card Ind)

theorem rcode_lt (R : Rol) (o : Ind) : rcode R o < Fintype.card Rol * Fintype.card Ind := by
  have h1 := (Fintype.equivFin Ind o).isLt
  have h2 := (Fintype.equivFin Rol R).isLt
  have h3 : Fintype.card Rol * ((Fintype.equivFin Ind o).val + 1) ≤ Fintype.card Rol * Fintype.card Ind :=
    Nat.mul_le_mul_left _ h1
  rw [Nat.mul_succ] at h3
  simp only [rcode]; omega

theorem codeS_lt (q : GP Con Rol Ind) : codeS q < NS Con Rol Ind := by
  cases q with
  | c B => have := (Fintype.equivFin Con B).isLt; simp only [codeS, NS]; omega
  | out R o => have := rcode_lt R o; simp only [codeS, NS]; omega
  | inn R o => have := rcode_lt R o; simp only [codeS, NS]; omega
  | junk => simp only [codeS, NS]; omega

theorem rcode_inj {R R' : Rol} {o o' : Ind} (h : rcode R o = rcode R' o') : R = R' ∧ o = o' := by
  obtain ⟨h1, h2⟩ := lexW_inj (Fintype.equivFin Rol R).isLt (Fintype.equivFin Rol R').isLt h
  exact ⟨(Fintype.equivFin Rol).injective (Fin.ext h2), (Fintype.equivFin Ind).injective (Fin.ext h1)⟩

theorem codeS_inj : Function.Injective (codeS : GP Con Rol Ind → ℕ) := by
  intro q q' h
  have hc : ∀ B : Con, (Fintype.equivFin Con B).val < Fintype.card Con := fun B =>
    (Fintype.equivFin Con B).isLt
  cases q with
  | c B =>
    cases q' with
    | c B' => exact congrArg GP.c ((Fintype.equivFin Con).injective (Fin.ext h))
    | out R o => have := hc B; simp only [codeS] at h; omega
    | inn R o => have := hc B; simp only [codeS] at h; omega
    | junk => have := hc B; simp only [codeS] at h; omega
  | out R o =>
    cases q' with
    | c B' => have := hc B'; simp only [codeS] at h; omega
    | out R' o' =>
      simp only [codeS] at h
      obtain ⟨rfl, rfl⟩ := rcode_inj (show rcode R o = rcode R' o' by omega); rfl
    | inn R' o' => simp only [codeS] at h; omega
    | junk => have := rcode_lt R o; simp only [codeS] at h; omega
  | inn R o =>
    cases q' with
    | c B' => have := hc B'; simp only [codeS] at h; omega
    | out R' o' => simp only [codeS] at h; omega
    | inn R' o' =>
      simp only [codeS] at h
      obtain ⟨rfl, rfl⟩ := rcode_inj (show rcode R o = rcode R' o' by omega); rfl
    | junk => have := rcode_lt R o; simp only [codeS] at h; omega
  | junk =>
    cases q' with
    | c B' => have := hc B'; simp only [codeS] at h; omega
    | out R' o' => have := rcode_lt R' o'; simp only [codeS] at h; omega
    | inn R' o' => have := rcode_lt R' o'; simp only [codeS] at h; omega
    | junk => rfl

variable (F Con Rol Ind) in
noncomputable def WS : ℕ := 2 * MN F Ind + NS Con Rol Ind + 1

/-- **A literal rank with role symbols ordered by their individual.** -/
noncomputable def glrS : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  | (b, .e a c) => WS F Con Rol Ind * gtrN a + ((if b then 0 else MN F Ind) + gtrN c)
  | (_, .p q u) => WS F Con Rol Ind * gtrN u + (2 * MN F Ind + codeS q)

theorem remES_lt (b : Bool) (c : GT F Ind) :
    (if b then 0 else MN F Ind) + gtrN c < WS F Con Rol Ind := by
  have := gtrN_lt c
  simp only [WS]; split_ifs <;> omega

theorem remPS_lt (q : GP Con Rol Ind) : 2 * MN F Ind + codeS q < WS F Con Rol Ind := by
  have := codeS_lt q
  simp only [WS]; omega

/-- **`glrS` meets `OrdOK`.** -/
theorem glrS_ord : OrdOK (gtrN : GT F Ind → ℕ) (glrS (Con := Con) (Rol := Rol)) := by
  refine ⟨⟨gtrN_inj, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, a, c⟩ ⟨b', a', c'⟩ h
    simp only [flr, glrS] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remES_lt b c) (remES_lt b' c') h
    have hc := gtrN_lt c
    have hc' := gtrN_lt c'
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h2 <;> first | rfl | omega
    subst hb
    have h3 : gtrN c = gtrN c' := by cases b <;> simp at h2 <;> omega
    rw [gtrN_inj h1, gtrN_inj h3]
  · rintro σ τ ⟨a, c⟩ ⟨a', c'⟩ h
    exact lexW (remES_lt σ c) h
  · intro s t u
    have := gtrN_lt t
    simp only [flr, glrS, if_true, Bool.false_eq_true, if_false]
    omega
  · intro b b' q q' u u' h
    simp only [glrS] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remPS_lt q) (remPS_lt q') h
    exact ⟨codeS_inj (by omega), gtrN_inj h1⟩
  · intro b b' a c q u h
    simp only [glrS]
    rcases lt_or_eq_of_le h with h | h
    · exact lexW (remES_lt b c) h
    · rw [h]
      have := gtrN_lt c
      have : (if b = true then 0 else MN F Ind) + gtrN c < 2 * MN F Ind + codeS q := by
        split_ifs <;> omega
      omega
  · intro b b' a c q u h
    simp only [glrS]
    exact lexW (remPS_lt q) h
  · intro b b' q q' u u' h
    simp only [glrS]
    exact lexW (remPS_lt q) h

/-- **`glrS` orders role symbols by their individual.** -/
theorem glrS_sym : SymMono (gtrN : GT F Ind → ℕ) (glrS (F := F) (Con := Con) (Rol := Rol)) := by
  intro u R o o' q q' hq hq' hlt
  have hR : 0 < Fintype.card Rol := Fintype.card_pos_iff.2 ⟨R⟩
  have hlt' : (Fintype.equivFin Ind o').val < (Fintype.equivFin Ind o).val := by
    simpa [gtrN, tagN, idxN] using hlt
  have h3 : Fintype.card Rol * ((Fintype.equivFin Ind o').val + 1) ≤
      Fintype.card Rol * (Fintype.equivFin Ind o).val := Nat.mul_le_mul_left _ hlt'
  rw [Nat.mul_succ] at h3
  have hc : codeS q' < codeS q := by
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp only [codeS, rcode] <;> omega
  simp only [glrS]
  omega

end ContextCalculus.CBAlg.GroundEqNRank
