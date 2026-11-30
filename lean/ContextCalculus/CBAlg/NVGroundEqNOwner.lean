import ContextCalculus.CBAlg.GroundEqNOwner

/-!
# Non-vacuity of `GroundEqNOwner`

* **`nv_owner_rep`**: the hypotheses of `owner_rep` hold together on a
  state with a merge (`o₁ ≈ o₀`, the model maps `o₁` to `o₀`), with the
  owner-major rank `gtrO`.
* **`nv_gtrN_not_owner`**: the function-major rank `gtrN` of the ground
  route (KM's term ids before the forty-fourth session) is not
  `OwnerMajor`, so the condition is not automatic.
-/

namespace ContextCalculus.CBAlg.GroundEqNOwner.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEq GroundEqKM GroundEqN
  GroundEqMerge GroundEqJust GroundEqRoute GroundEqNOwner

abbrev Tt := GT (Fin 1) (Fin 2)
abbrev KCt := KC (Fin 1) (Fin 1) (Fin 1) (Fin 2)

noncomputable def o0 : Fin 2 := (Fintype.equivFin (Fin 2)).symm 0
noncomputable def o1 : Fin 2 := (Fintype.equivFin (Fin 2)).symm 1

theorem gtrO_o0 : gtrO (.i o0 : Tt) = 0 := by simp [gtrO, o0]
theorem gtrO_o1 : gtrO (.i o1 : Tt) = 1 := by simp [gtrO, o1]

theorem o01 : o1 ≠ o0 := by
  intro h
  have := congrArg (fun o => gtrO (.i o : Tt)) h
  simp only [gtrO_o0, gtrO_o1] at this
  exact absurd this (by decide)

noncomputable def kM : Finset KCt := {⟨∅, {.e (.i o1) (.i o0)}⟩}

noncomputable def nfM (u : Tt) : Tt := if u = .i o1 then .i o0 else u

theorem nfM_o1 : nfM (.i o1) = .i o0 := by simp [nfM]
theorem nfM_o0 : nfM (.i o0) = .i o0 := by
  simp only [nfM]
  rw [if_neg (by intro h; exact o01 (GT.i.inj h).symm)]

/-- **The hypotheses of `owner_rep` hold together, with a merge.** -/
theorem nv_owner_rep :
    JInv gtrO kM ∧ (∀ c ∈ kM, c.sat (valK nfM (fun _ => False))) ∧
      (∀ u, gtrO (nfM u) ≤ gtrO u) ∧
      (∀ w, nfM w ≠ w → ProdE gtrO (fun _ => 0) kM nfM (fun _ => False) w) ∧
      IndLow (gtrO : Tt → ℕ) ∧ Function.Injective (gtrO : Tt → ℕ) ∧ OwnerMajor (gtrO : Tt → ℕ) ∧
      nfM (.i o0) = .i o0 ∧ nfM (.i o1) = .i o0 ∧ o1 ≠ o0 := by
  have hc : ∀ c ∈ kM, c = ⟨∅, {.e (.i o1) (.i o0)}⟩ := by
    intro c hc; simpa [kM] using hc
  refine ⟨?_, ?_, ?_, ?_, gtrO_low, gtrO_inj, gtrO_owner, nfM_o0, nfM_o1, o01⟩
  · intro c h z hz
    rw [hc c h] at hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    trivial
  · intro c h _
    rw [hc c h]
    exact ⟨_, Finset.mem_singleton_self _, by simp only [valK]; rw [nfM_o1, nfM_o0]⟩
  · intro u
    by_cases hu : u = .i o1
    · subst hu; rw [nfM_o1, gtrO_o0]; exact Nat.zero_le _
    · simp only [nfM, if_neg hu]; exact le_refl _
  · intro w hw
    have hw1 : w = .i o1 := by
      by_contra h; exact hw (by simp only [nfM, if_neg h])
    subst hw1
    refine ⟨_, Finset.mem_singleton_self _, .i o0, ⟨?_, fun _ _ => le_refl _⟩, ?_, ?_, ?_, ?_⟩
    · rw [mem_mlitsK]; exact .inl ⟨rfl, Finset.mem_singleton_self _⟩
    · rw [gtrO_o0, gtrO_o1]; decide
    · rw [nfM_o1, nfM_o0]
    · intro b hb; simp at hb
    · intro b hb hne; simp only [Finset.mem_singleton] at hb; exact absurd hb hne

/-- **The function-major rank is not owner-major.** -/
theorem nv_gtrN_not_owner : ¬ OwnerMajor (gtrN : GT (Fin 2) (Fin 2) → ℕ) := by
  intro h
  have := h ((Fintype.equivFin (Fin 2)).symm 1) ((Fintype.equivFin (Fin 2)).symm 0)
    ((Fintype.equivFin (Fin 2)).symm 0) ((Fintype.equivFin (Fin 2)).symm 1)
    (by simp [gtrN, tagN, idxN])
  simp [gtrN, tagN, idxN] at this

end ContextCalculus.CBAlg.GroundEqNOwner.NV
