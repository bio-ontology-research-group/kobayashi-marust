import ContextCalculus.CBAlg.GroundEqNLoc
import ContextCalculus.CBAlg.GroundEqRoute

/-!
# H5 (d): Skolem terms of a representative keep their owner

KM orders Skolem terms `f(o)` **owner-major** (`calc.rs` `comp_term` after
the forty-fourth session: the individual in the high bits, the function in
the low bits; before, function-major ids made `f2(o4)` the normal form of
`f4(o3)` after `o4 ≈ o3` in run `s42/rnd/d310`). With this order, in the
merged candidate model of `GroundEqN.model_n`:

* **`owner_rep`**: the normal form of a Skolem term `f_k(b)` of a
  representative `b`, when it is a Skolem term `f_j(o)`, has `o = b`;
* **`rep_nf_cases`**: so `nf (f_k(b))` is an individual or a Skolem term of
  `b`: the tree below the element of `f_k(b)` can be started from KM's
  successor context of a Skolem term of `b`, which receives `b`'s labels.

`gtrO` is an owner-major term rank (individuals first, then the Skolem terms
individual by individual): `gtrO_low`, `gtrO_inj`, **`gtrO_owner`**.
-/

namespace ContextCalculus.CBAlg.GroundEqNOwner

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqN GroundEqMerge GroundEqJust GroundEqNLoc

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **Skolem terms ordered by their individual first.** -/
def OwnerMajor (tr : GT F Ind → ℕ) : Prop :=
  ∀ (k j : F) (o o' : Ind), tr (.i o) < tr (.i o') → tr (.f k o) < tr (.f j o')

variable {tr : GT F Ind → ℕ} {lk : Bool × KA F Con Rol Ind → ℕ} {KS : Finset (KC F Con Rol Ind)}
  {nf : GT F Ind → GT F Ind} {J : GA F Con Rol Ind → Prop}

/-- **The normal form of a Skolem term of a representative is a Skolem term
of that representative** (when it is a Skolem term). -/
theorem owner_rep (hJ : JInv tr KS) (hsat : ∀ c ∈ KS, c.sat (valK nf J)) (hlow : IndLow tr)
    (hinj : Function.Injective tr) (hom : OwnerMajor tr) (hdec : ∀ u, tr (nf u) ≤ tr u)
    (hprod : ∀ w, nf w ≠ w → ProdE tr lk KS nf J w)
    {b : Ind} (hb : nf (.i b) = .i b) {k j : F} {o : Ind} (h : nf (.f k b) = .f j o) : o = b := by
  have hm : nf (.i b) = nf (.i o) := owner_nf hJ hsat hlow hdec hprod k b j o h
  rw [hb] at hm
  by_contra hne
  have hle : tr (.i b) ≤ tr (.i o) := by
    have := hdec (.i o); rw [← hm] at this; exact this
  have hlt : tr (.i b) < tr (.i o) := by
    rcases Nat.lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (by have := hinj h'; cases this; rfl) (Ne.symm hne)
  have h1 := hom k j b o hlt
  have h2 := hdec (.f k b)
  rw [h] at h2
  omega

/-- **`nf (f_k(b))` of a representative `b`** is an individual or a Skolem
term of `b`. -/
theorem rep_nf_cases (hJ : JInv tr KS) (hsat : ∀ c ∈ KS, c.sat (valK nf J)) (hlow : IndLow tr)
    (hinj : Function.Injective tr) (hom : OwnerMajor tr) (hdec : ∀ u, tr (nf u) ≤ tr u)
    (hprod : ∀ w, nf w ≠ w → ProdE tr lk KS nf J w)
    {b : Ind} (hb : nf (.i b) = .i b) (k : F) :
    (∃ a, nf (.f k b) = .i a) ∨ ∃ j, nf (.f k b) = .f j b := by
  rcases hn : nf (.f k b) with a | ⟨j, o⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨j, by rw [owner_rep hJ hsat hlow hinj hom hdec hprod hb hn]⟩

/-! ## An owner-major term rank -/

section Rank

variable [Fintype F] [Fintype Ind]

/-- Individuals by their index, then `f_k(o)` at
`|Ind| + |F| · idx o + idx k`. -/
noncomputable def gtrO : GT F Ind → ℕ
  | .i o => (Fintype.equivFin Ind o).val
  | .f k o => Fintype.card Ind + Fintype.card F * (Fintype.equivFin Ind o).val +
      (Fintype.equivFin F k).val

theorem gtrO_low : IndLow (gtrO : GT F Ind → ℕ) := by
  intro o k o'
  have := (Fintype.equivFin Ind o).isLt
  simp only [gtrO]
  omega

theorem gtrO_owner : OwnerMajor (gtrO : GT F Ind → ℕ) := by
  intro k j o o' h
  simp only [gtrO] at h ⊢
  have hk := (Fintype.equivFin F k).isLt
  have : Fintype.card F * ((Fintype.equivFin Ind o).val + 1) ≤
      Fintype.card F * (Fintype.equivFin Ind o').val := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem gtrO_inj : Function.Injective (gtrO : GT F Ind → ℕ) := by
  intro a b h
  rcases a with o | ⟨k, o⟩ <;> rcases b with o' | ⟨k', o'⟩ <;> simp only [gtrO] at h
  · rw [(Fintype.equivFin Ind).injective (Fin.ext h)]
  · have := (Fintype.equivFin Ind o).isLt; omega
  · have := (Fintype.equivFin Ind o').isLt; omega
  · have hk := (Fintype.equivFin F k).isLt
    have hk' := (Fintype.equivFin F k').isLt
    have hpos : 0 < Fintype.card F := by omega
    have hdiv : ∀ (x y : ℕ), y < Fintype.card F → (Fintype.card F * x + y) / Fintype.card F = x := by
      intro x y hy
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
    have hmod : ∀ (x y : ℕ), y < Fintype.card F → (Fintype.card F * x + y) % Fintype.card F = y := by
      intro x y hy
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have h' : Fintype.card F * (Fintype.equivFin Ind o).val + (Fintype.equivFin F k).val =
        Fintype.card F * (Fintype.equivFin Ind o').val + (Fintype.equivFin F k').val := by omega
    have ho := hdiv (Fintype.equivFin Ind o).val _ hk
    have hm := hmod (Fintype.equivFin Ind o).val _ hk
    rw [h', hdiv _ _ hk'] at ho
    rw [h', hmod _ _ hk'] at hm
    rw [(Fintype.equivFin Ind).injective (Fin.ext ho.symm),
      (Fintype.equivFin F).injective (Fin.ext hm.symm)]

end Rank

end ContextCalculus.CBAlg.GroundEqNOwner
