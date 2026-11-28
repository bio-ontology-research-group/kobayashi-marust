import FlatCore.SparseLink
import ContextCalculus.ELFlatDirect

/-!
# The Rust row equals the model row

`row_iff_reached`: for successor lists `S` of an edge list `E` on `0..n`,
the row `flat_reach_row` lists (`reach_row_spec`: `x ≠ a ∧ a →⁺ x` in `S`)
is exactly the model's row `ELFlatDirect.reached E a`, the row that
`flatDirect_exact`, `sparseHorn_exact` and the union and ABox variants are
stated about. This replaces the "identical set description" of the third
session by a Lean theorem; what remains outside is the interning of IRIs to
ids (`flatDirect` is stated over IRIs, the Rust graph over `u32` ids).
-/

namespace FlatCore

open ContextCalculus.ELCompletion (FlatReach)

theorem row_iff_reached {n : Nat} {E : List (Nat × Nat)} {S : Nat → List Nat}
    (hS : ∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ E) (hb : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {a : Nat} (ha : a < n) (x : Nat) :
    (x ≠ a ∧ Reach S a x) ↔ x ∈ ContextCalculus.ELFlatDirect.reached E a := by
  rw [ContextCalculus.ELFlatDirect.mem_reached_iff]
  have h0 := reach0_succ hS hb ha (b := x)
  rw [ContextCalculus.ELFlatDirect.flatReach_iff] at h0
  unfold Reach0 at h0
  constructor
  · rintro ⟨hxa, hr⟩
    rcases h0.mp (Or.inr hr) with h | h
    · exact absurd h.symm hxa
    · exact ⟨hxa, h⟩
  · rintro ⟨hxa, hp⟩
    rcases h0.mpr (Or.inr hp) with h | h
    · exact absurd h hxa
    · exact ⟨hxa, h⟩

end FlatCore
