import ELCore.Abstract
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# The termination measure of the rule loop

All ids of the Rust stores are below the table width `W`, so the facts the
loop can store form the finite set `univ W`. `meas W σ` is the number of facts
of `univ W` not yet stored plus the length of the queue (as the bound of
`ELWorklist.saturate_queue_nil`). A pop lowers it by one (`meas_pop`); an arm
that only adds facts below `W`, queuing each new fact once (`Grow`), leaves it
unchanged (`meas_grow`). So the main loop runs at most `meas W σ₀` rounds.
-/

namespace ELCore

open Classical

/-- Every item with ids below `W`. -/
noncomputable def univ (W : Nat) : Finset Item :=
  ((Finset.range W ×ˢ Finset.range W).image fun p => Item.sub p.1 p.2) ∪
  ((Finset.range W ×ˢ Finset.range W ×ˢ Finset.range W).image
    fun p => Item.edge p.1 p.2.1 p.2.2)

theorem mem_univ {W : Nat} {x : Item} (h : ItemLt W x) : x ∈ univ W := by
  unfold univ
  cases x with
  | sub a b =>
    obtain ⟨ha, hb⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), by simp [ha, hb], rfl⟩)
  | edge a r b =>
    obtain ⟨ha, hr, hb⟩ := h
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, r, b), by simp [ha, hr, hb], rfl⟩)

/-- Unstored facts below `W`, plus the queue length. -/
noncomputable def meas (W : Nat) (σ : St) : Nat :=
  ((univ W).filter fun x => ¬ σ.stored x).card + σ.queue.length

/-- An extension whose facts are all below `W` keeps the measure. -/
theorem meas_grow {W : Nat} {σ σ' : St} (hg : Grow σ σ')
    (hb : ∀ x, σ'.stored x → ItemLt W x) : meas W σ' = meas W σ := by
  obtain ⟨new, hnd, hnew, hp⟩ := hg.acct
  unfold meas
  set A := (univ W).filter fun x => ¬ σ.stored x
  have hsub : new.toFinset ⊆ A := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hnew x).mp (List.mem_toFinset.mp hx)
    exact Finset.mem_filter.mpr ⟨mem_univ (hb x h1), h2⟩
  have heq : ((univ W).filter fun x => ¬ σ'.stored x) = A \ new.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, A]
    constructor
    · rintro ⟨hu, hn⟩
      exact ⟨⟨hu, fun h => hn (hg.stored h)⟩, fun hx => hn ((hnew x).mp hx).1⟩
    · rintro ⟨⟨hu, hn⟩, hx⟩
      exact ⟨hu, fun h => hx ((hnew x).mpr ⟨h, hn⟩)⟩
  rw [heq]
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hl : new.toFinset.card = new.length := List.toFinset_card_of_nodup hnd
  have hq : σ'.queue.length = new.length + σ.queue.length := by
    rw [hp.length_eq, List.length_append]
  omega

/-- Popping an item with the facts unchanged lowers the measure by one. -/
theorem meas_pop {W : Nat} {σ σ0 : St} {i : Item} (hq : σ.queue.Perm (i :: σ0.queue))
    (hst : ∀ x, σ0.stored x ↔ σ.stored x) : meas W σ0 + 1 = meas W σ := by
  unfold meas
  have : ((univ W).filter fun x => ¬ σ0.stored x) = (univ W).filter fun x => ¬ σ.stored x := by
    ext x; simp [hst x]
  rw [this, hq.length_eq]
  simp
  omega

end ELCore
