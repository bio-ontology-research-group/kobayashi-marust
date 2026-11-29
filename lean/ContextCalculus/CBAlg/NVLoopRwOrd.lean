import ContextCalculus.CBAlg.LoopRwOrd
import ContextCalculus.CBAlg.NVLoopRw

/-!
# Non-vacuity of `LoopRwOrd.km_closed_supR_rlr`

The closed state `NVLoopRw.kS` (`f(x) ≈ y` and `→ R(f, f) ∨ S(f, x)` with
KM's rewrites) meets every hypothesis of `km_closed_supR_rlr` for `EqRust`'s
rank, and the premises hold: `f ≈ y` is maximal in the renamed equation
clause and `S(f, x)` (the atom `(.i 1)(f)`) is maximal in the renamed clause
with the loop, so the theorem gives a subsumed rewrite.
-/

namespace ContextCalculus.CBAlg.NVLoopRwOrd

open ContextCalculus.CBAlg LoopRw LoopRwOrd NVLoopRw

theorem nv_heqx : ∀ c ∈ kS, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none := by
  intro c hc k hk s t hst
  simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [kc0, kc, kc1, kc2, kc3] at hk <;> (try rcases hk with rfl | rfl) <;> simp at hst
  obtain ⟨rfl, rfl⟩ := hst
  simp [fT, yT]

noncomputable abbrev lr := EqRust.rlr (F := Unit) (Con := Unit ⊕ Fin 2) (Rol := Fin 2)
  (fun _ => 0) Fin.val none

open Classical in
theorem nv_rlr :
    EqPred.IsMax lr (renC kc0) (true, .e fT yT) ∧
      EqPred.IsMax lr (renC kc) (true, .p (.i 1) fT) ∧
      (EqPred.Subsumed (EqPred.supR (renC kc0) (renC kc) fT yT (.i 1)) (renS kS) ∨
        EqPred.Subsumed (EqPred.supRF (renC kc0) (renC kc) fT yT) (renS kS)) := by
  obtain ⟨hw, hor, -, hR₀, hR⟩ := nv_hyps
  have h0 : EqPred.IsMax lr (renC kc0) (true, .e fT yT) := by
    refine ⟨?_, fun l hl => ?_⟩
    · simp [EqPred.mlits, renC, kc0, HyperSelfRun.ren]
    · simp [EqPred.mlits, renC, kc0, HyperSelfRun.ren] at hl
      subst hl; exact le_rfl
  have h1 : EqPred.IsMax lr (renC kc) (true, .p (.i 1) fT) := by
    refine ⟨?_, fun l hl => ?_⟩
    · simp [EqPred.mlits, renC, kc, HyperSelfRun.ren, fT, xT]
    · simp [EqPred.mlits, renC, kc, HyperSelfRun.ren, fT, xT] at hl
      rcases hl with rfl | rfl
      · have hC := (Fintype.equivFin (Unit ⊕ Fin 2) (.inr 0)).isLt
        simp only [lr, EqRust.rlr_def, EqRust.lvl, EqRust.rem, EqRust.slot, fT]
        simp only [reduceCtorEq, ↓reduceIte, Fin.isValue]
        omega
      · exact le_rfl
  refine ⟨h0, h1, ?_⟩
  exact km_closed_supR_rlr (fr := fun _ : Unit => 0) (fun _ _ _ => rfl) rr_inj Fin.val_injective none
    hw hor nv_heqx nv_closed _ (Finset.mem_image.2 ⟨kc0, Finset.mem_filter.2 ⟨by simp [kS], hR₀⟩, rfl⟩)
    _ (Finset.mem_image.2 ⟨kc, Finset.mem_filter.2 ⟨by simp [kS], hR⟩, rfl⟩) _ _ _ h0 h1

end ContextCalculus.CBAlg.NVLoopRwOrd
