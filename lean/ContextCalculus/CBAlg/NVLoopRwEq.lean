import ContextCalculus.CBAlg.LoopRwEq
import ContextCalculus.CBAlg.NVLoopRwOrd

/-!
# Non-vacuity of `LoopRwEq.km_closed_rlr`

The closed state `NVLoopRw.kS` (`f(x) ≈ y`, the loop `R(f, f)` and KM's
one-position rewrites of it) is closed under KM's Eq into (in)equations and
Factor, so its renaming is closed in the sense of `EqPred.Closed` for
`EqRust`'s rank (`nv_closed_rlr`).
-/

namespace ContextCalculus.CBAlg.NVLoopRwEq

open ContextCalculus.CBAlg LoopRw LoopRwOrd LoopRwEq NVLoopRw NVLoopRwOrd

theorem nv_eqE : EqEClosed tk rr kS := by
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ hc₀ c hc s t u _ hM hut
    simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc hc₀
    have hm := hM.1
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [kc0, kc, kc1, kc2, kc3] at hm
    rcases hc₀ with rfl | rfl | rfl | rfl | rfl <;>
      have hm₀ := (‹KMax tk rr _ (true, .e s t)›).1 <;> simp [kc0, kc, kc1, kc2, kc3] at hm₀
    obtain ⟨rfl, rfl⟩ := hm; obtain ⟨-, rfl⟩ := hm₀; exact absurd rfl hut
  · intro c₀ _ c hc s t u _ hM
    simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
    have hm := hM.1
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [kc0, kc, kc1, kc2, kc3] at hm
  · intro c hc s t t' hM ht' htt
    simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
    have hm := hM.1
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [kc0, kc, kc1, kc2, kc3] at hm ht'
    obtain ⟨rfl, rfl⟩ := hm; obtain ⟨-, rfl⟩ := ht'; exact absurd rfl htt

theorem nv_closed_rlr :
    EqPred.Closed (EqGlobal.trk (fun _ : Unit => 0))
      (EqRust.rlr (F := Unit) (Con := Unit ⊕ Fin 2) (Rol := Fin 2) (fun _ => 0) Fin.val none)
      (renS kS) := by
  obtain ⟨hw, hor, -, -, -⟩ := nv_hyps
  refine km_closed_rlr (fun _ _ _ => rfl) rr_inj Fin.val_injective none ?_ hw hor nv_heqx nv_closed nv_eqE
  intro c hc a ha
  simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [kc0, kc, kc1, kc2, kc3] at ha

end ContextCalculus.CBAlg.NVLoopRwEq
