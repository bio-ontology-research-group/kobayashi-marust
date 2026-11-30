import ContextCalculus.CBAlg.GroundEqMerge
import ContextCalculus.CBAlg.NVGroundEqRole

/-!
# Non-vacuity of `GroundEqMerge`

* **`nv_linv3_ksat`**: `linv3_ksat` applies to the well-formed run `kR` of
  `NVGroundEqRole` (its only hypothesis, `K.WF`, holds).
* `s7`: the shape of KM's ground state on the probe `c7` after the merge
  (`KM_DUMP_WO`, section 4.56): the unit equation `o₁ ≈ o₀` and the role
  atom `s(o₀, f(o₁))` (Eq of `o₁ ≈ o₀` into `s(o₁, f(o₁))`).
  **`nv_s7_linv3`**: it meets `LInv3` for its merge classes;
  **`nv_s7_not_linv2`**: it does not meet `LInv2`, so `LInv3` is strictly
  wider and covers what KM produces after a merge.
-/

namespace ContextCalculus.CBAlg.GroundEqMerge.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEqKM GroundEqRun GroundEqRole
  GroundEqMerge GroundEqRole.NV

/-- **`linv3_ksat` has a well-formed run to speak about.** -/
theorem nv_linv3_ksat : LInv3 (mrgK (ksat kR).1) (ksat kR).1 := linv3_ksat kR_wf

abbrev KC7 := KC (Fin 1) (Fin 1) (Fin 1) (Fin 2)

def s7 : Finset KC7 :=
  {⟨∅, {KA.e (.i 1) (.i 0)}⟩, ⟨∅, {KA.a (.r 0 (.i 0) (.f 0 1))}⟩}

theorem nv_s7_linv3 : LInv3 (mrgK s7) s7 := by
  intro c hc y hy
  simp only [s7, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy; trivial
  · simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy
    show mrgK s7 0 1
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨∅, {KA.e (.i 1) (.i 0)}⟩, by simp [s7], by simp⟩)

theorem nv_s7_not_linv2 : ¬ LInv2 s7 := by
  intro h
  have := h ⟨∅, {KA.a (.r 0 (.i 0) (.f 0 1))}⟩ (by simp [s7]) (KA.a (.r 0 (.i 0) (.f 0 1))) (by simp)
  have h01 : (0 : Fin 2) = 1 := this
  exact absurd h01 (by decide)

end ContextCalculus.CBAlg.GroundEqMerge.NV
