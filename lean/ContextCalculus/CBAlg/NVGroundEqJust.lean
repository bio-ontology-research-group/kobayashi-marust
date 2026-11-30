import ContextCalculus.CBAlg.GroundEqJust
import ContextCalculus.CBAlg.NVGroundEqMerge

/-!
# Non-vacuity of `GroundEqJust`

* **`nv_jinv_ksat`**: `jinv_ksat` applies to the well-formed run `kR` of
  `NVGroundEqRole` with its order `gS3_ord`.
* `sN`: the shape of KM's ground state on the probe `n1` of section 4.56
  (forty-second session; `KM_DUMP_WO`): a merge in a non-unit clause,
  `Y(o₀) ∨ o₂ ≈ o₁`, and its rewritten role atom `Y(o₀) ∨ r(o₁, f(o₂))`.
  **`nv_sN_jinv`**: it meets `JInv` (the role atom is justified by the merge
  clause, whose side literal `Y(o₀)` is in its clause).
  **`nv_sN_prod`**: `jinv_prod` applies to the valuation with `Y(o₀)` false,
  `o₂ ≈ o₁` and `r(o₁, f(o₂))` true, and gives `g o₁ = g o₂` for the
  valuation's merge map; **`nv_sN_not_unit`**: the state has no unit
  equation, so the unit merges alone do not make the role atom local.
-/

namespace ContextCalculus.CBAlg.GroundEqJust.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEqKM GroundEqRun GroundEqRole
  GroundEqMerge GroundEqJust GroundEqRole.NV GroundEqRun.NV GroundEqForest.NV
  NonVacuity.EqGlobalNV NonVacuity

/-- **`jinv_ksat` has a well-formed run to speak about.** -/
theorem nv_jinv_ksat : JInv kR.tr (ksat kR).1 := jinv_ksat kR_wf gS3_ord

abbrev KCN := KC (Fin 1) (Fin 1) (Fin 1) (Fin 3)

/-- The merge clause `Y(o₀) ∨ o₂ ≈ o₁`. -/
def dN : KCN := ⟨∅, {KA.a (.c 0 (.i 0)), KA.e (.i 2) (.i 1)}⟩

/-- The rewritten role atom `Y(o₀) ∨ r(o₁, f(o₂))`. -/
def cN : KCN := ⟨∅, {KA.a (.c 0 (.i 0)), KA.a (.r 0 (.i 1) (.f 0 2))}⟩

def sN : Finset KCN := {dN, cN}

theorem dN_il (tr : GT (Fin 1) (Fin 3) → ℕ) : ∀ w ∈ dN.neg ∪ dN.pos, IL tr w := by
  intro w hw
  simp only [dN, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · simp [IL, GroundEqC.canonC, GroundEqC.encC, GroundEq.encA, GroundEqC.cnG, lvT, IsI]
  · simp [IL, GroundEqC.canonC, lvT, IsI]

theorem nv_sN_jinv (tr : GT (Fin 1) (Fin 3) → ℕ) : JInv tr sN := by
  intro c hc z hz
  simp only [sN, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp only [dN, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> trivial
  · simp only [cN, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · trivial
    · show JM tr sN (rest cN (KA.a (.r 0 (.i 1) (.f 0 2)))) 1 2
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨dN, by simp [sN], by simp [dN],
        dN_il tr, by simp [dN], ?_⟩)
      intro w hw
      simp only [dN, cN, rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with ⟨hne, rfl | rfl⟩
      · exact ⟨by simp, Or.inl rfl⟩
      · exact absurd rfl hne

/-- The valuation: `o₂ ≈ o₁` and `r(o₁, f(o₂))` true, everything else false. -/
def VN : KA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop := fun w =>
  w = KA.e (.i 2) (.i 1) ∨ w = KA.a (.r 0 (.i 1) (.f 0 2))

/-- Its merge map: `o₂` goes to `o₁`. -/
def gN : Fin 3 → Fin 3 := fun a => if a = 2 then 1 else a

/-- **`jinv_prod` on the conditional merge**: the productive role atom
`r(o₁, f(o₂))` joins `o₁` and `o₂` in the valuation. -/
theorem nv_sN_prod (tr : GT (Fin 1) (Fin 3) → ℕ) : gN 1 = gN 2 := by
  have h := jinv_prod (nv_sN_jinv tr) (V := VN) (g := gN) (c := cN) (z := KA.a (.r 0 (.i 1) (.f 0 2)))
    (fun d hd _ => by
      simp only [sN, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨KA.e (.i 2) (.i 1), by simp [dN], by simp [VN]⟩
      · exact ⟨KA.a (.r 0 (.i 1) (.f 0 2)), by simp [cN], by simp [VN]⟩)
    (fun a b hab => by
      rcases hab with hab | hab
      · simp only [KA.e.injEq, GT.i.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab; rfl
      · cases hab)
    (by simp [sN]) (by simp [cN]) (by simp [cN]) (fun w hw hne => by
      simp only [cN, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp [VN]
      · exact absurd rfl hne)
  exact h

/-- The state has no unit equation between individuals. -/
theorem nv_sN_not_unit : ∀ c ∈ sN, ∀ a b, KA.e (.i a) (.i b) ∈ c.pos → c.pos.card ≠ 1 := by
  intro c hc a b _
  simp only [sN, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> decide

end ContextCalculus.CBAlg.GroundEqJust.NV
