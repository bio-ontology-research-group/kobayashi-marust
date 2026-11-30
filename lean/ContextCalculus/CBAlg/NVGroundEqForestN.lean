import ContextCalculus.CBAlg.GroundEqForestN
import ContextCalculus.CBAlg.NVGroundEqForest

/-!
# Non-vacuity of `GroundEqForestN`

The state `KS3` of `NVGroundEqForest` (`r(o, f₀(o))`, `r(o, f₁(o))`,
`f₁(o) ≈ f₀(o)`, `A(o)`; successor context `true` of `est`) with the
hypothesis clause `A(o) → A(o)` added (`KH3`, the shape of run `rnd2/g265`).
**`nv_ground_tree_n`**: the merged model of `km_model_nH` on the body-free
part merges `f₁(o)` into `f₀(o)`, keeps `o` and `f₀(o)` irreducible, its
start interface `gJ0N` has `r(y, x)` and `A(y)`, and every node of the tree
below `f₀(o)` has the facts (`ground_tree_factsN`).
-/

namespace ContextCalculus.CBAlg.GroundEqForestN.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqN GroundEqNK GroundEqNBody
  NonVacuity.EqGlobalNV NonVacuity GroundEqForest.NV

/-- The hypothesis clause `A(o) → A(o)`. -/
def hA : KC EF (Fin 1) (Fin 1) (Fin 1) := ⟨{.a (.c 0 (.i 0))}, {.a (.c 0 (.i 0))}⟩

def KH3 : Finset (KC EF (Fin 1) (Fin 1) (Fin 1)) := insert hA KS3

theorem noBody_KH3 : noBody KH3 = KS3 := by
  ext c
  rw [mem_noBody, KH3, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, hb⟩
    · exact absurd hb (fun h => h (.c 0 (.i 0)) (by simp [hA]))
    · exact h
  · intro h
    refine ⟨Or.inr h, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := KS3_mem.1 h
    simp at hx

theorem kH3_shapeH : KShapeH gtr3 KH3 := by
  have hN := GroundEqNK.KShape.toN kS3_shape
  refine ⟨fun c hc x hx => ?_, fun c hc s t hx => ?_, fun h => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp only [hA, Finset.union_self, Finset.mem_singleton, KA.a.injEq] at hx
      subst hx; trivial
    · exact hN.ok c hc x hx
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp [hA] at hx
    · exact hN.orient c hc s t hx
  · rcases Finset.mem_insert.1 h with h | h
    · have := congrArg PClause.pos h
      simp [hA, PClause.bot] at this
    · exact hN.nobot h

theorem glr3_sym : SymMono gtr3 glr3 := by
  intro u R o o' q q' _ _ h
  simp [gtr3] at h

/-- **The tree below `f₀(o)` in the merged model of a state with a
hypothesis clause.** -/
theorem nv_ground_tree_n : ∃ (nf : T3 → T3) (J : GA EF (Fin 1) (Fin 1) (Fin 1) → Prop),
    ¬ KShapeN gtr3 KH3 ∧ nf f1 = f0 ∧ nf f0 = f0 ∧ nf (.i 0) = .i 0 ∧
      gJ0N nf J 0 0 (.i 0) (some .y) ∧ gJ0N nf J 0 0 (.c 0) (some .y) ∧
      ∀ w v' nf' J', EqGlobal.nodeFrom est efr (fun _ => elr)
          (true, EqGlobal.localM est efr (fun _ => elr) true 2 (gJ0N nf J 0 0)) w =
          some (v', nf', J') →
        EqGlobal.FactsF est efr (fun _ => elr)
          (true, EqGlobal.localM est efr (fun _ => elr) true 2 (gJ0N nf J 0 0)) w v' nf' J' := by
  have hK : KClosedC gtr3 glr3 (noBody KH3) := by rw [noBody_KH3]; exact kS3_closed
  obtain ⟨nf, J, -, hdec, hsat, hsupp, hprod⟩ :=
    km_model_nH (F := EF) (Con := Fin 1) (Rol := Fin 1) gS3_ord glow3 glr3_sym hK kH3_shapeH
  rw [noBody_KH3] at hsupp hprod
  have unit : ∀ x ∈ xs3, valK nf J x := by
    intro x hx
    obtain ⟨y, hy, hyt⟩ := hsat _ (Finset.mem_insert_of_mem (KS3_mem.2 ⟨x, hx, rfl⟩))
      (fun z hz => by simp at hz) (by simp)
    simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
  have hf0 : nf f0 = f0 := by
    by_contra h
    obtain ⟨c, hc, t, hM, -⟩ := hprod _ h
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    have hm := hM.1
    simp only [mlitsK, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.notMem_empty, false_and, exists_false, or_false, Prod.mk.injEq, true_and,
      exists_eq_left] at hm
    subst hm
    simp [xs3, f0, f1] at hy
  have hrep : nf (.i 0) = .i 0 := by
    have := hdec (.i 0)
    rcases h : nf (.i 0) with o | ⟨k, o⟩
    · rw [Subsingleton.elim o 0]
    · rw [h] at this; simp [gtr3] at this
  have hf1 : nf f1 = f0 := by
    have h := unit (.e f1 f0) (by simp [xs3])
    have : nf f1 = nf f0 := h
    rw [this, hf0]
  have hS : KShapeN gtr3 KS3 := GroundEqNK.KShape.toN kS3_shape
  have hsat' : ∀ c ∈ KS3, c.sat (valK nf J) := fun c hc =>
    hsat c (Finset.mem_insert_of_mem hc) (by rw [← noBody_KH3] at hc; exact (mem_noBody.1 hc).2)
  refine ⟨nf, J, fun h => h.nopred hA (Finset.mem_insert_self _ _) (.c 0 (.i 0)) (by simp [hA]),
    hf1, hf0, hrep, ⟨⟨trivial, fun q t he => ?_⟩, ?_⟩, ⟨⟨trivial, fun q t he => ?_⟩, ?_⟩,
    ground_tree_factsN gS3_ord hS kS3_forest est_shapeF hsat' hsupp est_closed
      (o := 0) (k := 0) rfl hrep hf0⟩
  · simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]
  · exact unit (.a (.r 0 (.i 0) f0)) (by simp [xs3])
  · simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]
  · exact unit (.a (.c 0 (.i 0))) (by simp [xs3])

end ContextCalculus.CBAlg.GroundEqForestN.NV
