import ContextCalculus.CBAlg.GroundEqNBody
import ContextCalculus.CBAlg.NVGroundEqN

/-!
# Non-vacuity of `GroundEqNBody`

The merge state `kS L S` of `NVGroundEqN` (`r(a, L)`, `r(a, S)`, `C(L)`,
`C(S)`, `L ≈ S`) with the hypothesis clause `C(a) → C(a)` added (`kH`): the
shape of run `rnd2/g265`, where a successor context offered `Y(y)` to the
ground context and the ground state holds `Y(o3) → Y(o3)`.

* `kH_not_shapeN`: the state violates `KShapeN` (an atom in a body), so
  `km_model_n` does not apply to it;
* `kH_shapeH`, `noBody_kH` (its body-free part is `kS L S`);
* **`nv_km_model_nH`**: `km_model_nH` applies with the order `glrS`, and the
  model merges `L` into `S`.
-/

namespace ContextCalculus.CBAlg.GroundEqNBody.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEq GroundEqKM GroundEqC GroundEqN
  GroundEqNK GroundEqNRank GroundEqRoute GroundEqN.NV

/-- The hypothesis clause `C(a) → C(a)`. -/
def h0 : KCt := ⟨{.a (.c 0 (.i 0))}, {.a (.c 0 (.i 0))}⟩

def kH (L S : Fin 3) : Finset KCt := insert h0 (kS L S)

theorem h0_not_noBody : ¬ NoBody h0 := fun h => h (.c 0 (.i 0)) (by simp [h0])

theorem noBody_kH {L S : Fin 3} : noBody (kH L S) = kS L S := by
  ext c
  rw [mem_noBody, kH, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, hb⟩
    · exact absurd hb h0_not_noBody
    · exact h
  · intro h
    refine ⟨Or.inr h, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := kS_mem.1 h
    simp at hx

theorem kH_shapeH {L S : Fin 3} (hLS : gtrN (.i S : Tt) < gtrN (.i L : Tt)) :
    KShapeH gtrN (kH L S) := by
  have hN := kS_shape hLS
  refine ⟨fun c hc x hx => ?_, fun c hc s t hx => ?_, fun h => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp only [h0, Finset.union_self, Finset.mem_singleton, KA.a.injEq] at hx
      subst hx; trivial
    · exact hN.ok c hc x hx
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp [h0] at hx
    · exact hN.orient c hc s t hx
  · rcases Finset.mem_insert.1 h with h | h
    · have := congrArg PClause.pos h
      simp [h0, PClause.bot] at this
    · exact hN.nobot h

/-- The state is outside `KShapeN`: it has an atom in a body. -/
theorem kH_not_shapeN {L S : Fin 3} : ¬ KShapeN gtrN (kH L S) := fun h =>
  h.nopred h0 (Finset.mem_insert_self _ _) (.c 0 (.i 0)) (by simp [h0])

/-- **`km_model_nH` applies to a merge state with a hypothesis clause**,
which `km_model_n` does not cover: the model merges `L` into `S`. -/
theorem nv_km_model_nH :
    ∃ (L S : Fin 3) (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
      ¬ KShapeN gtrN (kH L S) ∧ ¬ GroundEqRole.NoIndK (kH L S) ∧
      (∀ c ∈ kH L S, NoBody c → c.sat (valK nf J)) ∧ nf (.i L) = nf (.i S) ∧ nf (.i L) ≠ .i L ∧
      ProdE gtrN (lkC gtrN glrS) (noBody (kH L S)) nf J (.i L) := by
  have key : ∀ L S : Fin 3, L ≠ 0 → S ≠ 0 → L ≠ S → gtrN (.i S : Tt) < gtrN (.i L : Tt) →
      ∃ (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
        ¬ KShapeN gtrN (kH L S) ∧ ¬ GroundEqRole.NoIndK (kH L S) ∧
        (∀ c ∈ kH L S, NoBody c → c.sat (valK nf J)) ∧ nf (.i L) = nf (.i S) ∧ nf (.i L) ≠ .i L ∧
        ProdE gtrN (lkC gtrN glrS) (noBody (kH L S)) nf J (.i L) := by
    intro L S hL0 hS0 hLS hlt
    have hK : KClosedC gtrN glrS (noBody (kH L S)) := by rw [noBody_kH]; exact kS_closed hL0 hLS
    obtain ⟨nf, J, -, hdec, hsat, -, hprod⟩ := km_model_nH (F := Fin 1) (Con := Fin 1) (Rol := Fin 1)
      glrS_ord gtrN_low glrS_sym hK (kH_shapeH hlt)
    have hmem : (⟨∅, {.e (.i L) (.i S)}⟩ : KCt) ∈ kH L S :=
      Finset.mem_insert_of_mem (kS_mem.2 ⟨.e (.i L) (.i S), by simp [xs], rfl⟩)
    have he : nf (.i L) = nf (.i S) := by
      obtain ⟨y, hy, hyt⟩ := hsat _ hmem (fun x hx => by simp at hx) (fun b hb => by simp at hb)
      simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
    have hred : nf (.i L) ≠ .i L := by
      intro h
      have := hdec (.i S)
      rw [← he, h] at this
      omega
    refine ⟨nf, J, kH_not_shapeN, fun h => h _ hmem L (.i S) (by simp), hsat, he, hred, hprod _ hred⟩
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases lt_trichotomy (gtrN (.i 1 : Tt)) (gtrN (.i 2 : Tt)) with h | h | h
  · obtain ⟨nf, J, h⟩ := key 2 1 (by decide) (by decide) (by decide) h
    exact ⟨2, 1, nf, J, h⟩
  · exact absurd (GT.i.inj (gtrN_inj h)) h12
  · obtain ⟨nf, J, h⟩ := key 1 2 (by decide) (by decide) (by decide) h
    exact ⟨1, 2, nf, J, h⟩

end ContextCalculus.CBAlg.GroundEqNBody.NV
