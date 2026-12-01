import ContextCalculus.CBAlg.GroundEqModelN
import ContextCalculus.CBAlg.NVGroundEqN

/-!
# Non-vacuity of `GroundEqModelN`

The merge state `kS2 L S` of `NVGroundEqN` (`r(a, L)`, `r(a, S)`, `C(L)`,
`C(S)`, `B(L)`, `B(S)`, `L ≈ S`) with the ontology clause `C(x) → B(x)`
(`O2`), no successor contexts (`Ctx = Empty`), and the order `glrS` over
`gtrN`, which is owner-major for one Skolem function (`gtrN_owner1`).

* `kS2_jinv`, `kS2_forest`, `noBody_kS2`, `st0_shapeF`, `st0_closed`,
  `O2_guarded`, `O2_ineq`: the hypotheses of `km_eq_modelN`;
* **`nv_km_eq_modelN`**: `km_eq_modelN` applies to a state that merges two
  individuals (outside `GroundEqRole.NoIndK`, so outside
  `GroundEqModel.km_eq_model`'s readout), and its model satisfies `O2`,
  identifies `L` with `S`, and makes `B(L)` true.
-/

namespace ContextCalculus.CBAlg.GroundEqModelN.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEq GroundEqKM GroundEqC GroundEqN
  GroundEqNK GroundEqNRank GroundEqRoute GroundEqN.NV GroundEqForest GroundEqNBody GroundEqJust
  GroundEqNOwner

/-- With one Skolem function `gtrN` is owner-major. -/
theorem gtrN_owner1 : OwnerMajor (gtrN : GT (Fin 1) (Fin 3) → ℕ) := by
  intro k j o o' h
  have hk : k = j := Subsingleton.elim _ _
  subst hk
  simp only [gtrN, tagN, idxN] at h ⊢
  omega

theorem noBody_kS2 {L S : Fin 3} : noBody (kS2 L S) = kS2 L S := by
  ext c
  rw [mem_noBody]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := kS2_mem.1 h
    simp at hx

theorem kS2_jinv {L S : Fin 3} : JInv gtrN (kS2 L S) := by
  intro c hc z hz
  obtain ⟨y, hy, rfl⟩ := kS2_mem.1 hc
  simp only [Finset.mem_singleton] at hz
  subst hz
  simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h <;> subst h <;> trivial

/-- The empty successor structure. -/
def st0 : EqGlobal.CS (Fin 1) (Fin 2) (Fin 1) Empty := ⟨fun v => v.elim, fun v _ => v.elim, fun v => v.elim⟩

def fr0 : Fin 1 → ℕ := fun _ => 0

def lrC0 : Empty → Bool × EqGlobal.GA (Fin 1) (Fin 2) (Fin 1) → ℕ := fun v => v.elim

theorem st0_shapeF : EqGlobal.ShapeF st0 fr0 lrC0 :=
  ⟨fun a b _ => Subsingleton.elim a b, fun v => v.elim, fun v => v.elim, fun v => v.elim,
    fun v => v.elim, fun v => v.elim⟩

theorem st0_closed : EqGlobal.ClosedE O2 st0 fr0 lrC0 := by
  constructor <;> (intro v; exact v.elim)

theorem kS2_forest {L S : Fin 3} {lr : Bool × EqPred.MA Tt (GP (Fin 2) (Fin 1) (Fin 3)) → ℕ} :
    KForestClosed gtrN lr st0 (fun _ _ => none) (kS2 L S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc o k x hM hO
    obtain ⟨y, hy, rfl⟩ := kS2_mem.1 hc
    obtain ⟨-, rfl⟩ := unit_max2 hM
    simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h | h <;> cases h <;> exact hO.elim
  · intro c _ o B _ k v hv; cases hv
  · intro o k v hv; cases hv
  · intro o k v hv; cases hv

theorem O2_guarded : ∀ oc ∈ O2, EqGlobal.GuardedE oc := by
  intro oc hoc
  simp only [O2, List.mem_singleton] at hoc
  subst hoc
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; rfl
  · intro a ha j hj
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | rfl <;> cases hj
  · intro p hp; simp at hp

theorem O2_ineq : EqGlobal.IneqOK O2 := by
  intro oc hoc p hp
  simp only [O2, List.mem_singleton] at hoc
  subst hoc
  simp at hp

/-- **`km_eq_modelN` applies to a state with two merged individuals**: the
model satisfies `C(x) → B(x)`, the two individuals denote one element, and
`B(L)` holds. -/
theorem nv_km_eq_modelN :
    ∃ (L S : Fin 3), L ≠ S ∧ ¬ GroundEqRole.NoIndK (kS2 L S) ∧
      ∃ (D : Type) (I : Interp (Fin 1) (Fin 2) (Fin 1) D) (ind : Fin 3 → D),
        ModelE I O2 ∧ ind L = ind S ∧ holdsG I ind (.c 1 (.i L)) := by
  have key : ∀ L S : Fin 3, L ≠ 0 → L ≠ S → gtrN (.i S : Tt) < gtrN (.i L : Tt) →
      ∃ (D : Type) (I : Interp (Fin 1) (Fin 2) (Fin 1) D) (ind : Fin 3 → D),
        ModelE I O2 ∧ ind L = ind S ∧ holdsG I ind (.c 1 (.i L)) := by
    intro L S hL0 hLS hlt
    have hK : KClosedC gtrN glrS (noBody (kS2 L S)) := by rw [noBody_kS2]; exact kS2_closed hL0 hLS
    have hH : KHypClosed gtrN glrS O2 (noBody (kS2 L S)) := by rw [noBody_kS2]; exact kS2_hyp
    have hF : KForestClosed gtrN glrS st0 (fun _ _ => none) (noBody (kS2 L S)) := by
      rw [noBody_kS2]; exact kS2_forest
    obtain ⟨D, I, ind, hM, hfact, heq⟩ := km_eq_modelN (F := Fin 1) (Con := Fin 2) (Rol := Fin 1)
      (Ctx := Empty) glrS_ord gtrN_low glrS_sym gtrN_inj gtrN_owner1 hK hH (GroundEqNBody.KShapeN.toH (kS2_shape hlt))
      kS2_jinv hF st0_shapeF st0_closed O2_guarded O2_ineq
    refine ⟨D, I, ind, hM, heq L S ⟨_, kS2_mem.2 ⟨.e (.i L) (.i S), by simp [xs2], rfl⟩,
      by simp, by simp⟩, hfact _ trivial ⟨_, kS2_mem.2 ⟨.a (.c 1 (.i L)), by simp [xs2], rfl⟩,
      by simp, by simp⟩⟩
  have hNI : ∀ L S : Fin 3, ¬ GroundEqRole.NoIndK (kS2 L S) := fun _ _ => kS2_not_noind
  rcases lt_trichotomy (gtrN (.i 1 : Tt)) (gtrN (.i 2 : Tt)) with h | h | h
  · exact ⟨2, 1, by decide, hNI _ _, key 2 1 (by decide) (by decide) h⟩
  · exact absurd (GT.i.inj (gtrN_inj h)) (by decide)
  · exact ⟨1, 2, by decide, hNI _ _, key 1 2 (by decide) (by decide) h⟩

end ContextCalculus.CBAlg.GroundEqModelN.NV
