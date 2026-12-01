import ContextCalculus.CBAlg.GroundEqNLoc
import ContextCalculus.CBAlg.NVGroundEqN

/-!
# Non-vacuity of `GroundEqNLoc`

The state of `NVGroundEqN.kS` with a Skolem successor of the merged
individual (the shape of probe `s41/mp/c7`): `r(L, f(L))` and its rewritten
copy `r(S, f(L))` (Eq of `L ≈ S` at the individual end, never inside the
Skolem term).  It is closed under KM's Eq rules (`kS3_closed`), meets the
justification invariant (`kS3_jinv`), and **`nv_role_rep`**: in the model of
`km_model_n`, the true role atom `r(S, f(L))` has a productive clause and
`role_rep` gives `nf L = S`: the owner `L` of `f(L)` is merged into the
representative `S`.
-/

namespace ContextCalculus.CBAlg.GroundEqNLoc.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEq GroundEqKM GroundEqC GroundEqN
  GroundEqNK GroundEqNRank GroundEqRoute GroundEqMerge GroundEqJust GroundEqNLoc GroundEqN.NV

def xs3 (L S : Fin 3) : List KAt :=
  [.a (.r 0 (.i 0) (.i L)), .a (.r 0 (.i 0) (.i S)), .a (.c 0 (.i L)), .a (.c 0 (.i S)),
    .e (.i L) (.i S), .a (.r 0 (.i L) (.f 0 L)), .a (.r 0 (.i S) (.f 0 L))]

def kS3 (L S : Fin 3) : Finset KCt := ((xs3 L S).map (fun x => (⟨∅, {x}⟩ : KCt))).toFinset

theorem kS3_mem {L S : Fin 3} {c : KCt} : c ∈ kS3 L S ↔ ∃ x ∈ xs3 L S, c = ⟨∅, {x}⟩ := by
  simp only [kS3, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem kS3_shape {L S : Fin 3} (hLS : gtrN (.i S : Tt) < gtrN (.i L : Tt)) : KShapeN gtrN (kS3 L S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := kS3_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := kS3_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := kS3_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h | h <;> cases h
    exact hLS
  · intro h
    obtain ⟨y, -, hy⟩ := kS3_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem kS3_closed {L S : Fin 3} (hL0 : L ≠ 0) (hLS : L ≠ S)
    {lr : Bool × EqPred.MA Tt (GP (Fin 1) (Fin 1) (Fin 3)) → ℕ} : KClosedC gtrN lr (kS3 L S) := by
  have hmem : ∀ x ∈ xs3 L S, (⟨∅, {x}⟩ : KCt) ∈ kS3 L S := fun x hx => kS3_mem.2 ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := kS3_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := kS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM₀
    obtain ⟨-, h2⟩ := unit_max hM
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := kS3_mem.1 h
    exact absurd (unit_max hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := kS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := kS3_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := kS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM₀
    obtain ⟨-, hxy⟩ := unit_max hM
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h | h | h | h <;> cases h
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) (.i S))}⟩, hmem _ (by simp [xs3]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, Ne.symm hL0]
    · exfalso; simp only [OnS, GT.i.injEq] at hon
      rcases hon with h | h
      · exact hL0 h.symm
      · exact hLS h.symm
    · refine ⟨⟨∅, {.a (.c 0 (.i S))}⟩, hmem _ (by simp [xs3]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG]
    · exfalso; simp only [OnS, GT.i.injEq] at hon; exact hLS hon.symm
    · refine ⟨⟨∅, {.a (.r 0 (.i S) (.f 0 L))}⟩, hmem _ (by simp [xs3]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG]
    · exfalso; simp [OnS] at hon; exact hLS hon.symm

theorem kS3_jinv {L S : Fin 3} : JInv gtrN (kS3 L S) := by
  intro c hc z hz
  obtain ⟨y, hy, rfl⟩ := kS3_mem.1 hc
  simp only [Finset.mem_singleton] at hz
  subst hz
  simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h <;> subst h
  all_goals try trivial
  · exact Relation.EqvGen.refl _
  · show JM gtrN (kS3 L S) _ S L
    refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨∅, {.e (.i L) (.i S)}⟩,
      kS3_mem.2 ⟨_, by simp [xs3], rfl⟩, by simp, fun w hw => ?_, by simp, by simp [rest]⟩)
    simp only [Finset.empty_union, Finset.mem_singleton] at hw; subst hw
    simp [IL, GroundEqC.canonC, lvT, IsI]

/-- **The owner of a Skolem successor of a merged individual is merged into
the representative**: `role_rep` on KM's state with `r(S, f(L))`. -/
theorem nv_role_rep :
    ∃ (L S : Fin 3) (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
      ¬ GroundEqRole.NoIndK (kS3 L S) ∧ JInv gtrN (kS3 L S) ∧
      (∀ c ∈ kS3 L S, c.sat (valK nf J)) ∧ nf (.i S) = .i S ∧ nf (.f 0 L) = .f 0 L ∧
      SuppN (lkC gtrN glrS) (kS3 L S) nf J (.r 0 (.i S) (.f 0 L)) ∧ nf (.i L) = .i S := by
  have key : ∀ L S : Fin 3, L ≠ 0 → L ≠ S → gtrN (.i S : Tt) < gtrN (.i L : Tt) →
      ∃ (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
        ¬ GroundEqRole.NoIndK (kS3 L S) ∧ JInv gtrN (kS3 L S) ∧
        (∀ c ∈ kS3 L S, c.sat (valK nf J)) ∧ nf (.i S) = .i S ∧ nf (.f 0 L) = .f 0 L ∧
        SuppN (lkC gtrN glrS) (kS3 L S) nf J (.r 0 (.i S) (.f 0 L)) ∧ nf (.i L) = .i S := by
    intro L S hL0 hLS hlt
    obtain ⟨nf, J, -, -, hsat, hsupp, hprod⟩ := km_model_n (F := Fin 1) (Con := Fin 1) (Rol := Fin 1)
      glrS_ord gtrN_low glrS_sym (kS3_closed hL0 hLS) (kS3_shape hlt)
    -- a term that is the larger side of no equation is irreducible
    have hirr : ∀ w : Tt, w ≠ .i L → nf w = w := by
      intro w hw
      by_contra hne
      obtain ⟨c, hc, t, hM, -⟩ := hprod w hne
      obtain ⟨y, hy, rfl⟩ := kS3_mem.1 hc
      have := (unit_max hM).2
      subst this
      simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h | h | h | h <;> cases h
      exact hw rfl
    have hS : nf (.i S) = .i S := hirr _ (fun h => hLS (GT.i.inj h).symm)
    have hf : nf (.f 0 L) = .f 0 L := hirr _ (by simp)
    have hJ : J (.r 0 (.i S) (.f 0 L)) := by
      obtain ⟨y, hy, hyt⟩ := hsat _ (kS3_mem.2 ⟨.a (.r 0 (.i S) (.f 0 L)), by simp [xs3], rfl⟩)
        (fun b hb => by simp at hb)
      simp only [Finset.mem_singleton] at hy; subst hy
      have : J (nfA nf (.r 0 (.i S) (.f 0 L))) := hyt
      simpa [nfA, hS, hf] using this
    have hsp := hsupp (.r 0 (.i S) (.f 0 L)) trivial (by simp [nfA, hS, hf]) hJ
    have hnoind : ¬ GroundEqRole.NoIndK (kS3 L S) := fun h =>
      h _ (kS3_mem.2 ⟨.e (.i L) (.i S), by simp [xs3], rfl⟩) L (.i S) (by simp)
    exact ⟨nf, J, hnoind, kS3_jinv, hsat, hS, hf, hsp, role_rep kS3_jinv hsat hS hsp⟩
  rcases lt_trichotomy (gtrN (.i 1 : Tt)) (gtrN (.i 2 : Tt)) with h | h | h
  · obtain ⟨nf, J, h⟩ := key 2 1 (by decide) (by decide) h
    exact ⟨2, 1, nf, J, h⟩
  · exact absurd (GT.i.inj (gtrN_inj h)) (by decide)
  · obtain ⟨nf, J, h⟩ := key 1 2 (by decide) (by decide) h
    exact ⟨1, 2, nf, J, h⟩

end ContextCalculus.CBAlg.GroundEqNLoc.NV
