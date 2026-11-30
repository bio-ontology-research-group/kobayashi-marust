import ContextCalculus.CBAlg.GroundEqNRank
import ContextCalculus.CBAlg.GroundEqNHyp
import ContextCalculus.CBAlg.GroundEqRole

/-!
# Non-vacuity of `GroundEqN`, `GroundEqNK`, `GroundEqNRank`

KM's ground state of a merge between two individuals (the shape of probe
`s41/mp/c7`, shortened): `r` functional, `r(a, b)`, `r(a, c)`, `C(b)`,
`C(c)`; KM derives `L ≈ S` for the larger and smaller of `b`, `c` and
rewrites `r(a, L)`, `C(L)` into `r(a, S)`, `C(S)`.  Five unit clauses,
closed under KM's Eq rules (`kS_closed`), of the ground context's shape
without the no-merge condition (`kS_shape`), and violating it
(`kS_not_noind`).  **`nv_km_model_n`**: `km_model_n` applies with the order
`glrS` and gives a model that merges `b` and `c`, with a productive equation
for the larger one.

With a second concept `B` and the ontology clause `C(x) → B(x)` (`O2`), the
state with `B(L)`, `B(S)` added (`kS2`) is also closed under KM's Hyper at
the individuals (`kS2_hyp`); **`nv_km_geq_hyperN`**: `km_geq_hyperN`
applies, the two individuals denote one element, and the clause holds there.
-/

namespace ContextCalculus.CBAlg.GroundEqN.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEq GroundEqKM GroundEqC GroundEqN
  GroundEqNK GroundEqNRank GroundEqRoute

abbrev KAt := KA (Fin 1) (Fin 1) (Fin 1) (Fin 3)
abbrev KCt := KC (Fin 1) (Fin 1) (Fin 1) (Fin 3)
abbrev Tt := GT (Fin 1) (Fin 3)

/-- The state for the larger individual `L` and the smaller `S`. -/
def xs (L S : Fin 3) : List KAt :=
  [.a (.r 0 (.i 0) (.i L)), .a (.r 0 (.i 0) (.i S)), .a (.c 0 (.i L)), .a (.c 0 (.i S)),
    .e (.i L) (.i S)]

def kS (L S : Fin 3) : Finset KCt := ((xs L S).map (fun x => (⟨∅, {x}⟩ : KCt))).toFinset

theorem kS_mem {L S : Fin 3} {c : KCt} : c ∈ kS L S ↔ ∃ x ∈ xs L S, c = ⟨∅, {x}⟩ := by
  simp only [kS, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem unit_max {tr : Tt → ℕ} {lr : Bool × EqPred.MA Tt (GP (Fin 1) (Fin 1) (Fin 3)) → ℕ} {x y : KAt}
    {b : Bool} (h : IsMaxKC tr lr (⟨∅, {x}⟩ : KCt) (b, y)) : b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

theorem kS_shape {L S : Fin 3} (hLS : gtrN (.i S : Tt) < gtrN (.i L : Tt)) : KShapeN gtrN (kS L S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := kS_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := kS_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := kS_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h <;> cases h
    exact hLS
  · intro h
    obtain ⟨y, -, hy⟩ := kS_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem kS_closed {L S : Fin 3} (hL0 : L ≠ 0) (hLS : L ≠ S)
    {lr : Bool × EqPred.MA Tt (GP (Fin 1) (Fin 1) (Fin 3)) → ℕ} : KClosedC gtrN lr (kS L S) := by
  have hmem : ∀ x ∈ xs L S, (⟨∅, {x}⟩ : KCt) ∈ kS L S := fun x hx => kS_mem.2 ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := kS_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := kS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM₀
    obtain ⟨-, h2⟩ := unit_max hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := kS_mem.1 h
    exact absurd (unit_max hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := kS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := kS_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := kS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max hM₀
    obtain ⟨-, hxy⟩ := unit_max hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h | h <;> cases h
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) (.i S))}⟩, hmem _ (by simp [xs]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, Ne.symm hL0]
    · exfalso; simp only [OnS, GT.i.injEq] at hon
      rcases hon with h | h
      · exact hL0 h.symm
      · exact hLS h.symm
    · refine ⟨⟨∅, {.a (.c 0 (.i S))}⟩, hmem _ (by simp [xs]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG]
    · exfalso; simp only [OnS, GT.i.injEq] at hon; exact hLS hon.symm

/-- The old hypothesis "no two individuals merged" fails on this state. -/
theorem kS_not_noind {L S : Fin 3} : ¬ GroundEqRole.NoIndK (kS L S) := fun h =>
  h _ (kS_mem.2 ⟨.e (.i L) (.i S), by simp [xs], rfl⟩) L (.i S) (by simp)

/-- **`km_model_n` applies to a state with a merge between two individuals**:
the model identifies `b` and `c`, and the larger has a productive equation. -/
theorem nv_km_model_n :
    ∃ (L S : Fin 3) (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
      ¬ GroundEqRole.NoIndK (kS L S) ∧
      (∀ c ∈ kS L S, c.sat (valK nf J)) ∧ nf (.i L) = nf (.i S) ∧ nf (.i L) ≠ .i L ∧
      ProdE gtrN (lkC gtrN glrS) (kS L S) nf J (.i L) := by
  have key : ∀ L S : Fin 3, L ≠ 0 → S ≠ 0 → L ≠ S → gtrN (.i S : Tt) < gtrN (.i L : Tt) →
      ∃ (nf : Tt → Tt) (J : GA (Fin 1) (Fin 1) (Fin 1) (Fin 3) → Prop),
        ¬ GroundEqRole.NoIndK (kS L S) ∧
        (∀ c ∈ kS L S, c.sat (valK nf J)) ∧ nf (.i L) = nf (.i S) ∧ nf (.i L) ≠ .i L ∧
        ProdE gtrN (lkC gtrN glrS) (kS L S) nf J (.i L) := by
    intro L S hL0 hS0 hLS hlt
    obtain ⟨nf, J, -, hdec, hsat, -, hprod⟩ := km_model_n (F := Fin 1) (Con := Fin 1) (Rol := Fin 1)
      glrS_ord gtrN_low glrS_sym (kS_closed hL0 hLS) (kS_shape hlt)
    have he : nf (.i L) = nf (.i S) := by
      obtain ⟨y, hy, hyt⟩ := hsat _ (kS_mem.2 ⟨.e (.i L) (.i S), by simp [xs], rfl⟩)
        (fun b hb => by simp at hb)
      simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
    have hred : nf (.i L) ≠ .i L := by
      intro h
      have := hdec (.i S)
      rw [← he, h] at this
      omega
    exact ⟨nf, J, kS_not_noind, hsat, he, hred, hprod _ hred⟩
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases lt_trichotomy (gtrN (.i 1 : Tt)) (gtrN (.i 2 : Tt)) with h | h | h
  · obtain ⟨nf, J, h⟩ := key 2 1 (by decide) (by decide) (by decide) h
    exact ⟨2, 1, nf, J, h⟩
  · exact absurd (GT.i.inj (gtrN_inj h)) h12
  · obtain ⟨nf, J, h⟩ := key 1 2 (by decide) (by decide) (by decide) h
    exact ⟨1, 2, nf, J, h⟩

/-! ## With Hyper -/

abbrev KAt2 := KA (Fin 1) (Fin 2) (Fin 1) (Fin 3)
abbrev KCt2 := KC (Fin 1) (Fin 2) (Fin 1) (Fin 3)

/-- The state with `C = 0`, `B = 1`. -/
def xs2 (L S : Fin 3) : List KAt2 :=
  [.a (.r 0 (.i 0) (.i L)), .a (.r 0 (.i 0) (.i S)), .a (.c 0 (.i L)), .a (.c 0 (.i S)),
    .a (.c 1 (.i L)), .a (.c 1 (.i S)), .e (.i L) (.i S)]

def kS2 (L S : Fin 3) : Finset KCt2 := ((xs2 L S).map (fun x => (⟨∅, {x}⟩ : KCt2))).toFinset

theorem kS2_mem {L S : Fin 3} {c : KCt2} : c ∈ kS2 L S ↔ ∃ x ∈ xs2 L S, c = ⟨∅, {x}⟩ := by
  simp only [kS2, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- The ontology clause `C(x) → B(x)`. -/
def O2 : List (OClauseE (Fin 1) (Fin 2) (Fin 1)) := [⟨[.cx 0], [.cx 1], [], []⟩]

theorem unit_max2 {tr : Tt → ℕ} {lr : Bool × EqPred.MA Tt (GP (Fin 2) (Fin 1) (Fin 3)) → ℕ} {x y : KAt2}
    {b : Bool} (h : IsMaxKC tr lr (⟨∅, {x}⟩ : KCt2) (b, y)) : b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

theorem kS2_shape {L S : Fin 3} (hLS : gtrN (.i S : Tt) < gtrN (.i L : Tt)) : KShapeN gtrN (kS2 L S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := kS2_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := kS2_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := kS2_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h | h <;> cases h
    exact hLS
  · intro h
    obtain ⟨y, -, hy⟩ := kS2_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem kS2_closed {L S : Fin 3} (hL0 : L ≠ 0) (hLS : L ≠ S)
    {lr : Bool × EqPred.MA Tt (GP (Fin 2) (Fin 1) (Fin 3)) → ℕ} : KClosedC gtrN lr (kS2 L S) := by
  have hmem : ∀ x ∈ xs2 L S, (⟨∅, {x}⟩ : KCt2) ∈ kS2 L S := fun x hx => kS2_mem.2 ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := kS2_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := kS2_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max2 hM₀
    obtain ⟨-, h2⟩ := unit_max2 hM
    simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := kS2_mem.1 h
    exact absurd (unit_max2 hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := kS2_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max2 hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := kS2_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := kS2_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max2 hM₀
    obtain ⟨-, hxy⟩ := unit_max2 hM
    simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h | h | h | h <;> cases h
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) (.i S))}⟩, hmem _ (by simp [xs2]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, Ne.symm hL0]
    · exfalso; simp only [OnS, GT.i.injEq] at hon
      rcases hon with h | h
      · exact hL0 h.symm
      · exact hLS h.symm
    · refine ⟨⟨∅, {.a (.c 0 (.i S))}⟩, hmem _ (by simp [xs2]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG]
    · exfalso; simp only [OnS, GT.i.injEq] at hon; exact hLS hon.symm
    · refine ⟨⟨∅, {.a (.c 1 (.i S))}⟩, hmem _ (by simp [xs2]), by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG]
    · exfalso; simp only [OnS, GT.i.injEq] at hon; exact hLS hon.symm

/-- KM's Hyper at the individuals: `C(o)` gives `B(o)`. -/
theorem kS2_hyp {L S : Fin 3} {lr : Bool × EqPred.MA Tt (GP (Fin 2) (Fin 1) (Fin 3)) → ℕ} :
    KHypClosed gtrN lr O2 (kS2 L S) := by
  intro o oc hoc σ prem hpre _
  simp only [O2, List.mem_singleton] at hoc
  subst hoc
  obtain ⟨hp, hsm⟩ := hpre (.cx 0) (by simp)
  obtain ⟨y, hy, hye⟩ := kS2_mem.1 hp
  have h1 := hsm.1
  rw [hye] at h1
  simp only [instG, Finset.mem_singleton] at h1
  subst h1
  simp only [xs2, List.mem_cons, List.not_mem_nil, or_false] at hy
  have hB : (⟨∅, {.a (.c 1 (.i o))}⟩ : KCt2) ∈ kS2 L S := by
    rcases hy with h | h | h | h | h | h | h <;> cases h
    · exact kS2_mem.2 ⟨_, by simp [xs2], rfl⟩
    · exact kS2_mem.2 ⟨_, by simp [xs2], rfl⟩
  refine ⟨_, hB, by simp, ?_⟩
  intro z hz
  simp only [Finset.mem_singleton] at hz
  subst hz
  simp [hypResK, instG]

/-- The old hypothesis "no two individuals merged" fails on this state. -/
theorem kS2_not_noind {L S : Fin 3} : ¬ GroundEqRole.NoIndK (kS2 L S) := fun h =>
  h _ (kS2_mem.2 ⟨.e (.i L) (.i S), by simp [xs2], rfl⟩) L (.i S) (by simp)

open GroundEqNHyp in
/-- **`km_geq_hyperN` applies to a state with a merge**: the two individuals
denote one element, a representative, and `C(x) → B(x)` holds there. -/
theorem nv_km_geq_hyperN :
    ∃ (L S : Fin 3) (nf : Tt → Tt) (J : GA (Fin 1) (Fin 2) (Fin 1) (Fin 3) → Prop)
      (hid : ∀ u, nf (nf u) = nf u),
      ¬ GroundEqRole.NoIndK (kS2 L S) ∧ gindN hid L = gindN hid S ∧
      ∃ b, (gindN hid L).1 = .i b ∧ nf (.i b) = .i b ∧ (gIN J hid).conc 1 (gindN hid b) := by
  have key : ∀ L S : Fin 3, L ≠ 0 → L ≠ S → gtrN (.i S : Tt) < gtrN (.i L : Tt) →
      ∃ (nf : Tt → Tt) (J : GA (Fin 1) (Fin 2) (Fin 1) (Fin 3) → Prop) (hid : ∀ u, nf (nf u) = nf u),
        ¬ GroundEqRole.NoIndK (kS2 L S) ∧ gindN hid L = gindN hid S ∧
        ∃ b, (gindN hid L).1 = .i b ∧ nf (.i b) = .i b ∧ (gIN J hid).conc 1 (gindN hid b) := by
    intro L S hL0 hLS hlt
    obtain ⟨nf, J, hid, hsat, hrep, hhyp⟩ := km_geq_hyperN (F := Fin 1) (Con := Fin 2) (Rol := Fin 1)
      glrS_ord gtrN_low glrS_sym (kS2_closed hL0 hLS) kS2_hyp (kS2_shape hlt)
      (fun oc hoc a ha => by
        simp only [O2, List.mem_singleton] at hoc; subst hoc
        simp only [List.mem_singleton] at ha; subst ha; rfl)
    have he : nf (.i L) = nf (.i S) := by
      obtain ⟨y, hy, hyt⟩ := hsat _ (kS2_mem.2 ⟨.e (.i L) (.i S), by simp [xs2], rfl⟩)
        (fun b hb => by simp at hb)
      simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
    have hg : gindN hid L = gindN hid S := Subtype.ext he
    obtain ⟨b, hb, hbr⟩ := hrep L
    -- `C` holds at the element: the unit `C(L)`
    have hC : (gIN J hid).conc 0 (gindN hid b) := by
      obtain ⟨y, hy, hyt⟩ := hsat _ (kS2_mem.2 ⟨.a (.c 0 (.i L)), by simp [xs2], rfl⟩)
        (fun b hb => by simp at hb)
      simp only [Finset.mem_singleton] at hy; subst hy
      show J (.c 0 (nf (.i b)))
      rw [hbr, ← hb]; exact hyt
    have := hhyp b hbr _ (List.mem_singleton.2 rfl) (fun _ => gindN hid b)
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hC)
    simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false,
      or_false] at this
    exact ⟨nf, J, hid, kS2_not_noind, hg, b, hb, hbr, this⟩
  rcases lt_trichotomy (gtrN (.i 1 : Tt)) (gtrN (.i 2 : Tt)) with h | h | h
  · obtain ⟨nf, J, hid, h⟩ := key 2 1 (by decide) (by decide) h
    exact ⟨2, 1, nf, J, hid, h⟩
  · exact absurd (GT.i.inj (gtrN_inj h)) (by decide)
  · obtain ⟨nf, J, hid, h⟩ := key 1 2 (by decide) (by decide) h
    exact ⟨1, 2, nf, J, hid, h⟩

end ContextCalculus.CBAlg.GroundEqN.NV
