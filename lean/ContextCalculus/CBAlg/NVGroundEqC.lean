import ContextCalculus.CBAlg.GroundEqC
import ContextCalculus.CBAlg.NVGroundEq

/-!
# Non-vacuity of `GroundEqC`

KM's ground state after Hyper, Eq and Hyper again for (probe
`s37_probes/x1`, shortened) `A ⊑ ∃t⁻.B` at `o` giving `t(f(o), o)`, the
merge `f(o) ≈ a`, Eq giving `t(a, o)`, and `∃t.C ⊑ D` with `C(o)` giving
`D(a)`; individuals `a = 0 < o = 1`.  KM stores one atom `t(a, o)`, ranked
at `max(a, o) = o`; its canonical encoding is `out t a (o)`, and Eq into the
encoding `inn t o (f(o))` re-encodes the rewritten atom to exactly that form
(`nv_reencode`: `inn t o (a)` would sit at `a`, below KM's level).

The five unit clauses are closed under KM's Eq (`kS_closedC`), KM's Hyper
(`kS_hyp`) and have the shape (`kS_shapeC`); **`nv_km_geq_hyper`**: the
model merges `f(o)` into `a`, has `t(a, o)`, `C(o)` and `D(a)`, and the
clause `t(x, z) ∧ C(z) → D(x)` holds at `a` by `km_geq_hyper`.
-/

namespace ContextCalculus.CBAlg.GroundEqC.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEq.NV GroundEqKM GroundEqC

abbrev KAt := KA (Fin 1) (Fin 2) (Fin 1) (Fin 2)

def fo : T := .f 0 1

def xs : List KAt :=
  [.a (.r 0 fo (.i 1)), .a (.r 0 (.i 0) (.i 1)), .a (.c 0 (.i 1)), .a (.c 1 (.i 0)), .e fo (.i 0)]

/-- KM's ground state: five unit clauses. -/
def KS : Finset (KC (Fin 1) (Fin 2) (Fin 1) (Fin 2)) :=
  (xs.map (fun x => (⟨∅, {x}⟩ : KC _ _ _ _))).toFinset

theorem KS_mem {c : KC (Fin 1) (Fin 2) (Fin 1) (Fin 2)} : c ∈ KS ↔ ∃ x ∈ xs, c = ⟨∅, {x}⟩ := by
  simp only [KS, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem glow : IndLow gtr := fun o k o' => by simp only [gtr]; omega

/-- **Eq re-encodes**: Eq of `f(o) ≈ a` into `inn t o (f(o))` gives the
canonical `out t a (o)`, not `inn t o (a)`. -/
theorem nv_reencode :
    supRC (cnG gtr) (⟨∅, {.e fo (.i 0)}⟩ : GEC (Fin 1) (Fin 2) (Fin 1) (Fin 2))
      ⟨∅, {.p (.inn 0 1) fo}⟩ fo (.i 0) (.inn 0 1) =
      ⟨∅, {.p (.out 0 0) (.i 1)}⟩ := by decide

theorem kS_shapeC : KShape gtr KS := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := KS_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := KS_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := KS_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h <;> cases h
    decide
  · intro c hc o t hx
    obtain ⟨y, hy, rfl⟩ := KS_mem.1 hc
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h <;> cases h
  · intro h
    obtain ⟨y, -, hy⟩ := KS_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem unit_isMaxC {x y : KAt} {b : Bool}
    (h : IsMaxKC gtr glr2 (⟨∅, {x}⟩ : KC _ _ _ _) (b, y)) : b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

theorem kS_closedC : KClosedC gtr glr2 KS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := KS_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMaxC hM₀
    obtain ⟨-, h2⟩ := unit_isMaxC hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := KS_mem.1 h
    exact absurd (unit_isMaxC hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMaxC hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := KS_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMaxC hM₀
    obtain ⟨-, hxy⟩ := unit_isMaxC hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h | h <;> cases h
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) (.i 1))}⟩, KS_mem.2 ⟨_, by simp [xs], rfl⟩, by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, fo]
    · simp [OnS, fo] at hon
    · simp [OnS, fo] at hon
    · simp [OnS, fo] at hon

theorem kS_hyp : KHypClosed gtr glr2 O2 KS := by
  intro o oc hoc σ prem h _
  simp only [O2, List.mem_singleton] at hoc
  subst hoc
  have hR := h (.out 0 (.z 0)) (by simp)
  have hC := h (.cn 0 (.z 0)) (by simp)
  obtain ⟨x1, hx1, e1⟩ := KS_mem.1 hR.1
  obtain ⟨x2, hx2, e2⟩ := KS_mem.1 hC.1
  have p1 := hR.2.1
  have p2 := hC.2.1
  rw [e1] at p1
  rw [e2] at p2
  simp only [Finset.mem_singleton, instG] at p1 p2
  simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
  have hσ : σ 0 = .i 1 := by
    rcases hx2 with rfl | rfl | rfl | rfl | rfl <;> simp_all [fo]
  rw [hσ] at p1
  have ho : o = 0 := by
    rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> simp [fo] at p1 <;> exact p1
  subst ho
  refine ⟨⟨∅, {.a (.c 1 (.i 0))}⟩, KS_mem.2 ⟨_, by simp [xs], rfl⟩, by simp, ?_⟩
  intro z hz
  rw [Finset.mem_singleton] at hz; subst hz
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [instG]))

/-- **Steps 1–2 on KM's state with one atom `t(a, o)`**: the model merges
`f(o)` into `a`, has `t(a, o)` and `C(o)`, and the Hyper clause
`t(x, z) ∧ C(z) → D(x)` holds at `a`, giving `D(a)`. -/
theorem nv_km_geq_hyper : ∃ (nf : T → T) (J : Q2 → T → Prop) (hid : ∀ u, nf (nf u) = nf u)
    (hfix : ∀ o, nf (.i o) = .i o),
    nf fo = .i 0 ∧ (gIC gtr J hid).role 0 (gind hfix 0) (gind hfix 1) ∧
      (gIC gtr J hid).conc 0 (gind hfix 1) ∧ (gIC gtr J hid).conc 1 (gind hfix 0) := by
  obtain ⟨nf, J, hid, hfix, hKS, hO⟩ := km_geq_hyper gS2_ord glow kS_closedC kS_hyp kS_shapeC
    (fun oc hoc a ha => by
      simp only [O2, List.mem_singleton] at hoc; subst hoc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl)
  have unit : ∀ x ∈ xs, holdsK (gIC gtr J hid) (gind hfix) x := by
    intro x hx
    obtain ⟨y, hy, hyt⟩ := hKS ⟨∅, {x}⟩ (KS_mem.2 ⟨x, hx, rfl⟩) (by simp)
    simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
  have hE : nf fo = .i 0 := by
    have h := unit (.e fo (.i 0)) (by simp [xs])
    have h' := congrArg Subtype.val h
    rw [evG_gIC hid hfix, evG_gIC hid hfix, hfix] at h'
    exact h'
  have hR : (gIC gtr J hid).role 0 (gind hfix 0) (gind hfix 1) :=
    unit (.a (.r 0 (.i 0) (.i 1))) (by simp [xs])
  have hC : (gIC gtr J hid).conc 0 (gind hfix 1) := unit (.a (.c 0 (.i 1))) (by simp [xs])
  refine ⟨nf, J, hid, hfix, hE, hR, hC, ?_⟩
  rcases hO 0 _ (List.mem_singleton_self _) (fun _ => gind hfix 1) (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hR
      · exact hC) with ⟨a, ha, h⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
  · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp at hq
  · simp at hq

end ContextCalculus.CBAlg.GroundEqC.NV
