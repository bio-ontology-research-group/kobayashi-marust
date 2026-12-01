import ContextCalculus.CBAlg.GroundEqKM
import ContextCalculus.CBAlg.NVGroundEq

/-!
# Non-vacuity of `GroundEqKM`

KM's ground state for `A ⊑ ∃r.B`, `A ⊑ ≤ 1 r.B`, `A(a)`, `r(a, b)`, `B(b)`
(probe `s37_probes/e1` without the clash): `→ r(a, f(a))`, `→ B(f(a))`,
`→ r(a, b)`, `→ B(b)`, `→ f(a) ≈ b`, with **one** atom `r(a, b)`.  Its
encodings (`r(a, b)` in both forms) are `kS`; KM's state is closed under its
rules (`kS_closed`) and of the right shape (`kS_shape`), `kS` is the set of
all its encodings (`kS_enc`), and `km_ground_eq_model` gives the model with
`f(a)` merged into `b` (`nv_km_merge`).
-/

namespace ContextCalculus.CBAlg.GroundEqKM.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred GroundEq
  GroundEq.NV GroundEqKM

abbrev KAt := KA (Fin 1) (Fin 1) (Fin 1) (Fin 2)

def xs : List KAt := [.a (.r 0 (.i 0) fa), .a (.c 0 fa), .a (.r 0 (.i 0) b), .a (.c 0 b), .e fa b]

/-- KM's ground state: five unit clauses. -/
def KS : Finset (KC (Fin 1) (Fin 1) (Fin 1) (Fin 2)) := (xs.map (fun x => (⟨∅, {x}⟩ : KC _ _ _ _))).toFinset

theorem KS_mem {c : KC (Fin 1) (Fin 1) (Fin 1) (Fin 2)} : c ∈ KS ↔ ∃ x ∈ xs, c = ⟨∅, {x}⟩ := by
  simp only [KS, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- The encodings. -/
def kS : Finset (GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)) :=
  insert ⟨∅, {.p (.inn 0 1) a}⟩ gS

theorem kS_shape : KShape gtr KS := by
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

theorem unit_isMax {x y : KAt} {b : Bool} (h : IsMaxK glr (⟨∅, {x}⟩ : KC _ _ _ _) (b, y)) :
    b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

theorem kS_closed : KClosed gtr glr KS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := KS_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMax hM₀
    obtain ⟨-, h2⟩ := unit_isMax hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := KS_mem.1 h
    exact absurd (unit_isMax hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMax hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := KS_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := KS_mem.1 h
    obtain ⟨-, rfl⟩ := unit_isMax hM₀
    obtain ⟨-, hxy⟩ := unit_isMax hM
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h | h <;> cases h
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) b)}⟩, KS_mem.2 ⟨_, by simp [xs], rfl⟩, by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, fa, b]
    · refine ⟨⟨∅, {.a (.c 0 b)}⟩, KS_mem.2 ⟨_, by simp [xs], rfl⟩, by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, fa, b]
    · simp [OnS, fa, b] at hon
    · simp [OnS, fa, b] at hon

theorem isEnc_unit {x : KAt} {mc : GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)}
    (h : IsEnc (⟨∅, {x}⟩ : KC _ _ _ _) mc) : ∃ m ∈ encK x, mc = ⟨∅, {m}⟩ := by
  obtain ⟨chn, chp, -, hp, hn, hpp⟩ := h
  refine ⟨chp x, hp x (by simp), ?_⟩
  cases mc; simp only at hn hpp; simp [hn, hpp]

theorem kS_enc : EncOf KS kS := by
  refine ⟨fun mc hmc => ?_, fun kc hkc mc hmc => ?_⟩
  · simp only [kS, gS, Finset.mem_insert, Finset.mem_singleton] at hmc
    have unit : ∀ x ∈ xs, ∀ m ∈ encK x, ∃ kc ∈ KS, IsEnc kc ⟨∅, {m}⟩ := fun x hx m hm =>
      ⟨⟨∅, {x}⟩, KS_mem.2 ⟨x, hx, rfl⟩, fun _ => m, fun _ => m, by simp, by simpa using hm,
        by simp, by simp⟩
    rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact unit (.a (.r 0 (.i 0) b)) (by simp [xs]) _ (by simp [encK, encS, a, b])
    · exact unit (.a (.r 0 (.i 0) fa)) (by simp [xs]) _ (by simp [encK, encS, fa])
    · exact unit (.a (.c 0 fa)) (by simp [xs]) _ (by simp [encK, encS, fa])
    · exact unit (.a (.r 0 (.i 0) b)) (by simp [xs]) _ (by simp [encK, encS, b])
    · exact unit (.a (.c 0 b)) (by simp [xs]) _ (by simp [encK, encS, b])
    · exact unit (.e fa b) (by simp [xs]) _ (by simp [encK])
  · obtain ⟨x, hx, rfl⟩ := KS_mem.1 hkc
    obtain ⟨m, hm, rfl⟩ := isEnc_unit hmc
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [encK, encS, fa, a, b, Finset.mem_insert, Finset.mem_singleton] at hm <;>
      (try rcases hm with rfl | rfl) <;> (try subst hm) <;> simp [kS, gS, fa, a, b]

/-- **KM's ground state merges `f(a)` into `b`** (through its encodings). -/
theorem nv_km_merge : ∃ (nf : T → T) (J : Q → T → Prop), nf fa = b ∧ (∀ o, nf (.i o) = .i o) := by
  obtain ⟨nf, J, -, -, hfix, hsat, -⟩ := km_ground_eq_model gS_ord
    (fun o k o' => by simp only [gtr]; omega) kS_closed kS_shape kS_enc
  obtain ⟨x, hx, hxt⟩ := hsat ⟨∅, {.e fa b}⟩ (by simp [kS, gS]) (by simp)
  simp only [Finset.mem_singleton] at hx; subst hx
  refine ⟨nf, J, ?_, hfix⟩
  have : nf fa = nf b := hxt
  rw [this]; exact hfix 1

end ContextCalculus.CBAlg.GroundEqKM.NV
