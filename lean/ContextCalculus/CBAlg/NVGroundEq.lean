import ContextCalculus.CBAlg.GroundEq

/-!
# Non-vacuity of `GroundEq`

The ground context of `A ⊑ ∃r.B`, `A ⊑ ≤ 1 r.B`, `A(a)`, `r(a, b)`, `B(b)`
after Hyper and Eq: `→ r(a, f(a))`, `→ B(f(a))`, `→ r(a, b)`, `→ B(b)` and
the `≤ 1` instance `→ f(a) ≈ b` (probe `s37_probes/e1`).  It meets every
hypothesis of `ground_eq_model` (`gS_ord`, `gS_closed`, …), and the model
**merges the Skolem successor into the individual** (`nv_ground_merge`:
`nf (f(a)) = b`), which no copy or shrink model of the earlier sessions can
do (section 4.35, item 35).
-/

namespace ContextCalculus.CBAlg.GroundEq.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred GroundEq

abbrev T := GT (Fin 1) (Fin 2)
abbrev Q := GP (Fin 1) (Fin 1) (Fin 2)

instance : Fintype Q :=
  Fintype.ofEquiv (Fin 1 ⊕ (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2) ⊕ Unit)
    { toFun := fun x => match x with
        | .inl B => .c B
        | .inr (.inl (R, o)) => .out R o
        | .inr (.inr (.inl (R, o))) => .inn R o
        | .inr (.inr (.inr _)) => .junk
      invFun := fun q => match q with
        | .c B => .inl B
        | .out R o => .inr (.inl (R, o))
        | .inn R o => .inr (.inr (.inl (R, o)))
        | .junk => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with B | ⟨R, o⟩ | ⟨R, o⟩ | u <;> rfl
      right_inv := fun q => by cases q <;> rfl }

def gtr : T → ℕ
  | .i o => o.val
  | .f _ o => 2 + o.val

def code : Q → ℕ
  | .c _ => 0
  | .out _ o => 1 + o.val
  | .inn _ o => 3 + o.val
  | .junk => 5

def glr : Bool × MA T Q → ℕ
  | (b, .e a c) => 20 * gtr a + (if b then 0 else 5) + gtr c
  | (_, .p q u) => 20 * gtr u + 10 + code q

theorem gS_ord : EqPred.OrdOK gtr glr := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try unfold flr)
  all_goals (try unfold glr)
  all_goals decide +kernel

def a : T := .i 0
def b : T := .i 1
def fa : T := .f 0 0

def gS : Finset (GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)) :=
  {⟨∅, {.p (.out 0 0) fa}⟩, ⟨∅, {.p (.c 0) fa}⟩, ⟨∅, {.p (.out 0 0) b}⟩, ⟨∅, {.p (.c 0) b}⟩,
    ⟨∅, {.e fa b}⟩}

theorem gS_neg {c : GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)} (hc : c ∈ gS) : c.neg = ∅ := by
  simp only [gS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gS_e {c : GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)} (hc : c ∈ gS) {s t : T}
    (h : MA.e s t ∈ c.pos) : s = fa ∧ t = b ∧ c = ⟨∅, {.e fa b}⟩ := by
  simp only [gS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at h
  exact ⟨h.1, h.2, rfl⟩

theorem gS_p {c : GEC (Fin 1) (Fin 1) (Fin 1) (Fin 2)} (hc : c ∈ gS) {q : Q}
    (h : MA.p q fa ∈ c.pos) :
    (q = .out 0 0 ∧ c = ⟨∅, {.p (.out 0 0) fa}⟩) ∨ (q = .c 0 ∧ c = ⟨∅, {.p (.c 0) fa}⟩) := by
  simp only [gS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [fa, b] at h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

theorem gS_closed : EqPred.Closed gtr glr gS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    have e₀ := gS_e h₀ ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have e := gS_e h ((mem_mlits.1 hM.1).resolve_right (by simp)).2
    exact absurd (e.2.1.trans e₀.2.1.symm) hne
  · intro c₀ h₀ c h s t u hM₀ hM
    have hn := ((mem_mlits.1 hM.1).resolve_left (by simp)).2
    rw [gS_neg h] at hn; simp at hn
  · intro c h s t t' hM ht' hne
    have e := gS_e h ((mem_mlits.1 hM.1).resolve_right (by simp)).2
    have e' := gS_e h ht'
    exact absurd (e'.2.1.trans e.2.1.symm) hne
  · intro c₀ h₀ c h s t q hM₀ hM
    obtain ⟨rfl, rfl, rfl⟩ := gS_e h₀ ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    rcases gS_p h ((mem_mlits.1 hM.1).resolve_right (by simp)).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨⟨∅, {.p (.out 0 0) b}⟩, by simp [gS], by simp, by decide⟩
    · exact Or.inl ⟨⟨∅, {.p (.c 0) b}⟩, by simp [gS], by simp, by decide⟩

/-- **The model merges `f(a)` into `b`**, keeps both individuals, and has
`r(a, b)`, `B(b)`. -/
theorem nv_ground_merge : ∃ (nf : T → T) (J : Q → T → Prop),
    nf fa = b ∧ (∀ o, nf (.i o) = .i o) ∧ (gI nf J).role 0 a b ∧ (gI nf J).conc 0 b := by
  obtain ⟨nf, J, -, -, hfix, hsat, -⟩ := ground_eq_model gS_ord
    (fun c hc s t hst => by
      rw [gS_neg hc, Finset.empty_union] at hst
      obtain ⟨rfl, rfl, -⟩ := gS_e hc hst; decide)
    (fun c hc q u h => by rw [gS_neg hc] at h; simp at h)
    gS_closed (by decide)
    (fun c hc o t h => by obtain ⟨h1, -, -⟩ := gS_e hc h; cases h1)
  have h5 := hsat ⟨∅, {.e fa b}⟩ (by simp [gS]) (by simp)
  have h3 := hsat ⟨∅, {.p (.out 0 0) b}⟩ (by simp [gS]) (by simp)
  have h4 := hsat ⟨∅, {.p (.c 0) b}⟩ (by simp [gS]) (by simp)
  obtain ⟨x5, hx5, ht5⟩ := h5
  obtain ⟨x3, hx3, ht3⟩ := h3
  obtain ⟨x4, hx4, ht4⟩ := h4
  simp only [Finset.mem_singleton] at hx5 hx3 hx4
  subst hx5 hx3 hx4
  have hb : nf b = b := hfix 1
  refine ⟨nf, J, ?_, hfix, ?_, ?_⟩
  · have : nf fa = nf b := ht5
    rw [this, hb]
  · have := role_of_out (nf := nf) (J := J) ht3
    rw [hb] at this; exact this
  · show J (.c 0) b
    have : J (.c 0) (nf b) := ht4
    rwa [hb] at this

end ContextCalculus.CBAlg.GroundEq.NV
