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

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred GroundEq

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
theorem nv_ground_merge : ∃ (nf : T → T) (J : Q → T → Prop) (hid : ∀ u, nf (nf u) = nf u)
    (hfix : ∀ o, nf (.i o) = .i o),
    nf fa = b ∧ (gI J hid).role 0 (gind hfix 0) (gind hfix 1) ∧ (gI J hid).conc 0 (gind hfix 1) := by
  obtain ⟨nf, J, hid, -, hfix, hsat, -⟩ := ground_eq_model gS_ord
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
  refine ⟨nf, J, hid, hfix, ?_, ?_, ?_⟩
  · have : nf fa = nf b := ht5
    rw [this, hb]
  · have : J (.out 0 0) (nf b) := ht3
    rw [hb] at this
    exact Or.inl ⟨0, rfl, this⟩
  · have : J (.c 0) (nf b) := ht4
    rw [hb] at this; exact this


/-! ## Step 2: Hyper reads the encoding that Eq produces -/

abbrev Q2 := GP (Fin 2) (Fin 1) (Fin 2)

instance : Fintype Q2 :=
  Fintype.ofEquiv (Fin 2 ⊕ (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2) ⊕ Unit)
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

def code2 : Q2 → ℕ
  | .c B => B.val
  | .out _ o => 2 + o.val
  | .inn _ o => 4 + o.val
  | .junk => 6

def glr2 : Bool × MA T Q2 → ℕ
  | (b, .e a c) => 20 * gtr a + (if b then 0 else 5) + gtr c
  | (_, .p q u) => 20 * gtr u + 10 + code2 q

theorem gS2_ord : EqPred.OrdOK gtr glr2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try unfold flr)
  all_goals (try unfold glr2)
  all_goals decide +kernel

/-- `∃t.C ⊑ D` as `t(x, z) ∧ C(z) → D(x)`. -/
def O2 : List (OClauseE (Fin 1) (Fin 2) (Fin 1)) := [⟨[.out 0 (.z 0), .cn 0 (.z 0)], [.cx 1], [], []⟩]

/-- The ground context after Eq turned `t(f(o), o)` into `t(a, o)`, which is
stored with `o` fixed (`inn t o (a)`), with `C(o)` and the Hyper conclusion
`D(a)` (`a = 0`, `o = 1`). -/
def gS2 : Finset (GEC (Fin 1) (Fin 2) (Fin 1) (Fin 2)) :=
  {⟨∅, {.p (.inn 0 1) (.i 0)}⟩, ⟨∅, {.p (.c 0) (.i 1)}⟩, ⟨∅, {.p (.c 1) (.i 0)}⟩}

theorem gS2_unit {c : GEC (Fin 1) (Fin 2) (Fin 1) (Fin 2)} (hc : c ∈ gS2) :
    c.neg = ∅ ∧ ∃ m, c.pos = {m} ∧
      (m = .p (.inn 0 1) (.i 0) ∨ m = .p (.c 0) (.i 1) ∨ m = .p (.c 1) (.i 0)) := by
  simp only [gS2, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp

theorem gS2_closed : EqPred.Closed gtr glr2 gS2 := by
  have noe : ∀ c ∈ gS2, ∀ s t, MA.e s t ∉ c.pos := by
    intro c hc s t h
    obtain ⟨-, m, hm, hm'⟩ := gS2_unit hc
    rw [hm, Finset.mem_singleton] at h
    rcases hm' with rfl | rfl | rfl <;> cases h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀; exact absurd ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2 (noe c₀ h₀ s t)
  · intro c₀ h₀ c h s t u hM₀; exact absurd ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2 (noe c₀ h₀ s t)
  · intro c h s t t' hM; exact absurd ((mem_mlits.1 hM.1).resolve_right (by simp)).2 (noe c h s t)
  · intro c₀ h₀ c h s t q hM₀; exact absurd ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2 (noe c₀ h₀ s t)

theorem gS2_hyp : HypClosed gtr glr2 O2 gS2 := by
  intro o oc hoc σ prem pick h
  simp only [O2, List.mem_singleton] at hoc
  subst hoc
  have hC := h (.cn 0 (.z 0)) (by simp)
  have hR := h (.out 0 (.z 0)) (by simp)
  have hpos : ∀ a, prem a ∈ gS2 → pick a ∈ (prem a).pos →
      pick a = .p (.inn 0 1) (.i 0) ∨ pick a = .p (.c 0) (.i 1) ∨ pick a = .p (.c 1) (.i 0) := by
    intro a ha hp
    obtain ⟨-, m, hm, hm'⟩ := gS2_unit ha
    rw [hm, Finset.mem_singleton] at hp; rw [hp]; exact hm'
  have h1 := hpos _ hC.2.1 hC.2.2.1
  have h2 := hpos _ hR.2.1 hR.2.2.1
  have e1 := hC.1
  have e2 := hR.1
  simp only [instG] at e1 e2
  have hσ : σ 0 = .i 1 := by
    simp only [encS, Finset.mem_singleton] at e1
    rw [e1] at h1
    rcases h1 with h1 | h1 | h1 <;> simp_all
  rw [hσ] at e2
  have ho : o = 0 := by
    simp only [encS, Finset.mem_insert, Finset.mem_singleton] at e2
    rcases e2 with e2 | e2 <;> rw [e2] at h2 <;> rcases h2 with h2 | h2 | h2 <;> simp_all
  subst ho
  refine ⟨⟨∅, {.p (.c 1) (.i 0)}⟩, by simp [gS2], by simp, ?_⟩
  intro x hx
  rw [Finset.mem_singleton] at hx; subst hx
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [instG, encA]))

/-- **Step 2 applies, through the `inn` encoding**: in the model of `gS2`,
`t(a, o)` holds only because of the atom `inn t o (a)` that Eq produced, and
`geq_hyper` gives `D(a)`. -/
theorem nv_geq_hyper : ∃ (nf : T → T) (J : Q2 → T → Prop) (hid : ∀ u, nf (nf u) = nf u)
    (hfix : ∀ o, nf (.i o) = .i o),
    (gI J hid).role 0 (gind hfix 0) (gind hfix 1) ∧ (gI J hid).conc 0 (gind hfix 1) ∧
      (gI J hid).conc 1 (gind hfix 0) := by
  obtain ⟨nf, J, hid, -, hfix, hsat, hsupp⟩ := ground_eq_model gS2_ord
    (fun c hc s t hst => by
      obtain ⟨hn, m, hm, hm'⟩ := gS2_unit hc
      rw [hn, Finset.empty_union, hm, Finset.mem_singleton] at hst
      rcases hm' with rfl | rfl | rfl <;> cases hst)
    (fun c hc q u h => by rw [(gS2_unit hc).1] at h; simp at h)
    gS2_closed (by decide)
    (fun c hc o t h => by
      obtain ⟨-, m, hm, hm'⟩ := gS2_unit hc
      rw [hm, Finset.mem_singleton] at h
      rcases hm' with rfl | rfl | rfl <;> cases h)
  have h1 := hsat ⟨∅, {.p (.inn 0 1) (.i 0)}⟩ (by simp [gS2]) (by simp)
  have h2 := hsat ⟨∅, {.p (.c 0) (.i 1)}⟩ (by simp [gS2]) (by simp)
  obtain ⟨x1, hx1, ht1⟩ := h1
  obtain ⟨x2, hx2, ht2⟩ := h2
  simp only [Finset.mem_singleton] at hx1 hx2
  subst hx1 hx2
  have hR : (gI J hid).role 0 (gind hfix 0) (gind hfix 1) := by
    have : J (.inn 0 1) (nf (.i 0)) := ht1
    rw [hfix 0] at this
    exact Or.inr ⟨1, rfl, this⟩
  have hC : (gI J hid).conc 0 (gind hfix 1) := by
    have : J (.c 0) (nf (.i 1)) := ht2
    rw [hfix 1] at this; exact this
  refine ⟨nf, J, hid, hfix, hR, hC, ?_⟩
  have := geq_hyper hid hfix (S := gS2) (O := O2) hsat (fun q u h1 h2 => hsupp q u h1 h2) gS2_hyp
    (fun oc hoc a ha => by
      simp only [O2, List.mem_singleton] at hoc; subst hoc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl)
    0 _ (List.mem_singleton_self _) (fun j => gind hfix 1)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hR
      · exact hC)
  rcases this with ⟨a, ha, h⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
  · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp at hq
  · simp at hq

end ContextCalculus.CBAlg.GroundEq.NV
