import ContextCalculus.KoncludeHT.Classification

/-!
# Absorption: from a source TBox to the Konclude terminology

A concrete preprocessing function `absorb` with its correctness proof
(`absorb_faithful`).  It mirrors the absorption shapes of the port's
terminology builder (`encode_source_subclass`, `full_absorption_trigger`,
`role_domain_trigger`, `install_resolved_top_gci` in `bridge.rs`):

* a conjunction of named classes on the left (one class is the special case
  of a `CCSUB` lazy unfolding) becomes an implication rule triggered by
  those classes (binary absorption, `CCIMPLTRIG`);
* `∃R.⊤ ⊑ C` becomes a domain concept of `R` (stored on the role);
* `∃R.A ⊑ C` becomes `A ⊑ ∀R⁻.C` (role absorption);
* `⊤ ⊑ C` and every other left side become a rule on TOP, the latter as
  `¬L ⊔ C` (the non-absorbable GCI fallback);
* every GCI `L ⊑ A` with a named right side also yields the negative
  unfolding `¬A ⇒ ¬L` (a sound rule the canonical model does not need).

`closure` builds a closure list for the terminology and the query classes and
`closure_closed` proves it closed.  With them the classification theorems
hold unconditionally for every ALCHI TBox (`bridge_classification_exact`).
-/

namespace ContextCalculus.KoncludeHT

/-- The named classes of a conjunction of named classes. -/
def atomConj : Concept → Option (List Nat)
  | .atom a => some [a]
  | .and c d =>
      match atomConj c, atomConj d with
      | some l, some m => some (l ++ m)
      | _, _ => none
  | _ => none

theorem atomConj_sat {D : Type} (I : Interp D) :
    ∀ {c : Concept} {l : List Nat}, atomConj c = some l →
      ∀ x, (I.sat c x ↔ ∀ a ∈ l, I.atom a x)
  | .atom a, l, h, x => by
      simp [atomConj] at h; subst h; simp [Interp.sat]
  | .and c d, l, h, x => by
      simp only [atomConj] at h
      split at h
      · rename_i l₁ m₁ h₁ h₂
        cases h
        rw [Interp.sat, atomConj_sat I h₁ x, atomConj_sat I h₂ x]
        simp only [List.mem_append]
        constructor
        · rintro ⟨h1, h2⟩ a (ha | ha)
          · exact h1 a ha
          · exact h2 a ha
        · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
      · cases h
  | .top, _, h, _ => by simp [atomConj] at h
  | .bottom, _, h, _ => by simp [atomConj] at h
  | .not _, _, h, _ => by simp [atomConj] at h
  | .or _ _, _, h, _ => by simp [atomConj] at h
  | .some _ _, _, h, _ => by simp [atomConj] at h
  | .all _ _, _, h, _ => by simp [atomConj] at h

/-- The primary rule of a GCI: an absorbed local rule or a domain rule. -/
def primary (g : GCI) : LRule ⊕ DomainRule :=
  match atomConj g.lhs with
  | some l => .inl ⟨l.map posA, ⟨g.rhs, false⟩⟩
  | none =>
      match g.lhs with
      | .top => .inl ⟨[], ⟨g.rhs, false⟩⟩
      | .some r .top => .inr ⟨r, ⟨g.rhs, false⟩⟩
      | .some r (.atom a) => .inl ⟨[posA a], ⟨.all r.inverse g.rhs, false⟩⟩
      | lhs => .inl ⟨[], ⟨.or (.not lhs) g.rhs, false⟩⟩

/-- The negative unfolding of a GCI with a named right side. -/
def negative (g : GCI) : List LRule :=
  match g.rhs with
  | .atom a => [⟨[negA a], ⟨g.lhs, true⟩⟩]
  | _ => []

def gciRules (g : GCI) : List LRule :=
  (match primary g with
    | .inl ρ => [ρ]
    | .inr _ => []) ++ negative g

def gciDomains (g : GCI) : List DomainRule :=
  match primary g with
  | .inl _ => []
  | .inr δ => [δ]

/-- The absorbed terminology of a source TBox. -/
def absorb (O : TBox) : Terminology where
  rules := O.gcis.flatMap gciRules
  domains := O.gcis.flatMap gciDomains
  rias := O.rias
  trans := O.trans

section Faithful

variable {D : Type} (I : Interp D)

theorem primary_cases (g : GCI) :
    (∃ l, atomConj g.lhs = some l ∧ primary g = .inl ⟨l.map posA, ⟨g.rhs, false⟩⟩) ∨
    (g.lhs = .top ∧ primary g = .inl ⟨[], ⟨g.rhs, false⟩⟩) ∨
    (∃ r, g.lhs = .some r .top ∧ primary g = .inr ⟨r, ⟨g.rhs, false⟩⟩) ∨
    (∃ r a, g.lhs = .some r (.atom a) ∧
      primary g = .inl ⟨[posA a], ⟨.all r.inverse g.rhs, false⟩⟩) ∨
    primary g = .inl ⟨[], ⟨.or (.not g.lhs) g.rhs, false⟩⟩ := by
  rcases g with ⟨lhs, rhs⟩
  rcases Option.eq_none_or_eq_some (atomConj lhs) with hl | ⟨l, hl⟩
  case inr => exact Or.inl ⟨l, hl, by simp [primary, hl]⟩
  case inl =>
    right
    cases lhs with
    | top => exact Or.inl ⟨rfl, by simp [primary, hl]⟩
    | some r c =>
        cases c with
        | top => exact Or.inr (Or.inl ⟨r, rfl, by simp [primary, hl]⟩)
        | atom a => exact Or.inr (Or.inr (Or.inl ⟨r, a, rfl, by simp [primary, hl]⟩))
        | _ => exact Or.inr (Or.inr (Or.inr (by simp [primary, hl])))
    | _ => exact Or.inr (Or.inr (Or.inr (by simp [primary, hl])))

theorem primary_sound (g : GCI) (hg : ∀ x, I.sat g.lhs x → I.sat g.rhs x) :
    (∀ ρ, primary g = .inl ρ → I.modelsRule ρ) ∧
    (∀ δ, primary g = .inr δ → I.modelsDomain δ) := by
  rcases primary_cases g with ⟨l, hl, hp⟩ | ⟨hl, hp⟩ | ⟨r, hl, hp⟩ | ⟨r, a, hl, hp⟩ | hp <;>
    rw [hp] <;> refine ⟨fun ρ h => ?_, fun δ h => ?_⟩ <;> cases h
  · intro x hx
    simp only [Interp.satSC_pos]
    apply hg
    rw [atomConj_sat I hl x]
    intro a ha
    simpa [posA] using hx (posA a) (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro x _; simpa using hg x (by rw [hl]; trivial)
  · intro x y hxy
    simpa using hg x (by rw [hl]; exact ⟨y, hxy, trivial⟩)
  · intro x hx
    simp only [Interp.satSC_pos, Interp.sat]
    intro y hy
    apply hg y
    rw [hl]
    refine ⟨x, (I.rel_inverse r x y).1 hy, ?_⟩
    simpa [posA] using hx (posA a) (by simp)
  · intro x _
    simp only [Interp.satSC_pos, Interp.sat]
    by_cases h : I.sat g.lhs x
    · exact Or.inr (hg x h)
    · exact Or.inl h

theorem primary_complete (g : GCI)
    (hr : ∀ ρ, primary g = .inl ρ → ρ.PosTrig → I.modelsRule ρ)
    (hd : ∀ δ, primary g = .inr δ → I.modelsDomain δ) :
    ∀ x, I.sat g.lhs x → I.sat g.rhs x := by
  intro x hx
  rcases primary_cases g with ⟨l, hl, hp⟩ | ⟨hl, hp⟩ | ⟨r, hl, hp⟩ | ⟨r, a, hl, hp⟩ | hp
  · have := hr _ hp (by intro t ht; obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht; exact ⟨a, rfl⟩)
    have h := this x (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      simpa [posA] using (atomConj_sat I hl x).1 hx a ha)
    simpa using h
  · simpa using hr _ hp (by simp [LRule.PosTrig]) x (by simp)
  · rw [hl] at hx
    obtain ⟨y, hxy, _⟩ := hx
    simpa using hd _ hp x y hxy
  · rw [hl] at hx
    obtain ⟨y, hxy, hy⟩ := hx
    have := hr _ hp (by intro t ht; simp at ht; subst ht; exact ⟨a, rfl⟩) y
      (by intro t ht; simp at ht; subst ht; simpa [posA] using hy)
    simp only [Interp.satSC_pos, Interp.sat] at this
    exact this x ((I.rel_inverse r y x).2 hxy)
  · have := hr _ hp (by simp [LRule.PosTrig]) x (by simp)
    simp only [Interp.satSC_pos, Interp.sat] at this
    rcases this with h | h
    · exact absurd hx h
    · exact h

theorem negative_sound (g : GCI) (hg : ∀ x, I.sat g.lhs x → I.sat g.rhs x) :
    ∀ ρ ∈ negative g, I.modelsRule ρ := by
  unfold negative
  split
  · rename_i a h
    intro ρ hρ
    simp at hρ; subst hρ
    intro x hx
    have hna := hx (negA a) (by simp)
    simp only [negA, Interp.satSC_neg] at hna
    simp only [Interp.satSC_neg]
    intro hl
    have := hg x hl
    rw [h] at this
    exact hna this
  · simp

end Faithful

/-- **Correctness of absorption.** -/
theorem absorb_faithful (O : TBox) : Faithful (absorb O) O where
  sound := by
    intro D I hO
    refine ⟨?_, ?_, hO.2.1, hO.2.2⟩
    · intro ρ hρ
      obtain ⟨g, hg, hρ⟩ := List.mem_flatMap.1 hρ
      have hgs := hO.1 g hg
      unfold gciRules at hρ
      rcases List.mem_append.1 hρ with hρ | hρ
      · split at hρ
        · rename_i ρ' h
          simp at hρ; subst hρ
          exact (primary_sound I g hgs).1 _ h
        · simp at hρ
      · exact negative_sound I g hgs ρ hρ
    · intro δ hδ
      obtain ⟨g, hg, hδ⟩ := List.mem_flatMap.1 hδ
      unfold gciDomains at hδ
      split at hδ
      · simp at hδ
      · rename_i δ' h
        simp at hδ; subst hδ
        exact (primary_sound I g (hO.1 g hg)).2 _ h
  complete := by
    intro D I hT
    refine ⟨?_, hT.2.2.1, hT.2.2.2⟩
    intro g hg
    apply primary_complete I g
    · intro ρ h hpos
      apply hT.1 ρ _ hpos
      refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
      unfold gciRules
      rw [h]
      simp
    · intro δ h
      apply hT.2.1 δ
      refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
      unfold gciDomains
      rw [h]
      simp

end ContextCalculus.KoncludeHT
