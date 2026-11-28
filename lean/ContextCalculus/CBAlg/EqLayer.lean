import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# The equational layer of the rewrite-system model

Completeness with equality (docs/CB-ALGORITHM-PROOF.md section 4.10) builds,
context by context, a rewrite system on the neighbour terms by going up the
term order.  At the step for a term `s`, the terms below `s` already have
their normal forms; what remains of a clause whose maximal literal is an
equation or inequation with larger side `s` (its body true, its literals
below `s` false) is a set of *occurrences* `s ≈ t` (positive) and `s ≉ t`
(negative) for terms `t` below `s`.  The step chooses the value `τ` of `s`:
the normal form of some term below (`some a`) or `s` itself (`none`, a new
value).  An occurrence `s ≈ t` is true iff `τ` is the value of `t`, an
occurrence `s ≉ t` iff it is not.

This file proves that the choice exists whenever the residues are closed
under the two inferences the engine performs on them (Eq, `build_eq`, and
Factor, `factor_with_evidence`), provided the occurrence order puts every
positive occurrence below every negative one: the order of the published
calculus (`s ≈ t` as `{s, t}`, `s ≉ t` as `{s, s, t, t}`), which the engine
uses since the `lteq` change of 2026-11-28.  The closure hypotheses are the
residues of the engine's conclusions: an Eq conclusion keeps the
rewritten literal only below `s`, where it is false whenever the two values
differ (positive target) or agree (negative target).

`layer_choice`: there is a `τ` that makes every residue true; when `τ` is a
lower value it is the value of the maximal equation of a residue whose other
occurrences are all false (the *productive* residue, needed for Eq into
predicate atoms).
-/

namespace ContextCalculus.CBAlg.EqLayer

variable {T V : Type} [DecidableEq T] [DecidableEq V]

/-- Occurrences: `(true, t)` is `s ≈ t`, `(false, t)` is `s ≉ t`. -/
abbrev Occ (T : Type) := Bool × T

/-- An occurrence is true for the value `τ` of `s`. -/
def OTrue (v : T → V) (τ : Option V) (o : Occ T) : Prop :=
  if o.1 then some (v o.2) = τ else some (v o.2) ≠ τ

/-- The closure conditions on a set `R` of residues, for an occurrence rank
`ork` (`m` is the maximal occurrence of a residue). -/
structure Closed (v : T → V) (ork : Occ T → ℕ) (R : Finset (Finset (Occ T))) : Prop where
  /-- no residue is empty (the engine would have derived a false clause below `s`). -/
  ne : ∀ C ∈ R, C.Nonempty
  /-- Eq of the maximal equation `m₀` of `C₀` into the maximal literal `m` of
  `C` (a positive one of another value, or a negative one of the same value). -/
  sup : ∀ C₀ ∈ R, ∀ C ∈ R, ∀ m₀ ∈ C₀, ∀ m ∈ C, m₀.1 = true →
    (∀ o ∈ C₀, ork o ≤ ork m₀) → (∀ o ∈ C, ork o ≤ ork m) →
    ((m.1 = true ∧ v m.2 ≠ v m₀.2) ∨ (m.1 = false ∧ v m.2 = v m₀.2)) →
    ∃ C' ∈ R, C' ⊆ (C₀.erase m₀) ∪ (C.erase m)
  /-- Factor: a maximal equation with another equation of the same value. -/
  factor : ∀ C ∈ R, ∀ m ∈ C, ∀ o ∈ C, m.1 = true → o.1 = true → o ≠ m → v o.2 = v m.2 →
    (∀ o' ∈ C, ork o' ≤ ork m) → ∃ C' ∈ R, C' ⊆ C.erase m

/-- The order of the published calculus on one layer. -/
structure OrdOK (ork : Occ T → ℕ) : Prop where
  inj : Function.Injective ork
  posNeg : ∀ t u, ork (true, t) < ork (false, u)

omit [DecidableEq T] in
theorem exists_max {ork : Occ T → ℕ} {C : Finset (Occ T)} (h : C.Nonempty) :
    ∃ m ∈ C, ∀ o ∈ C, ork o ≤ ork m :=
  Finset.exists_max_image C ork h

/-- **The layer step.** -/
theorem layer_choice (v : T → V) (ork : Occ T → ℕ) (R : Finset (Finset (Occ T)))
    (hord : OrdOK ork) (hcl : Closed v ork R) :
    ∃ τ : Option V, (τ = none ∨ ∃ C ∈ R, ∃ o ∈ C, o.1 = true ∧ τ = some (v o.2) ∧
        (∀ o' ∈ C, ork o' ≤ ork o) ∧ ∀ o' ∈ C, o' ≠ o → ¬ OTrue v τ o') ∧
      ∀ C ∈ R, ∃ o ∈ C, OTrue v τ o := by
  classical
  -- pure positive residues
  let Pi := R.filter (fun C => ∀ o ∈ C, o.1 = true)
  by_cases hPi : Pi = ∅
  · refine ⟨none, Or.inl rfl, fun C hC => ?_⟩
    have : ¬ ∀ o ∈ C, o.1 = true := by
      intro h
      have : C ∈ Pi := Finset.mem_filter.2 ⟨hC, h⟩
      rw [hPi] at this; simp at this
    push Not at this
    obtain ⟨o, ho, hneg⟩ := this
    refine ⟨o, ho, ?_⟩
    simp [OTrue, hneg]
  -- the pure positive residue with the least maximal occurrence
  have hPine : Pi.Nonempty := Finset.nonempty_iff_ne_empty.2 hPi
  let key : Finset (Occ T) → ℕ := fun C =>
    if h : C.Nonempty then ork (Classical.choose (exists_max (ork := ork) h)) else 0
  have key_spec : ∀ C (h : C.Nonempty), Classical.choose (exists_max (ork := ork) h) ∈ C ∧
      (∀ o ∈ C, ork o ≤ ork (Classical.choose (exists_max (ork := ork) h))) ∧
      key C = ork (Classical.choose (exists_max (ork := ork) h)) := by
    intro C h
    obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_max (ork := ork) h)
    exact ⟨h1, h2, by simp [key, h]⟩
  -- `key C` is the rank of the maximum of `C`
  have key_max : ∀ C (h : C.Nonempty), ∀ o ∈ C, ork o ≤ key C := by
    intro C h o ho
    rw [(key_spec C h).2.2]; exact (key_spec C h).2.1 o ho
  have key_mem : ∀ C (h : C.Nonempty), ∃ m ∈ C, ork m = key C ∧ ∀ o ∈ C, ork o ≤ ork m := by
    intro C h
    exact ⟨_, (key_spec C h).1, (key_spec C h).2.2.symm, (key_spec C h).2.1⟩
  obtain ⟨C₀, hC₀, hmin⟩ := Finset.exists_min_image Pi key hPine
  have hC₀R : C₀ ∈ R := (Finset.mem_filter.1 hC₀).1
  have hC₀pos : ∀ o ∈ C₀, o.1 = true := (Finset.mem_filter.1 hC₀).2
  obtain ⟨m₀, hm₀, hk₀, hmax₀⟩ := key_mem C₀ (hcl.ne C₀ hC₀R)
  have hm₀pos : m₀.1 = true := hC₀pos m₀ hm₀
  set a₀ := v m₀.2
  -- strictness of the maximum
  have strict : ∀ {C : Finset (Occ T)} {m : Occ T}, (∀ o ∈ C, ork o ≤ ork m) →
      ∀ o ∈ C.erase m, ork o < ork m := by
    intro C m hm o ho
    obtain ⟨hne, hoC⟩ := Finset.mem_erase.1 ho
    exact lt_of_le_of_ne (hm o hoC) (fun h => hne (hord.inj h))
  -- no other equation of `C₀` has the value `a₀`
  have hA : ∀ o ∈ C₀.erase m₀, v o.2 ≠ a₀ := by
    intro o ho hv
    obtain ⟨hne, hoC⟩ := Finset.mem_erase.1 ho
    obtain ⟨C', hC', hsub⟩ := hcl.factor C₀ hC₀R m₀ hm₀ o hoC hm₀pos (hC₀pos o hoC) hne hv hmax₀
    have hC'Pi : C' ∈ Pi := Finset.mem_filter.2 ⟨hC', fun o' ho' =>
      hC₀pos o' (Finset.mem_of_mem_erase (hsub ho'))⟩
    have h1 := hmin C' hC'Pi
    obtain ⟨m', hm', hk', -⟩ := key_mem C' (hcl.ne C' hC')
    have := strict hmax₀ m' (hsub hm')
    omega
  refine ⟨some a₀, Or.inr ⟨C₀, hC₀R, m₀, hm₀, hm₀pos, rfl, hmax₀, fun o' ho' hne => by
    have hp := hC₀pos o' ho'
    simp only [OTrue, hp, if_true]
    exact fun h => hA o' (Finset.mem_erase.2 ⟨hne, ho'⟩) (Option.some_injective _ h)⟩, ?_⟩
  -- a violated residue
  let Viol : Finset (Occ T) → Prop := fun C =>
    ∀ o ∈ C, (o.1 = true → v o.2 ≠ a₀) ∧ (o.1 = false → v o.2 = a₀)
  have viol_of : ∀ C, (¬ ∃ o ∈ C, OTrue v (some a₀) o) → Viol C := by
    intro C h o ho
    push Not at h
    have := h o ho
    unfold OTrue at this
    constructor
    · intro hp; rw [if_pos hp] at this; exact fun h' => this (by rw [h'])
    · intro hn
      rw [if_neg (by simp [hn])] at this
      push Not at this
      exact Option.some_injective _ this
  have no_viol : ∀ C ∈ R, ¬ Viol C := by
    intro C hC hV
    -- choose a violated residue with the least maximum
    let VR := R.filter Viol
    have hVR : VR.Nonempty := ⟨C, Finset.mem_filter.2 ⟨hC, hV⟩⟩
    obtain ⟨D, hD, hDmin⟩ := Finset.exists_min_image VR key hVR
    have hDR : D ∈ R := (Finset.mem_filter.1 hD).1
    have hDV : Viol D := (Finset.mem_filter.1 hD).2
    obtain ⟨m, hm, hk, hmax⟩ := key_mem D (hcl.ne D hDR)
    -- the conclusion of Eq is a smaller violated residue
    have finish : (ork m₀ < ork m) →
        ((m.1 = true ∧ v m.2 ≠ v m₀.2) ∨ (m.1 = false ∧ v m.2 = v m₀.2)) → False := by
      intro hlt hcase
      obtain ⟨C', hC', hsub⟩ := hcl.sup C₀ hC₀R D hDR m₀ hm₀ m hm hm₀pos hmax₀ hmax hcase
      have hC'V : Viol C' := by
        intro o ho
        rcases Finset.mem_union.1 (hsub ho) with h | h
        · exact ⟨fun _ => hA o h, fun hn => by
            rw [hC₀pos o (Finset.mem_of_mem_erase h)] at hn; exact absurd hn (by simp)⟩
        · exact hDV o (Finset.mem_of_mem_erase h)
      have h1 := hDmin C' (Finset.mem_filter.2 ⟨hC', hC'V⟩)
      obtain ⟨m', hm', hk', -⟩ := key_mem C' (hcl.ne C' hC')
      have : ork m' < ork m := by
        rcases Finset.mem_union.1 (hsub hm') with h | h
        · exact lt_trans (strict hmax₀ m' h) hlt
        · exact strict hmax m' h
      omega
    cases hb : m.1 with
    | true =>
      -- then `D` is pure positive: every occurrence lies below the equation `m`
      have hDpos : ∀ o ∈ D, o.1 = true := by
        intro o ho
        by_contra hneg
        have hneg' : o.1 = false := by simpa using hneg
        have := hmax o ho
        have h2 := hord.posNeg m.2 o.2
        have hm' : m = (true, m.2) := by ext <;> simp [hb]
        have ho' : o = (false, o.2) := by ext <;> simp [hneg']
        rw [← hm', ← ho'] at h2
        omega
      have hDPi : D ∈ Pi := Finset.mem_filter.2 ⟨hDR, hDpos⟩
      have hle := hmin D hDPi
      have hvm : v m.2 ≠ a₀ := (hDV m hm).1 hb
      have hne : m ≠ m₀ := fun h => hvm (by rw [h])
      have hlt : ork m₀ < ork m := lt_of_le_of_ne (by omega) (fun h => hne (hord.inj h).symm)
      exact finish hlt (Or.inl ⟨hb, hvm⟩)
    | false =>
      have hvm : v m.2 = a₀ := (hDV m hm).2 hb
      have hlt : ork m₀ < ork m := by
        have h2 := hord.posNeg m₀.2 m.2
        have hm' : m = (false, m.2) := by ext <;> simp [hb]
        have hm0' : m₀ = (true, m₀.2) := by ext <;> simp [hm₀pos]
        rw [← hm', ← hm0'] at h2
        exact h2
      exact finish hlt (Or.inr ⟨hb, hvm⟩)
  intro C hC
  by_contra h
  exact no_viol C hC (viol_of C h)

end ContextCalculus.CBAlg.EqLayer
