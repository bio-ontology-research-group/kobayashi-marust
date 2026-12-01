import ContextCalculus.ELSparseHorn

/-!
# The sparse-Horn reader's union definitions (`flat_nf1.rs`, `union_rules`)

`classify_sparse_horn_reader` reads `EquivalentClasses(D ObjectUnionOf(A1 … An))`
as the edges `Ai ⊑ D` (`Ai ≠ D`) plus the common-super rule: in every round,
`D ⊑ X` for every class `X` that every `Ai` reaches. Since C6 the reader
declines when a union occurs together with a conjunctive, mixed or
existential-left rule, so the fragment it reads with unions is: named edges,
existential edges `s ⊑ ∃r.f`, union definitions, transitive roles.

`sparseUnion_exact`: on that fragment, whenever the reader answers (a fixpoint
within the budget), `a = b ∨ b ∈ row a` is exactly entailment. Countermodel
for a missing `a ⊑ b`: a probe element in every class that does not reach
`b`, and a witness element in every class, every role pointing to the witness.
`sparseUnion_consistent`: the fragment always has a model with an element in
every class, so the reader's `consistent: true` is exact, also with positive
class assertions (every individual read as that element).
-/

namespace ContextCalculus.ELSparseHornUnion

open ContextCalculus
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELFlatDirect (reached)
open ContextCalculus.ELSparseHorn (Model SoundG reach_sound reachB reachB_iff FlatReach.trans'
  FlatReach.mono)

/-- The union fragment: classes, named edges, existential edges
`(s, ρ, f)`, unions `(D, [A1, …, An])`, transitive roles. -/
structure SHU where
  V : List Nat
  E : List (Nat × Nat)
  ex : List (Nat × Nat × Nat)
  unions : List (Nat × List Nat)
  trans : List Nat

structure Sat {D : Type} (sh : SHU) (M : Model D) : Prop where
  edge : ∀ e ∈ sh.E, ∀ x, M.c e.1 x → M.c e.2 x
  ex : ∀ e ∈ sh.ex, ∀ x, M.c e.1 x → ∃ y, M.r e.2.1 x y ∧ M.c e.2.2 y
  union : ∀ u ∈ sh.unions, ∀ x, M.c u.1 x ↔ ∃ a ∈ u.2, M.c a x
  trans : ∀ ρ ∈ sh.trans, ∀ x y z, M.r ρ x y → M.r ρ y z → M.r ρ x z

def Entails (sh : SHU) (a b : Nat) : Prop :=
  ∀ (D : Type) (M : Model D), Sat sh M → ∀ x, M.c a x → M.c b x

/-- Rust's start graph: the named edges and `Ai ⊑ D` for `Ai ≠ D`. -/
def baseGraph (sh : SHU) : List (Nat × Nat) :=
  sh.E ++ sh.unions.flatMap fun u => u.2.filterMap fun a => if a = u.1 then none else some (a, u.1)

/-- One round of the common-super rule. -/
def unionAdds (sh : SHU) (G : List (Nat × Nat)) : List (Nat × Nat) :=
  sh.unions.flatMap fun u =>
    (sh.V.filter fun X => u.2.all (fun a => reachB G a X) && !reachB G u.1 X).map (u.1, ·)

def loopU (sh : SHU) : Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _ => none
  | n + 1, G => if (unionAdds sh G).isEmpty then some G else loopU sh n (unionAdds sh G ++ G)

/-- The reader on the union fragment: saturate, then publish the search
closure of every class. -/
def sparseUnion (sh : SHU) : Option (Nat → List Nat) :=
  (loopU sh (sh.V.length * sh.V.length + 1) (baseGraph sh)).map reached

section Proofs

variable {sh : SHU}

theorem base_sound {D : Type} {M : Model D} (hs : Sat sh M) : SoundG M (baseGraph sh) := by
  intro e he x hx
  rcases List.mem_append.mp he with he | he
  · exact hs.edge e he x hx
  · obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp he
    split at he
    · cases he
    · cases he
      exact (hs.union u hu x).mpr ⟨a, ha, hx⟩

theorem adds_sound {D : Type} {M : Model D} (hs : Sat sh M) {G : List (Nat × Nat)}
    (hG : SoundG M G) : SoundG M (unionAdds sh G) := by
  intro e he x hx
  obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp he
  simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true] at hX
  obtain ⟨a, ha, hax⟩ := (hs.union u hu x).mp hx
  exact reach_sound hG (reachB_iff.mp (hX.2.1 a ha)) x hax

theorem loopU_spec : ∀ (n : Nat) (G G' : List (Nat × Nat)), loopU sh n G = some G' →
    (∀ e ∈ G, e ∈ G') ∧ unionAdds sh G' = [] ∧
      ∀ {D : Type} (M : Model D), Sat sh M → SoundG M G → SoundG M G'
  | 0, _, _, h => by simp [loopU] at h
  | n + 1, G, G', h => by
      simp only [loopU] at h
      split at h
      · rename_i hemp
        cases h
        exact ⟨fun e he => he, List.isEmpty_iff.mp hemp, fun _ _ hG => hG⟩
      · obtain ⟨hsub, hfix, hsound⟩ := loopU_spec n _ _ h
        refine ⟨fun e he => hsub e (List.mem_append_right _ he), hfix, ?_⟩
        intro D M hs hG
        apply hsound M hs
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact adds_sound hs hG e he
        · exact hG e he

/-- Well-formed input: every union has an alternative (OWL requires two). -/
structure WF (sh : SHU) : Prop where
  alts : ∀ u ∈ sh.unions, u.2 ≠ []

/-- The countermodel against `a ⊑ b`: `true` is the witness, `false` the probe. -/
def counter (G : List (Nat × Nat)) (b : Nat) : Model Bool where
  c Y x := x = true ∨ ¬ FlatReach G Y b
  r _ _ y := y = true

theorem counter_sat (hwf : WF sh) {G : List (Nat × Nat)} (hbase : ∀ e ∈ baseGraph sh, e ∈ G)
    (hfix : unionAdds sh G = []) {b : Nat} (hb : b ∈ sh.V) : Sat sh (counter G b) where
  edge e he x hx := by
    rcases hx with hx | hx
    · exact Or.inl hx
    · refine Or.inr fun hr => hx ?_
      exact FlatReach.trans' (.step (.refl _) (hbase e (List.mem_append_left _ he))) hr
  ex e _ x _ := ⟨true, rfl, Or.inl rfl⟩
  union u hu x := by
    constructor
    · rintro (rfl | hx)
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hwf.alts u hu)
        exact ⟨a, ha, Or.inl rfl⟩
      · refine Classical.byContradiction fun hall => ?_
        simp only [not_exists, not_and] at hall
        have hmem : (u.1, b) ∈ unionAdds sh G := by
          refine List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
          simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
            hb, true_and]
          refine ⟨fun a ha => ?_, ?_⟩
          · have := (hall a ha)
            simp only [counter, not_or, Classical.not_not] at this
            exact reachB_iff.mpr this.2
          · cases h : reachB G u.1 b
            · rfl
            · exact absurd (reachB_iff.mp h) hx
        rw [hfix] at hmem
        cases hmem
    · rintro ⟨a, ha, hx⟩
      rcases hx with hx | hx
      · exact Or.inl hx
      · refine Or.inr fun hr => hx ?_
        by_cases hau : a = u.1
        · subst hau; exact hr
        · have hedge : (a, u.1) ∈ G := hbase _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨u, hu, List.mem_filterMap.mpr ⟨a, ha, by simp [hau]⟩⟩))
          exact FlatReach.trans' (.step (.refl _) hedge) hr
  trans _ _ _ _ _ _ h := h

/-- **The union fragment is read exactly.** Whenever the reader answers, for
all classes `a` and listed `b`, `a = b ∨ b ∈ row a` is entailment. -/
theorem sparseUnion_exact (hwf : WF sh) {rows : Nat → List Nat}
    (h : sparseUnion sh = some rows) {a b : Nat} (hb : b ∈ sh.V) :
    (a = b ∨ b ∈ rows a) ↔ Entails sh a b := by
  unfold sparseUnion at h
  rcases hl : loopU sh (sh.V.length * sh.V.length + 1) (baseGraph sh) with _ | G
  · simp [hl] at h
  simp only [hl, Option.map_some, Option.some.injEq] at h
  subst h
  obtain ⟨hsub, hfix, hsound⟩ := loopU_spec _ _ _ hl
  have hread : (a = b ∨ b ∈ reached G a) ↔ FlatReach G a b := by
    rw [← reachB_iff]
    simp only [reachB, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
  rw [hread]
  constructor
  · intro hr D M hs x hx
    exact reach_sound (hsound M hs (base_sound hs)) hr x hx
  · intro hent
    refine Classical.byContradiction fun hr => ?_
    have := hent Bool (counter G b) (counter_sat hwf hsub hfix hb) false (Or.inr hr)
    rcases this with h | h
    · cases h
    · exact h (.refl b)

/-- **Consistency.** The fragment always has a model in which every class is
non-empty (the witness `true` of `counter`), so `consistent: true` is exact;
positive class assertions hold with every individual read as the witness. -/
theorem sparseUnion_consistent (hwf : WF sh) :
    ∃ (D : Type) (M : Model D) (w : D), Sat sh M ∧ ∀ c, M.c c w := by
  refine ⟨Bool, ⟨fun _ _ => True, fun _ _ y => y = true⟩, true, ⟨?_, ?_, ?_, ?_⟩, fun _ => trivial⟩
  · intro _ _ _ _; trivial
  · intro _ _ _ _; exact ⟨true, rfl, trivial⟩
  · intro u hu x
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hwf.alts u hu)
    exact ⟨fun _ => ⟨a, ha, trivial⟩, fun _ => trivial⟩
  · intro _ _ _ _ _ _ h; exact h

end Proofs

#print axioms sparseUnion_exact
#print axioms sparseUnion_consistent

end ContextCalculus.ELSparseHornUnion
