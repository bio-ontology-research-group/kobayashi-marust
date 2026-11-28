import ContextCalculus.KoncludeHT.Absorption

/-!
# Main theorems for the ALCHI core of the Konclude-port bridge

The closure `closure T E` (both signs of every subconcept of TOP, the extra
concepts `E` and every terminology consequent) is closed (`closure_closed`).
With `absorb` and `closure` all side conditions of the decision and
classification theorems are discharged, so the following theorems hold for
every ALCHI TBox (named and inverse roles, role hierarchy, all Boolean
constructors, `∃`, `∀`), with equality blocking:

* `concept_test_exact`: the satisfiability test of any concept closes iff the
  concept is unsatisfiable;
* `ontology_consistency_exact`: the TOP test closes iff the TBox is
  inconsistent;
* `bridge_classification_exact` / `bridge_classification_total`: the KP-set
  classification answers of every subject are exact, and such answers exist
  (every test terminates);
* `run_terminates`: every run of the rule relation is finite.
-/

namespace ContextCalculus.KoncludeHT

/-- Every subconcept, the concept itself first. -/
def Concept.subs : Concept → List Concept
  | .top => [.top]
  | .bottom => [.bottom]
  | .atom a => [.atom a]
  | .not c => .not c :: c.subs
  | .and c d => .and c d :: (c.subs ++ d.subs)
  | .or c d => .or c d :: (c.subs ++ d.subs)
  | .some r c => .some r c :: c.subs
  | .all r c => .all r c :: c.subs

theorem Concept.mem_subs_self (c : Concept) : c ∈ c.subs := by
  cases c <;> simp [Concept.subs]

theorem Concept.subs_trans : ∀ {c d e : Concept}, d ∈ c.subs → e ∈ d.subs → e ∈ c.subs
  | .top, d, e, h, h' => by simp [Concept.subs] at h; subst h; exact h'
  | .bottom, d, e, h, h' => by simp [Concept.subs] at h; subst h; exact h'
  | .atom _, d, e, h, h' => by simp [Concept.subs] at h; subst h; exact h'
  | .not c, d, e, h, h' => by
      simp only [Concept.subs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [Concept.subs] using h'
      · exact Or.inr (Concept.subs_trans h h')
  | .and c₁ c₂, d, e, h, h' => by
      simp only [Concept.subs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [Concept.subs] using h'
      · exact Or.inr (Or.inl (Concept.subs_trans h h'))
      · exact Or.inr (Or.inr (Concept.subs_trans h h'))
  | .or c₁ c₂, d, e, h, h' => by
      simp only [Concept.subs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [Concept.subs] using h'
      · exact Or.inr (Or.inl (Concept.subs_trans h h'))
      · exact Or.inr (Or.inr (Concept.subs_trans h h'))
  | .some r c, d, e, h, h' => by
      simp only [Concept.subs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [Concept.subs] using h'
      · exact Or.inr (Concept.subs_trans h h')
  | .all r c, d, e, h, h' => by
      simp only [Concept.subs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [Concept.subs] using h'
      · exact Or.inr (Concept.subs_trans h h')

def signed (l : List Concept) : List SC := l.flatMap fun c => [⟨c, false⟩, ⟨c, true⟩]

theorem mem_signed {l : List Concept} {s : SC} : s ∈ signed l ↔ s.c ∈ l := by
  rcases s with ⟨c, b⟩
  cases b <;> simp [signed]

def closureBase (T : Terminology) (E : List Concept) : List Concept :=
  .top :: E ++ T.rules.map (·.cons.c) ++ T.domains.map (·.cons.c)

/-- The closure of a terminology and extra concepts. -/
def closure (T : Terminology) (E : List Concept) : List SC :=
  signed ((closureBase T E).flatMap Concept.subs)

theorem mem_closure {T : Terminology} {E : List Concept} {s : SC} :
    s ∈ closure T E ↔ ∃ e ∈ closureBase T E, s.c ∈ e.subs := by
  simp [closure, mem_signed]

theorem closure_of_sub {T : Terminology} {E : List Concept} {s : SC} (hs : s ∈ closure T E)
    {d : Concept} (hd : d ∈ s.c.subs) (b : Bool) : (⟨d, b⟩ : SC) ∈ closure T E := by
  obtain ⟨e, he, hse⟩ := mem_closure.1 hs
  exact mem_closure.2 ⟨e, he, Concept.subs_trans hse hd⟩

theorem closure_base {T : Terminology} {E : List Concept} {c : Concept}
    (hc : c ∈ closureBase T E) (b : Bool) : (⟨c, b⟩ : SC) ∈ closure T E :=
  mem_closure.2 ⟨c, hc, Concept.mem_subs_self c⟩

theorem closure_closed (T : Terminology) (E : List Concept) : ClosedCl T (closure T E) where
  not := by
    intro s hs p hp
    rcases s with ⟨c, b⟩
    cases c <;> simp [SC.notPart] at hp
    subst hp
    exact closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _
  and := by
    intro s hs p q hp
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [SC.andParts] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      exact ⟨closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _,
        closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _⟩
  or := by
    intro s hs p q hp
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [SC.orParts] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      exact ⟨closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _,
        closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _⟩
  ex := by
    intro s hs r f hf
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [SC.exFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;>
      exact closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _
  all := by
    intro s hs r f hf
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [SC.allFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;>
      exact closure_of_sub hs (by simp [Concept.subs, Concept.mem_subs_self]) _
  rule := by
    intro ρ hρ
    exact closure_base (by simp [closureBase]; right; right; left; exact ⟨ρ, hρ, rfl⟩) _
  domain := by
    intro δ hδ
    exact closure_base (by simp [closureBase]; right; right; right; exact ⟨δ, hδ, rfl⟩) _

/-! ## Headline theorems (ALCHI, equality blocking) -/

theorem mode_equal (T : Terminology) (cl : List SC) : ModeOK .equal T cl := Or.inl rfl

/-- **Exact concept satisfiability.**  For every ALCHI TBox `O` and concept
`C`, the exhaustive search on the absorbed terminology from root label `{C}`
closes iff `C` is unsatisfiable with respect to `O`. -/
theorem concept_test_exact (O : TBox) (C : Concept) :
    Closes .equal (absorb O) (closure (absorb O) [C]) (Graph.init {⟨C, false⟩}) ↔
      ¬ Satisfiable O C := by
  rw [closes_iff_unsat (absorb_faithful O) (closure_closed _ _) (mode_equal _ _)
    (by intro s hs; simp at hs; subst hs; exact closure_base (by simp [closureBase]) _)]
  constructor
  · rintro h ⟨D, I, hO, x, hx⟩
    exact h ⟨D, I, hO, x, by intro t ht; simp at ht; subst ht; simpa using hx⟩
  · rintro h ⟨D, I, hO, x, hx⟩
    exact h ⟨D, I, hO, x, by simpa using hx ⟨C, false⟩ (by simp)⟩

/-- **Exact consistency.** -/
theorem ontology_consistency_exact (O : TBox) :
    Closes .equal (absorb O) (closure (absorb O) []) (Graph.init {⟨.top, false⟩}) ↔
      ¬ Consistent O :=
  consistency_test_exact (absorb_faithful O) (closure_closed _ _) (mode_equal _ _)
    (closure_base (by simp [closureBase]) _)

/-- **Termination.**  Every run of the rule relation of the absorbed
terminology is finite. -/
theorem run_terminates (O : TBox) (E : List Concept) :
    WellFounded (fun G' G => Inv (closure (absorb O) E) G ∧
      Next .equal (absorb O) (closure (absorb O) E) G G') :=
  next_wellFounded (closure_closed _ _)

/-- The closure used for classifying the query classes `Q`. -/
def classCl (O : TBox) (Q : List Nat) : List SC := closure (absorb O) (Q.map .atom)

theorem posA_mem_classCl {O : TBox} {Q : List Nat} {a : Nat} (ha : a ∈ Q) :
    posA a ∈ classCl O Q :=
  closure_base (by simp [closureBase, ha]) _

theorem negA_mem_classCl {O : TBox} {Q : List Nat} {a : Nat} (ha : a ∈ Q) :
    negA a ∈ classCl O Q :=
  closure_base (by simp [closureBase, ha]) _

/-- **Classification exactness.**  For every ALCHI TBox and every list of
query classes, every answer the KP-set classification can produce for a
subject `A ∈ Q` is exact: the unsatisfiability flag is correct and the
subsumer set among `Q` is exactly the entailed one. -/
theorem bridge_classification_exact (O : TBox) (Q : List Nat) {a : Nat} (ha : a ∈ Q)
    {u : Bool} {subs : Nat → Prop}
    (h : SubjectAnswer .equal (absorb O) (classCl O Q) Q a u subs) :
    (u = true ↔ EntailsSub O (.atom a) .bottom) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ EntailsSub O (.atom a) (.atom b)) :=
  subjectAnswer_exact (absorb_faithful O) (closure_closed _ _) (mode_equal _ _)
    (posA_mem_classCl ha) (fun _ hb => negA_mem_classCl hb) h

/-- **Classification totality.**  Every subject has an answer. -/
theorem bridge_classification_total (O : TBox) (Q : List Nat) {a : Nat} (ha : a ∈ Q) :
    ∃ u subs, SubjectAnswer .equal (absorb O) (classCl O Q) Q a u subs :=
  subjectAnswer_exists (closure_closed _ _) Q (posA_mem_classCl ha)

end ContextCalculus.KoncludeHT
