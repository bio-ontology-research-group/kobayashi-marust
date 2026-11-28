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

/-- The subconcept closure of a terminology and extra concepts. -/
def closure0 (T : Terminology) (E : List Concept) : List SC :=
  signed ((closureBase T E).flatMap Concept.subs)

theorem mem_closure0 {T : Terminology} {E : List Concept} {s : SC} :
    s ∈ closure0 T E ↔ ∃ e ∈ closureBase T E, s.c ∈ e.subs := by
  simp [closure0, mem_signed]

theorem closure_of_sub {T : Terminology} {E : List Concept} {s : SC} (hs : s ∈ closure0 T E)
    {d : Concept} (hd : d ∈ s.c.subs) (b : Bool) : (⟨d, b⟩ : SC) ∈ closure0 T E := by
  obtain ⟨e, he, hse⟩ := mem_closure0.1 hs
  exact mem_closure0.2 ⟨e, he, Concept.subs_trans hse hd⟩

/-- The universal concepts the transitivity rule can add for a subconcept. -/
def retargets (trans : List Nat) : Concept → List Concept
  | .all _ d => trans.flatMap fun n => [.all ⟨n, false⟩ d, .all ⟨n, true⟩ d]
  | .some _ d => trans.flatMap fun n => [.some ⟨n, false⟩ d, .some ⟨n, true⟩ d]
  | _ => []

theorem mem_retargets {trans : List Nat} {c c0 : Concept} :
    c ∈ retargets trans c0 ↔ ∃ R : Role, R.name ∈ trans ∧
      ((∃ S d, c0 = .all S d ∧ c = .all R d) ∨ (∃ S d, c0 = .some S d ∧ c = .some R d)) := by
  constructor
  · intro h
    cases c0 <;> simp [retargets] at h
    · rename_i S d
      obtain ⟨n, hn, rfl | rfl⟩ := h
      · exact ⟨⟨n, false⟩, hn, Or.inr ⟨S, d, rfl, rfl⟩⟩
      · exact ⟨⟨n, true⟩, hn, Or.inr ⟨S, d, rfl, rfl⟩⟩
    · rename_i S d
      obtain ⟨n, hn, rfl | rfl⟩ := h
      · exact ⟨⟨n, false⟩, hn, Or.inl ⟨S, d, rfl, rfl⟩⟩
      · exact ⟨⟨n, true⟩, hn, Or.inl ⟨S, d, rfl, rfl⟩⟩
  · rintro ⟨⟨n, b⟩, hn, ⟨S, d, rfl, rfl⟩ | ⟨S, d, rfl, rfl⟩⟩ <;>
      cases b <;> simp [retargets] <;> exact hn

/-- The concepts added by the transitivity rule. -/
def closureExt (T : Terminology) (E : List Concept) : List SC :=
  signed (((closureBase T E).flatMap Concept.subs).flatMap (retargets T.trans))

theorem mem_closureExt {T : Terminology} {E : List Concept} {s : SC} :
    s ∈ closureExt T E ↔ ∃ c0, (∃ e ∈ closureBase T E, c0 ∈ e.subs) ∧
      s.c ∈ retargets T.trans c0 := by
  simp only [closureExt, mem_signed, List.mem_flatMap]

/-- The closure of a terminology and extra concepts. -/
def closure (T : Terminology) (E : List Concept) : List SC := closure0 T E ++ closureExt T E

theorem closure_base {T : Terminology} {E : List Concept} {c : Concept}
    (hc : c ∈ closureBase T E) (b : Bool) : (⟨c, b⟩ : SC) ∈ closure T E :=
  List.mem_append_left _ (mem_closure0.2 ⟨c, hc, Concept.mem_subs_self c⟩)

/-- The closure conditions without the transitivity condition. -/
structure Closed0 (T : Terminology) (cl : List SC) : Prop where
  not : ∀ s ∈ cl, ∀ p, s.notPart = some p → p ∈ cl
  and : ∀ s ∈ cl, ∀ p q, s.andParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  or : ∀ s ∈ cl, ∀ p q, s.orParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  ex : ∀ s ∈ cl, ∀ r f, s.exFiller = some (r, f) → f ∈ cl
  all : ∀ s ∈ cl, ∀ r f, s.allFiller = some (r, f) → f ∈ cl
  rule : ∀ ρ ∈ T.rules, ρ.cons ∈ cl
  domain : ∀ δ ∈ T.domains, δ.cons ∈ cl

theorem closure0_closed (T : Terminology) (E : List Concept) : Closed0 T (closure0 T E) where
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
    exact mem_closure0.2 ⟨_, by simp [closureBase]; right; right; left; exact ⟨ρ, hρ, rfl⟩,
      Concept.mem_subs_self _⟩
  domain := by
    intro δ hδ
    exact mem_closure0.2 ⟨_, by simp [closureBase]; right; right; right; exact ⟨δ, hδ, rfl⟩,
      Concept.mem_subs_self _⟩

theorem closureExt_shape {T : Terminology} {E : List Concept} {s : SC}
    (hs : s ∈ closureExt T E) :
    ∃ R : Role, R.name ∈ T.trans ∧ ∃ S d, (⟨d, false⟩ : SC) ∈ closure0 T E ∧
      ((∃ c0, c0 = Concept.all S d ∧ s.c = .all R d ∧ ⟨c0, false⟩ ∈ closure0 T E) ∨
       (∃ c0, c0 = Concept.some S d ∧ s.c = .some R d ∧ ⟨c0, false⟩ ∈ closure0 T E)) := by
  obtain ⟨c0, ⟨e, he, hc0⟩, hr⟩ := mem_closureExt.1 hs
  have h0 : (⟨c0, false⟩ : SC) ∈ closure0 T E := mem_closure0.2 ⟨e, he, hc0⟩
  obtain ⟨R, hR, ⟨S, d, rfl, hc⟩ | ⟨S, d, rfl, hc⟩⟩ := mem_retargets.1 hr
  · exact ⟨R, hR, S, d, closure_of_sub h0 (by simp [Concept.subs, Concept.mem_subs_self]) _,
      Or.inl ⟨_, rfl, hc, h0⟩⟩
  · exact ⟨R, hR, S, d, closure_of_sub h0 (by simp [Concept.subs, Concept.mem_subs_self]) _,
      Or.inr ⟨_, rfl, hc, h0⟩⟩

theorem mem_closure {T : Terminology} {E : List Concept} {s : SC} :
    s ∈ closure T E ↔ s ∈ closure0 T E ∨ s ∈ closureExt T E := List.mem_append

theorem retarget_in_retargets {trans : List Nat} {c c0 : Concept} (hc : c ∈ retargets trans c0)
    {b : Bool} {S : Role} {f : SC} (hf : (⟨c, b⟩ : SC).allFiller = some (S, f)) {R : Role}
    (hR : R.name ∈ trans) : ((⟨c, b⟩ : SC).retarget R).c ∈ retargets trans c0 := by
  obtain ⟨R', _, ⟨S₀, d, rfl, rfl⟩ | ⟨S₀, d, rfl, rfl⟩⟩ := mem_retargets.1 hc <;>
    cases b <;> simp [SC.allFiller] at hf <;> simp only [SC.retarget] <;>
    exact mem_retargets.2 ⟨R, hR, by simp⟩

theorem retarget_of_closure0 {T : Terminology} {E : List Concept} {s : SC}
    (hs : s ∈ closure0 T E) {S : Role} {f : SC} (hf : s.allFiller = some (S, f)) {R : Role}
    (hR : R.name ∈ T.trans) : s.retarget R ∈ closureExt T E := by
  obtain ⟨e, he, hce⟩ := mem_closure0.1 hs
  apply mem_closureExt.2
  refine ⟨s.c, ⟨e, he, hce⟩, ?_⟩
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.allFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;>
    simp only [SC.retarget] <;> exact mem_retargets.2 ⟨R, hR, by simp⟩

theorem retarget_of_closureExt {T : Terminology} {E : List Concept} {s : SC}
    (hs : s ∈ closureExt T E) {S : Role} {f : SC} (hf : s.allFiller = some (S, f)) {R : Role}
    (hR : R.name ∈ T.trans) : s.retarget R ∈ closureExt T E := by
  obtain ⟨c0, hc0, hr⟩ := mem_closureExt.1 hs
  apply mem_closureExt.2
  refine ⟨c0, hc0, ?_⟩
  rcases s with ⟨c, b⟩
  exact retarget_in_retargets hr hf hR

theorem closure_closed (T : Terminology) (E : List Concept) : ClosedCl T (closure T E) := by
  have h0 := closure0_closed T E
  have L : ∀ {s : SC}, s ∈ closure0 T E → s ∈ closure T E := fun h => List.mem_append_left _ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs p hp
    rcases mem_closure.1 hs with hs | hs
    · exact L (h0.not s hs p hp)
    · obtain ⟨R, _, S, d, _, ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩⟩ := closureExt_shape hs <;>
        rcases s with ⟨c, b⟩ <;> simp at hc <;> subst hc <;> simp [SC.notPart] at hp
  · intro s hs p q hp
    rcases mem_closure.1 hs with hs | hs
    · exact (h0.and s hs p q hp).imp L L
    · obtain ⟨R, _, S, d, _, ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩⟩ := closureExt_shape hs <;>
        rcases s with ⟨c, b⟩ <;> simp at hc <;> subst hc <;> cases b <;> simp [SC.andParts] at hp
  · intro s hs p q hp
    rcases mem_closure.1 hs with hs | hs
    · exact (h0.or s hs p q hp).imp L L
    · obtain ⟨R, _, S, d, _, ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩⟩ := closureExt_shape hs <;>
        rcases s with ⟨c, b⟩ <;> simp at hc <;> subst hc <;> cases b <;> simp [SC.orParts] at hp
  · intro s hs r f hf
    rcases mem_closure.1 hs with hs | hs
    · exact L (h0.ex s hs r f hf)
    · obtain ⟨R, _, S, d, hd, ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩⟩ := closureExt_shape hs <;>
        rcases s with ⟨c, b⟩ <;> simp at hc <;> subst hc <;> cases b <;>
        simp [SC.exFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf
      · exact L (closure_of_sub hd (Concept.mem_subs_self _) _)
      · exact L (closure_of_sub hd (Concept.mem_subs_self _) _)
  · intro s hs r f hf
    rcases mem_closure.1 hs with hs | hs
    · exact L (h0.all s hs r f hf)
    · obtain ⟨R, _, S, d, hd, ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩⟩ := closureExt_shape hs <;>
        rcases s with ⟨c, b⟩ <;> simp at hc <;> subst hc <;> cases b <;>
        simp [SC.allFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf
      · exact L (closure_of_sub hd (Concept.mem_subs_self _) _)
      · exact L (closure_of_sub hd (Concept.mem_subs_self _) _)
  · intro s hs S f hf R hR
    apply List.mem_append_right
    rcases mem_closure.1 hs with hs | hs
    · exact retarget_of_closure0 hs hf hR
    · exact retarget_of_closureExt hs hf hR
  · intro ρ hρ; exact L (h0.rule ρ hρ)
  · intro δ hδ; exact L (h0.domain δ hδ)

/-! ## Headline theorems (ALCHI, equality blocking) -/

theorem mode_equal (T : Terminology) (cl : List SC) : ModeOK .equal T cl := Or.inl rfl

/-- **Exact concept satisfiability.**  For every ALCHI TBox `O` and concept
`C`, the exhaustive search on the absorbed terminology from root label `{C}`
closes iff `C` is unsatisfiable with respect to `O`. -/
theorem concept_test_exact (O : TBox) (C : Concept) :
    Closes (.anc .equal) (absorb O) (closure (absorb O) [C]) (Graph.init {⟨C, false⟩}) ↔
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
    Closes (.anc .equal) (absorb O) (closure (absorb O) []) (Graph.init {⟨.top, false⟩}) ↔
      ¬ Consistent O :=
  consistency_test_exact (absorb_faithful O) (closure_closed _ _) (mode_equal _ _)
    (closure_base (by simp [closureBase]) _)

/-- **Termination.**  Every run of the rule relation of the absorbed
terminology is finite, for every blocking status that blocks at least what
ancestor equality blocking blocks (in particular ancestor equality and
subset blocking). -/
theorem run_terminates (O : TBox) (E : List Concept) {bk : Blocking}
    (hbk : bk.AtLeastEqual) :
    WellFounded (fun G' G => Inv (closure (absorb O) E) G ∧
      Next bk (absorb O) (closure (absorb O) E) G G') :=
  next_wellFounded (closure_closed _ _) hbk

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
    (h : SubjectAnswer (.anc .equal) (absorb O) (classCl O Q) Q a u subs) :
    (u = true ↔ EntailsSub O (.atom a) .bottom) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ EntailsSub O (.atom a) (.atom b)) :=
  subjectAnswer_exact (absorb_faithful O) (closure_closed _ _) (mode_equal _ _)
    (posA_mem_classCl ha) (fun _ hb => negA_mem_classCl hb) h

/-- **Classification totality.**  Every subject has an answer. -/
theorem bridge_classification_total (O : TBox) (Q : List Nat) {a : Nat} (ha : a ∈ Q) :
    ∃ u subs, SubjectAnswer (.anc .equal) (absorb O) (classCl O Q) Q a u subs :=
  subjectAnswer_exists (closure_closed _ _) Q (posA_mem_classCl ha)

end ContextCalculus.KoncludeHT
