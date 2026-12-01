import ContextCalculus.KoncludeHT.Decision

/-!
# Classification by the Konclude-port bridge

The bridge classifies the named classes (`bridged_classify`): per subject
`A` it runs the satisfiability test of `A`; if that closes, `A` is
unsatisfiable.  Otherwise the completed model gives

* *known subsumers*: positive named classes in the root label that were
  derived before the first nondeterministic choice (the port's
  deterministic-branch-tag test, `certain_subsumer` /
  `DETERMINISTIC-SUBSUMER-SHORTCUT`);
* *possible subsumers*: positive named classes in the root label of the
  completed clash-free graph (`bridge_named_positive_subsumers`).  Every
  class absent from that label is refuted (`bridge_model_refutes_candidate`);
* each remaining candidate `B` is verified by the test `A ⊓ ¬B`
  (`bridged_unsat`).

When the whole run was deterministic the read-off is authoritative
(`authoritative_readoff`).  The theorems below show that each of these
read-offs is exact, so the KP-set classification returns exactly the
entailed subsumptions.
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bm : BlockMode} {bk : Blocking} {T : Terminology} {cl : List SC} {O : TBox}

/-- A deterministic rule application: one alternative. -/
def DetNext (bk : Blocking) (T : Terminology) (cl : List SC) (G G' : Graph) : Prop :=
  Step bk T cl G [G']

abbrev DetReach (bk : Blocking) (T : Terminology) (cl : List SC) : Graph → Graph → Prop :=
  Relation.ReflTransGen (DetNext bk T cl)

theorem DetReach.reach {G G' : Graph} (h : DetReach bk T cl G G') : Reach bk T cl G G' := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact .tail ih ⟨_, hn, List.mem_singleton_self _⟩

def posA (a : Nat) : SC := ⟨.atom a, false⟩
def negA (a : Nat) : SC := ⟨.atom a, true⟩

/-- Deterministic steps preserve every realization of the root. -/
theorem DetReach.realizes {D : Type} (I : Interp D) (hI : I.modelsTerm T) {G G' : Graph}
    (h : DetReach bk T cl G G') (hT : G.Tree) {f : Node → D} (hR : G.Realizes I f) :
    ∃ f', G'.Realizes I f' ∧ f' [] = f [] := by
  induction h with
  | refl => exact ⟨f, hR, rfl⟩
  | tail hr hn ih =>
      obtain ⟨f₁, hR₁, hroot₁⟩ := ih
      obtain ⟨G'', hG'', f₂, hR₂, hroot₂⟩ := hn.sound I hI (Reach.tree (DetReach.reach hr) hT) hR₁
      simp only [List.mem_singleton] at hG''; subst hG''
      exact ⟨f₂, hR₂, hroot₂.trans hroot₁⟩

/-- **Known subsumers are entailed.**  A positive named class in the root
label of a graph reached from `{A}` by deterministic steps only is an
entailed subsumer of `A`. -/
theorem known_subsumer_sound (hF : Faithful T O) {a b : Nat} {G : Graph}
    (h : DetReach bk T cl (Graph.init {posA a}) G) (hb : posA b ∈ G.label []) :
    EntailsSub O (.atom a) (.atom b) := by
  intro D I hO x hx
  have hR : (Graph.init {posA a}).Realizes I (fun _ => x) :=
    Graph.init_realizes (by intro t ht; simp at ht; subst ht; simpa [posA] using hx)
  obtain ⟨f', hR', hroot⟩ := h.realizes I (hF.sound D I hO) (Graph.init_tree _) hR
  have := hR'.1 [] (Reach.tree (DetReach.reach h) (Graph.init_tree _)).1 _ hb
  simpa [posA, hroot] using this

/-- **Absent classes are refuted.**  If a complete clash-free graph reached
from `{A}` (by any run, deterministic or not) does not contain `B` in its
root label, then `A ⊑ B` is not entailed. -/
theorem absent_refutes (hF : Faithful T O) (hcl : ClosedCl T cl) (hmode : ModeOK bm T cl)
    {a b : Nat} (ha : posA a ∈ cl) {G : Graph} (hr : Reach (.anc bm) T cl (Graph.init {posA a}) G)
    (hcomp : Complete (.anc bm) T cl G) (hc : ¬ G.Clash) (hb : posA b ∉ G.label []) :
    ¬ EntailsSub O (.atom a) (.atom b) := by
  intro hsub
  obtain ⟨D, I, hO, x, hx, hatom⟩ :=
    model_of_opens hF hcl hmode (S := {posA a}) (by simpa using ha) hr hcomp hc
  have hxa : I.sat (.atom a) x := by simpa [posA] using hx (posA a) (by simp)
  exact hb ((hatom b).1 (hsub D I hO x hxa))

theorem entailsSub_iff_unsat {a b : Nat} :
    EntailsSub O (.atom a) (.atom b) ↔
      ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧
        ∃ x, ∀ t ∈ ({posA a, negA b} : Finset SC), I.satSC t x := by
  constructor
  · rintro h ⟨D, I, hO, x, hx⟩
    have h1 := hx (posA a) (by simp)
    have h2 := hx (negA b) (by simp)
    simp [posA, negA] at h1 h2
    exact h2 (h D I hO x h1)
  · intro h D I hO x hx
    by_contra hb
    exact h ⟨D, I, hO, x, by
      intro t ht
      simp at ht
      rcases ht with rfl | rfl
      · simpa [posA] using hx
      · simpa [negA] using hb⟩

/-- **Subsumption test.**  The test `A ⊓ ¬B` closes exactly when `A ⊑ B` is
entailed. -/
theorem subsumption_test_exact (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {a b : Nat} (ha : posA a ∈ cl) (hb : negA b ∈ cl) :
    Closes (.anc bm) T cl (Graph.init {posA a, negA b}) ↔ EntailsSub O (.atom a) (.atom b) := by
  rw [entailsSub_iff_unsat]
  exact closes_iff_unsat hF hcl hmode (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)

/-- **Satisfiability test.**  The test `{A}` closes exactly when `A` is
unsatisfiable (`A ⊑ ⊥`). -/
theorem unsat_test_exact (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {a : Nat} (ha : posA a ∈ cl) :
    Closes (.anc bm) T cl (Graph.init {posA a}) ↔ EntailsSub O (.atom a) .bottom := by
  rw [closes_iff_unsat hF hcl hmode (by simpa using ha)]
  constructor
  · intro h D I hO x hx
    exact h ⟨D, I, hO, x, by intro t ht; simp at ht; subst ht; simpa [posA] using hx⟩
  · rintro h ⟨D, I, hO, x, hx⟩
    exact h D I hO x (by simpa [posA] using hx (posA a) (by simp))

/-- **Consistency test.**  For a TBox, the test `{⊤}` closes exactly when the
TBox is inconsistent. -/
theorem consistency_test_exact (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) (htop : (⟨.top, false⟩ : SC) ∈ cl) :
    Closes (.anc bm) T cl (Graph.init {⟨.top, false⟩}) ↔ ¬ Consistent O := by
  rw [closes_iff_unsat hF hcl hmode (by simpa using htop)]
  constructor
  · rintro h ⟨D, ⟨x⟩, I, hO⟩
    exact h ⟨D, I, hO, x, by intro t ht; simp at ht; subst ht; simp [Interp.sat]⟩
  · rintro h ⟨D, I, hO, x, _⟩
    exact h ⟨D, ⟨x⟩, I, hO⟩

/-- **Authoritative read-off.**  When a complete clash-free graph is reached
from `{A}` by deterministic steps only, its root label is exactly the set of
entailed named subsumers of `A`. -/
theorem authoritative_readoff (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {a : Nat} (ha : posA a ∈ cl) {G : Graph}
    (hr : DetReach (.anc bm) T cl (Graph.init {posA a}) G) (hcomp : Complete (.anc bm) T cl G)
    (hc : ¬ G.Clash) (b : Nat) :
    EntailsSub O (.atom a) (.atom b) ↔ posA b ∈ G.label [] := by
  constructor
  · intro h
    by_contra hb
    exact absent_refutes hF hcl hmode ha (DetReach.reach hr) hcomp hc hb h
  · exact known_subsumer_sound hF hr

/-- The bridge's per-subject result (`bridged_classify_subject` with the
KP-set verification loop), as a relation between a subject `A`, the
returned unsatisfiability flag and the returned subsumer set. -/
def SubjectAnswer (bk : Blocking) (T : Terminology) (cl : List SC) (Q : List Nat) (a : Nat)
    (unsat : Bool) (subs : Nat → Prop) : Prop :=
  (unsat = true ∧ Closes bk T cl (Graph.init {posA a})) ∨
  (unsat = false ∧ ∃ G₁ G, DetReach bk T cl (Graph.init {posA a}) G₁ ∧
      Reach bk T cl (Graph.init {posA a}) G ∧ Complete bk T cl G ∧ ¬ G.Clash ∧
      ∀ b ∈ Q, subs b ↔ (posA b ∈ G₁.label [] ∨
        (posA b ∈ G.label [] ∧ Closes bk T cl (Graph.init {posA a, negA b}))))

/-- **Per-subject exactness of the KP-set classification.**  Whatever
deterministic prefix, completed model and candidate order the bridge uses,
its answer for subject `A` is exact: the flag says whether `A` is
unsatisfiable, and for a satisfiable `A` the subsumer set is exactly the set
of entailed named subsumers. -/
theorem subjectAnswer_exact (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {a : Nat} (ha : posA a ∈ cl)
    {Q : List Nat} (hneg : ∀ b ∈ Q, negA b ∈ cl) {u : Bool} {subs : Nat → Prop}
    (h : SubjectAnswer (.anc bm) T cl Q a u subs) :
    (u = true ↔ EntailsSub O (.atom a) .bottom) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ EntailsSub O (.atom a) (.atom b)) := by
  rcases h with ⟨rfl, hcl'⟩ | ⟨rfl, G₁, G, h₁, hr, hcomp, hc, hsubs⟩
  · exact ⟨⟨fun _ => (unsat_test_exact hF hcl hmode ha).1 hcl', fun _ => rfl⟩, by simp⟩
  · refine ⟨?_, fun _ b hbQ => ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      intro hbot
      have := (unsat_test_exact hF hcl hmode ha).2 hbot
      exact not_closes_and_opens hF hcl hmode (S := {posA a}) (by simpa using ha)
        ⟨this, G, hr, hcomp, hc⟩
    · have hneg := hneg b hbQ
      rw [hsubs b hbQ]
      constructor
      · rintro (hk | ⟨_, hv⟩)
        · exact known_subsumer_sound hF h₁ hk
        · exact (subsumption_test_exact hF hcl hmode ha hneg).1 hv
      · intro hent
        right
        refine ⟨?_, (subsumption_test_exact hF hcl hmode ha hneg).2 hent⟩
        by_contra hb
        exact absent_refutes hF hcl hmode ha hr hcomp hc hb hent

theorem closes_self_test (a : Nat) : Closes (.anc bm) T cl (Graph.init {posA a, negA a}) :=
  .clash ⟨[], by simp [Graph.init], Or.inl ⟨.atom a, by simp [Graph.init, posA],
    by simp [Graph.init, negA]⟩⟩

/-- **Totality.**  For every subject there is a bridge answer (the search
terminates on every test). -/
theorem subjectAnswer_exists (hcl : ClosedCl T cl) (Q : List Nat) {a : Nat} (ha : posA a ∈ cl) :
    ∃ u subs, SubjectAnswer (.anc bm) T cl Q a u subs := by
  classical
  rcases decide (bm := bm) hcl (inv_init (S := {posA a}) (by simpa using ha)) with
    h | ⟨G, hr, hcomp, hc⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · refine ⟨false, fun b => posA b ∈ G.label [] ∧ Closes (.anc bm) T cl (Graph.init {posA a, negA b}),
      Or.inr ⟨rfl, Graph.init {posA a}, G, .refl, hr, hcomp, hc, fun b _ => ?_⟩⟩
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · have hb : b = a := by
          simp [Graph.init, posA] at h; exact h
        subst hb
        exact ⟨Reach.root_label hr (by simp [Graph.init, posA]), closes_self_test b⟩
      · exact h

end ContextCalculus.KoncludeHT
