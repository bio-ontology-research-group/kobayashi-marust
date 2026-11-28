import ContextCalculus.KoncludeHT.Classification

/-!
# Certified answers under an arbitrary blocking status

The port does not use ancestor blocking: it runs Konclude's optimized subset
blocking with an anywhere blocker search (`configure_default_blocking`,
`is_label_concept_optimized_blocking`).  This file states the
classification theorems for an *arbitrary* blocking status `bk`, with every
negative verdict backed by a complete clash-free graph whose blocking status
satisfies `FoldSpec`, and every positive verdict backed by a closed search
(soundness of refutation holds for every blocking status).

These are the statements a refinement proof against the Rust code
instantiates: it has to show that every port step is a `Step bk`, that a
finished port graph is `Complete bk` and satisfies `FoldSpec bk`, and that
the port's per-subject output has the shape of `CertifiedAnswer`.
Termination is not part of these statements; it is proved separately for
every blocking status that blocks at least as much as ancestor equality
blocking (`next_wellFounded`).
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bk : Blocking} {T : Terminology} {cl : List SC} {O : TBox}

theorem Reach.invBase (hcl : ClosedCl T cl) {G G' : Graph} (h : Reach bk T cl G G')
    (hI : InvBase cl G) : InvBase cl G' := by
  induction h with
  | refl => exact hI
  | tail _ hn ih =>
      rcases hn with ⟨Gs, hs, hG'⟩
      exact hs.invBase hcl ih _ hG'

/-- A complete clash-free graph reached from root label `S`, with a blocking
status satisfying the folding specification. -/
def OpenWitness (bk : Blocking) (T : Terminology) (cl : List SC) (S : Finset SC) : Prop :=
  ∃ G, Reach bk T cl (Graph.init S) G ∧ Complete bk T cl G ∧ ¬ G.Clash ∧ FoldSpec bk T G

/-- **An open witness gives a model.** -/
theorem OpenWitness.model (hF : Faithful T O) (hcl : ClosedCl T cl) {S : Finset SC}
    (hS : ∀ s ∈ S, s ∈ cl) {G : Graph} (hr : Reach bk T cl (Graph.init S) G)
    (hcomp : Complete bk T cl G) (hc : ¬ G.Clash) (hFS : FoldSpec bk T G) :
    ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ S, I.satSC s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : SC) ∈ G.label []) := by
  have hI := hr.invBase hcl (inv_init hS).toInvBase
  obtain ⟨D, I, hO, x, hx, hatom⟩ := model_of_complete_gen hF hI hcomp hc hFS
  refine ⟨D, I, hO, x, fun s hs => hx s (Reach.root_label hr ?_), hatom⟩
  simp [Graph.init, hs]

/-- The port's per-subject answer with certificates for every verdict. -/
def CertifiedAnswer (bk : Blocking) (T : Terminology) (cl : List SC) (Q : List Nat) (a : Nat)
    (unsat : Bool) (subs : Nat → Prop) : Prop :=
  (unsat = true ∧ Closes bk T cl (Graph.init {posA a})) ∨
  (unsat = false ∧ ∃ G₁ G, DetReach bk T cl (Graph.init {posA a}) G₁ ∧
      Reach bk T cl (Graph.init {posA a}) G ∧ Complete bk T cl G ∧ ¬ G.Clash ∧
      FoldSpec bk T G ∧
      ∀ b ∈ Q, (subs b ↔ (posA b ∈ G₁.label [] ∨
        (posA b ∈ G.label [] ∧ Closes bk T cl (Graph.init {posA a, negA b})))) ∧
        (posA b ∈ G.label [] → posA b ∉ G₁.label [] →
          Closes bk T cl (Graph.init {posA a, negA b}) ∨
          OpenWitness bk T cl {posA a, negA b}))

/-- **Exactness of certified answers under any blocking status.** -/
theorem certifiedAnswer_exact (hF : Faithful T O) (hcl : ClosedCl T cl) {Q : List Nat}
    {a : Nat} (ha : posA a ∈ cl) (hneg : ∀ b ∈ Q, negA b ∈ cl) {u : Bool} {subs : Nat → Prop}
    (h : CertifiedAnswer bk T cl Q a u subs) :
    (u = true ↔ EntailsSub O (.atom a) .bottom) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ EntailsSub O (.atom a) (.atom b)) := by
  have hS1 : ∀ s ∈ ({posA a} : Finset SC), s ∈ cl := by simpa using ha
  rcases h with ⟨rfl, hclo⟩ | ⟨rfl, G₁, G, h₁, hr, hcomp, hc, hFS, hsubs⟩
  · refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp⟩
    intro D I hO x hx
    exact unsat_of_closes hF hclo ⟨D, I, hO, x, by
      intro t ht; simp at ht; subst ht; simpa [posA] using hx⟩
  · obtain ⟨D, I, hO, x, hx, hatom⟩ := OpenWitness.model hF hcl hS1 hr hcomp hc hFS
    have hxa : I.sat (.atom a) x := by simpa [posA] using hx (posA a) (by simp)
    refine ⟨?_, fun _ b hbQ => ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      intro hbot
      exact hbot D I hO x hxa
    · have hS2 : ∀ s ∈ ({posA a, negA b} : Finset SC), s ∈ cl := by
        intro s hs; simp at hs; rcases hs with rfl | rfl
        · exact ha
        · exact hneg b hbQ
      obtain ⟨hiff, hcert⟩ := hsubs b hbQ
      rw [hiff]
      constructor
      · rintro (hk | ⟨_, hv⟩)
        · exact known_subsumer_sound hF h₁ hk
        · exact entailsSub_iff_unsat.2 (unsat_of_closes hF hv)
      · intro hent
        have hbG : posA b ∈ G.label [] := (hatom b).1 (hent D I hO x hxa)
        by_cases hk : posA b ∈ G₁.label []
        · exact Or.inl hk
        · rcases hcert hbG hk with hv | ⟨G', hr', hcomp', hc', hFS'⟩
          · exact Or.inr ⟨hbG, hv⟩
          · obtain ⟨D', I', hO', x', hx', _⟩ := OpenWitness.model hF hcl hS2 hr' hcomp' hc' hFS'
            exact absurd ⟨D', I', hO', x', hx'⟩ (entailsSub_iff_unsat.1 hent)

/-- **Ancestor-blocking answers are certified answers.**  Every answer of
`SubjectAnswer` with ancestor blocking in an admissible mode is a
`CertifiedAnswer` (the searches it relies on are decided). -/
theorem subjectAnswer_certified {bm : BlockMode} (hcl : ClosedCl T cl) (hmode : ModeOK bm T cl)
    {Q : List Nat} {a : Nat} (ha : posA a ∈ cl) (hneg : ∀ b ∈ Q, negA b ∈ cl) {u : Bool}
    {subs : Nat → Prop} (h : SubjectAnswer (.anc bm) T cl Q a u subs) :
    CertifiedAnswer (.anc bm) T cl Q a u subs := by
  rcases h with ⟨rfl, hclo⟩ | ⟨rfl, G₁, G, h₁, hr, hcomp, hc, hsubs⟩
  · exact Or.inl ⟨rfl, hclo⟩
  · have hS1 : ∀ s ∈ ({posA a} : Finset SC), s ∈ cl := by simpa using ha
    have hI := hr.inv hcl (inv_init hS1)
    refine Or.inr ⟨rfl, G₁, G, h₁, hr, hcomp, hc,
      foldSpec_anc hI.toInvBase hcomp (hmode.mode hI), fun b hbQ => ⟨hsubs b hbQ, ?_⟩⟩
    intro _ _
    have hS2 : ∀ s ∈ ({posA a, negA b} : Finset SC), s ∈ cl := by
      intro s hs; simp at hs; rcases hs with rfl | rfl
      · exact ha
      · exact hneg b hbQ
    rcases decide (bm := bm) hcl (inv_init hS2) with hv | ⟨G', hr', hcomp', hc'⟩
    · exact Or.inl hv
    · have hI' := Reach.inv hcl hr' (inv_init hS2)
      exact Or.inr ⟨G', hr', hcomp', hc', foldSpec_anc hI'.toInvBase hcomp' (hmode.mode hI')⟩

end ContextCalculus.KoncludeHT
