import ContextCalculus.OWLFrontend.FiniteModelEnumeration

/-!
Executable complete reference decisions for object-only ontologies containing
an explicit nominal cover. Every positive domain size through the cover length
is searched; there is no arbitrary bound or fuel. A failed exhaustive search
is an entailment result only after source and query support have been checked.

This is a reference enumerator, not a correctness proof of the Rust SAT solver.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.OWL

/-- Search every nonempty domain no larger than the nominal cover. -/
def anyBounded (V : Vocabulary) (bound : Nat)
    (p : (n : Nat) → FiniteInterpretation (n + 1) → Bool) : Bool :=
  (List.range bound).any fun n => anyInterpretation V n (p n)

theorem anyBounded_exact (V : Vocabulary) (bound : Nat)
    (p : (n : Nat) → FiniteInterpretation (n + 1) → Bool)
    (hp : ∀ n I J, V.Agrees I J → p n I = p n J) :
    anyBounded V bound p = true ↔
      ∃ n, n < bound ∧ ∃ I, p n I = true := by
  simp only [anyBounded, List.any_eq_true, List.mem_range,
    anyInterpretation_exact V _ _ (hp _)]

def consistentB (O : Ontology) (cover : List Individual) : Bool :=
  anyBounded (Vocabulary.ofOntologyQuery O none) cover.length fun _ I => I.checkModel O

def counterexampleB (O : Ontology) (cover : List Individual) (q : Axiom) : Bool :=
  anyBounded (Vocabulary.ofOntologyQuery O (some q)) cover.length fun _ I =>
    I.checkModel O && !I.evalAxiom q

def entailsB (O : Ontology) (cover : List Individual) (q : Axiom) : Bool :=
  !counterexampleB O cover q

theorem consistentB_checked (O : Ontology) (cover : List Individual) :
    consistentB O cover = true ↔
      ∃ n, n < cover.length ∧ ∃ I : FiniteInterpretation (n + 1), I.checkModel O = true := by
  exact anyBounded_exact _ _ _ fun _ _ _ h => Vocabulary.checkModel_eq h

theorem counterexampleB_checked (O : Ontology) (cover : List Individual) (q : Axiom) :
    counterexampleB O cover q = true ↔
      ∃ n, n < cover.length ∧ ∃ I : FiniteInterpretation (n + 1),
        I.checkModel O = true ∧ ¬ I.evalAxiom q = true := by
  have h := anyBounded_exact (Vocabulary.ofOntologyQuery O (some q)) cover.length
    (fun _ I => I.checkModel O && !I.evalAxiom q) (by
      intro _ I J ha
      dsimp only
      rw [Vocabulary.checkModel_eq ha, Vocabulary.query_eq ha])
  simpa only [counterexampleB, Bool.and_eq_true, FiniteInterpretation.bool_not] using h

/-- Complete consistency decision at any fixed datatype map. All checked
constructs are object-only, so the same Boolean decision works for every map. -/
theorem consistentB_exact {DM : DatatypeMap} {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true) :
    consistentB O cover = true ↔
      ∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I := by
  rw [consistent_iff_checked hc hs, consistentB_checked]
  constructor
  · rintro ⟨n, hn, I, hI⟩
    exact ⟨n + 1, Nat.zero_lt_succ _, hn, I, hI⟩
  · rintro ⟨m, hm, hb, I, hI⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact ⟨n, hb, I, hI⟩

theorem evalAxiom_ofMeaning {DM : DatatypeMap} {n : Nat} (I : Interp DM (Fin n))
    (q : Axiom) (hs : supportedAxiom q = true) :
    (FiniteInterpretation.ofMeaning I).evalAxiom q = true ↔ I.sat q.namedIndividuals q := by
  rw [FiniteInterpretation.evalAxiom_exact (FiniteInterpretation.ofMeaning I) DM
    q.namedIndividuals q hs]
  exact supported_sat_congr (FiniteInterpretation.ofMeaning_cls I DM)
    (FiniteInterpretation.ofMeaning_role I DM) (FiniteInterpretation.ofMeaning_ind I DM)
    q.namedIndividuals q hs

/-- Positive entailment for every supported axiom, including arbitrary
object-class inclusions, assertions, equality and property axioms. -/
theorem entailsB_exact {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true)
    (q : Axiom) (hq : supportedAxiom q = true) :
    entailsB O cover q = true ↔ Entails O q := by
  rw [entailsB, FiniteInterpretation.bool_not, counterexampleB_checked]
  constructor
  · intro hn
    apply (entails_iff_finite hc q).2
    intro DM m hm hb I hI
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    by_contra hf
    apply hn
    refine ⟨n, hb, FiniteInterpretation.ofMeaning I,
      (FiniteInterpretation.checkModel_ofMeaning I O hs).2 hI, ?_⟩
    exact fun he => hf ((evalAxiom_ofMeaning I q hq).1 he)
  · intro he
    rintro ⟨n, _, I, hm, hqfalse⟩
    apply hqfalse
    apply (I.evalAxiom_exact DatatypeMap.trivial q.namedIndividuals q hq).2
    exact he DatatypeMap.trivial (Fin (n + 1)) (I.meaning _) (I.checkModel_sound _ O hm)

theorem counterexampleB_exact {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true)
    (q : Axiom) (hq : supportedAxiom q = true) :
    counterexampleB O cover q = true ↔ ¬ Entails O q := by
  rw [← entailsB_exact hc hs q hq]
  cases h : counterexampleB O cover q <;> simp [entailsB, h]

/-- Named-class inclusion is a specialization of the general axiom decision. -/
theorem entailsSubB_exact {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true) (A B : IRI) :
    entailsB O cover (.subClassOf (.cls A) (.cls B)) = true ↔ EntailsSub O A B := by
  rw [entailsB_exact hc hs _ (by simp [supportedAxiom, supportedClass])]
  exact (entailsSub_iff_entails O A B).symm

/-- An empty cover permits no nonempty domain. -/
@[simp] theorem consistentB_empty (O : Ontology) : consistentB O [] = false := rfl

@[simp] theorem counterexampleB_empty (O : Ontology) (q : Axiom) :
    counterexampleB O [] q = false := rfl

@[simp] theorem entailsB_empty (O : Ontology) (q : Axiom) : entailsB O [] q = true := rfl

/-- Locate an actual source cover and retain its membership proof. No
decidable equality on the recursive OWL syntax is needed for this scan. -/
def findCover : (axs : List Axiom) →
    Option {cover : List Individual // Axiom.subClassOf .thing (.oneOf cover) ∈ axs}
  | [] => none
  | .subClassOf .thing (.oneOf cover) :: _ => some ⟨cover, List.mem_cons_self⟩
  | ax :: axs => (findCover axs).map fun c => ⟨c.val, List.mem_cons_of_mem ax c.property⟩

structure Prepared (O : Ontology) where
  cover : List Individual
  cover_mem : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms
  supported : ∀ ax ∈ O.axioms, supportedAxiom ax = true

/-- Reject unsupported source constructors and ontologies lacking a cover.
There is no bound on the number of names, the cover size or the search. -/
def prepare (O : Ontology) : Except String (Prepared O) :=
  if hs : O.axioms.all supportedAxiom = true then
    match findCover O.axioms with
    | none => .error "no explicit nominal cover"
    | some c => .ok ⟨c.val, c.property, List.all_eq_true.mp hs⟩
  else .error "unsupported source axiom"

/-- No query requests consistency; a supported query requests entailment.
The caller must report resource interruption separately, never as a result. -/
def decide (O : Ontology) (query : Option Axiom) : Except String Bool := do
  let P ← prepare O
  match query with
  | none => pure (consistentB O P.cover)
  | some q =>
      if supportedAxiom q then pure (entailsB O P.cover q)
      else .error "unsupported query axiom"

theorem decide_consistency_exact {DM : DatatypeMap} {O : Ontology} (P : Prepared O)
    (hp : prepare O = .ok P) :
    decide O none = .ok true ↔
      ∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I := by
  simpa [decide, hp] using (consistentB_exact (DM := DM) P.cover_mem P.supported)

theorem decide_entailment_exact {O : Ontology} (P : Prepared O)
    (hp : prepare O = .ok P) (q : Axiom) (hq : supportedAxiom q = true) :
    decide O (some q) = .ok true ↔ Entails O q := by
  simpa [decide, hp, hq] using (entailsB_exact P.cover_mem P.supported q hq)

#print axioms consistentB_exact
#print axioms entailsB_exact
#print axioms counterexampleB_exact
#print axioms entailsSubB_exact
#print axioms decide_consistency_exact
#print axioms decide_entailment_exact

end ContextCalculus.OWLFrontend.FiniteCover
