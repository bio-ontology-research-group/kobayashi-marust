import ContextCalculus.OWL.DomainEquiv
import ContextCalculus.OWL.EntailsAt

/-!
# Complete finite-domain reduction for a nominal cover

The finite-cover route uses `Thing ⊑ OneOf cover` to reduce arbitrary models
to domains `Fin m`, with `0 < m ≤ cover.length`. This file proves that reduction
for the actual OWL direct semantics, without a unique-name assumption and
without restrictions on the other axioms. Duplicate cover names and names
that denote the same object are permitted.

This is the model-size and countermodel foundation of the route. It does not
identify the Rust Tseitin clauses or CDCL implementation with these semantics;
that executable refinement remains a separate certification obligation.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover

open ContextCalculus.OWL

variable {DM : DatatypeMap} {Domain : Type}

/-- Every object is the denotation of a listed individual. -/
def Covers (I : Interp DM Domain) (cover : List Individual) : Prop :=
  ∀ x, ∃ a ∈ cover, x = I.ind a

/-- A cover axiom in the ontology supplies the domain cover in every model. -/
theorem covers_of_model {O : Ontology} {I : Interp DM Domain}
    {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hI : Model O I) : Covers I cover := by
  have h := hI _ hc
  simp only [Interp.sat, Interp.ext] at h
  exact fun x => h x trivial

/-- The actual domain is bijective with a positive finite index set no larger
than the cover. Distinct individual names need not have distinct indices. -/
theorem exists_domain_equiv [Nonempty Domain] (I : Interp DM Domain)
    (cover : List Individual) (hc : Covers I cover) :
    ∃ m : Nat, 0 < m ∧ m ≤ cover.length ∧ Nonempty (Fin m ≃ Domain) := by
  classical
  let f : Fin cover.length → Domain := fun i => I.ind (cover.get i)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, ha, hx⟩ := hc x
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
    exact ⟨i, by simp only [f, hi, hx]⟩
  letI : Fintype Domain := Fintype.ofSurjective f hf
  refine ⟨Fintype.card Domain, Fintype.card_pos, ?_, ⟨(Fintype.equivFin Domain).symm⟩⟩
  simpa using Fintype.card_le_of_surjective f hf

/-- The block index of each cover entry after reindexing the domain. -/
def coverBlock (I : Interp DM Domain) (cover : List Individual)
    {m : Nat} (e : Fin m ≃ Domain) (i : Fin cover.length) : Fin m :=
  e.symm (I.ind (cover.get i))

/-- The cover induces exactly its equality partition: every block occurs,
and two entries share a block exactly when they denote the same object. -/
theorem cover_partition_exact (I : Interp DM Domain) (cover : List Individual)
    (hc : Covers I cover) {m : Nat} (e : Fin m ≃ Domain) :
    Function.Surjective (coverBlock I cover e) ∧
      ∀ i j, coverBlock I cover e i = coverBlock I cover e j ↔
        I.ind (cover.get i) = I.ind (cover.get j) := by
  constructor
  · intro x
    obtain ⟨a, ha, hx⟩ := hc (e x)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
    refine ⟨i, e.injective ?_⟩
    simpa only [coverBlock, e.apply_symm_apply, hi] using hx.symm
  · intro i j
    exact e.symm.injective.eq_iff

/-- Every covered OWL model can be represented on one of the enumerated
finite domains, preserving every axiom and every class expression. -/
theorem model_reduction [Nonempty Domain] {O : Ontology} (I : Interp DM Domain)
    (cover : List Individual) (hc : Covers I cover) (hI : Model O I) :
    ∃ (m : Nat) (e : Fin m ≃ Domain) (J : Interp DM (Fin m)),
      0 < m ∧ m ≤ cover.length ∧ Model O J ∧
        (∀ c x, J.ext c x ↔ I.ext c (e x)) ∧
        (∀ a, e (J.ind a) = I.ind a) := by
  obtain ⟨m, hm, hb, ⟨e⟩⟩ := exists_domain_equiv I cover hc
  exact ⟨m, e, I.reindex e, hm, hb, (model_reindex I e O).2 hI,
    I.reindex_ext e, fun a => e.apply_symm_apply (I.ind a)⟩

/-- Consistency of a covered ontology is exactly existence of a model over
one of the finite domains. The data domain remains fixed by `DM`. -/
theorem consistent_iff_finite {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms) :
    (∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I) ↔
      ∃ (m : Nat) (_ : 0 < m) (_ : m ≤ cover.length) (I : Interp DM (Fin m)),
        Model O I := by
  constructor
  · rintro ⟨D, hD, I, hI⟩
    letI := hD
    obtain ⟨m, e, J, hm, hb, hJ, -, -⟩ :=
      model_reduction I cover (covers_of_model hc hI) hI
    exact ⟨m, hm, hb, J, hJ⟩
  · rintro ⟨m, hm, -, I, hI⟩
    exact ⟨Fin m, ⟨⟨0, hm⟩⟩, I, hI⟩

/-- Every counterexample to a subclass claim has a representative on one of
those finite domains. This is the completeness justification for exhausting
all partitions and domain elements. -/
theorem entailsSubAt_iff_finite {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms) (A B : IRI) :
    EntailsSubAt DM O A B ↔
      ∀ (m : Nat), 0 < m → m ≤ cover.length →
        ∀ (I : Interp DM (Fin m)), Model O I → ∀ x, I.cls A x → I.cls B x := by
  constructor
  · intro h m hm _ I hI x hx
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact h (Fin m) I hI x hx
  · intro h D hD I hI x hx
    obtain ⟨m, hm, hb, ⟨e⟩⟩ := exists_domain_equiv I cover (covers_of_model hc hI)
    have hJ := (model_reindex I e O).2 hI
    have hy : (I.reindex e).cls A (e.symm x) := by simpa [Interp.reindex] using hx
    have hz := h m hm hb (I.reindex e) hJ (e.symm x) hy
    simpa [Interp.reindex] using hz

/-- The same finite-domain reduction is complete for every OWL axiom query,
including individual equality, role assertions and keys. -/
theorem entails_iff_finite {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms) (ax : Axiom) :
    Entails O ax ↔
      ∀ (DM : DatatypeMap) (m : Nat), 0 < m → m ≤ cover.length →
        ∀ (I : Interp DM (Fin m)), Model O I → I.sat ax.namedIndividuals ax := by
  constructor
  · intro h DM m hm _ I hI
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact h DM (Fin m) I hI
  · intro h DM D hD I hI
    obtain ⟨m, hm, hb, ⟨e⟩⟩ := exists_domain_equiv I cover (covers_of_model hc hI)
    exact (I.reindex_sat e ax.namedIndividuals ax).1
      (h DM m hm hb (I.reindex e) ((model_reindex I e O).2 hI))

#print axioms entails_iff_finite
#print axioms cover_partition_exact
#print axioms exists_domain_equiv
#print axioms model_reduction
#print axioms consistent_iff_finite
#print axioms entailsSubAt_iff_finite

end ContextCalculus.OWLFrontend.FiniteCover
