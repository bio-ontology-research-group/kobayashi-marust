import ContextCalculus.OWLFrontend.FiniteCoverDecision

/-!
Check a complete finite-cover classification candidate against the original
OWL ontology. Both present and absent inclusion bits are checked, as are all
class satisfiability bits, consistency and the complete source class signature.
The candidate supplies no axioms or trusted vocabulary.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.OWL

structure PublicationRow where
  iri : IRI
  /-- `none` claims that the class is unsatisfiable. A list is its strict
  named-superclass row and also claims that the class is satisfiable. -/
  supers : Option (List IRI)

structure Publication where
  consistent : Bool
  rows : List PublicationRow

def Publication.names (p : Publication) : List IRI := p.rows.map (·.iri)

def signatureB (O : Ontology) (p : Publication) : Bool :=
  p.names.all O.classNames.contains &&
    (O.classNames.all p.names.contains && Decidable.decide p.names.Nodup)

theorem signatureB_exact (O : Ontology) (p : Publication) :
    signatureB O p = true ↔
      (∀ a ∈ p.names, a ∈ O.classNames) ∧
      (∀ a ∈ O.classNames, a ∈ p.names) ∧ p.names.Nodup := by
  simp [signatureB, List.all_eq_true]

theorem unsatisfiable_iff_entailsBottom (O : Ontology) (a : IRI) :
    Unsatisfiable O a ↔ Entails O (.subClassOf (.cls a) .nothing) := by
  simp only [Unsatisfiable, Entails, Interp.sat, Interp.ext]

def rowB {O : Ontology} (P : Prepared O) (row : PublicationRow) : Bool :=
  match row.supers with
  | none => entailsB O P.cover (.subClassOf (.cls row.iri) .nothing)
  | some supers =>
      !entailsB O P.cover (.subClassOf (.cls row.iri) .nothing) &&
        (supers.all (fun b => O.classNames.contains b && !(b == row.iri)) &&
         O.classNames.all (fun b => (b == row.iri) ||
           (supers.contains b == entailsB O P.cover (.subClassOf (.cls row.iri) (.cls b)))))

/-- Exact row meaning, including negative inclusions and the absence of
foreign/self labels in the published strict-superclass list. -/
def RowExact (O : Ontology) (row : PublicationRow) : Prop :=
  match row.supers with
  | none => Unsatisfiable O row.iri
  | some supers =>
      ¬ Unsatisfiable O row.iri ∧
        (∀ b ∈ supers, b ∈ O.classNames ∧ b ≠ row.iri) ∧
        ∀ b ∈ O.classNames, b = row.iri ∨ (b ∈ supers ↔ EntailsSub O row.iri b)

theorem rowB_exact {O : Ontology} (P : Prepared O) (row : PublicationRow) :
    rowB P row = true ↔ RowExact O row := by
  have hu := entailsB_exact P.cover_mem P.supported
    (.subClassOf (.cls row.iri) .nothing) (by simp [supportedAxiom, supportedClass])
  rw [← unsatisfiable_iff_entailsBottom] at hu
  have he := entailsSubB_exact P.cover_mem P.supported row.iri
  cases h : row.supers with
  | none => simpa [rowB, RowExact, h] using hu
  | some supers =>
      simp only [rowB, RowExact, h, Bool.and_eq_true, FiniteInterpretation.bool_not,
        hu, List.all_eq_true, Bool.or_eq_true, FiniteInterpretation.bool_eq_iff, he]
      simp

def checkPrepared {O : Ontology} (P : Prepared O) (p : Publication) : Bool :=
  signatureB O p && ((p.consistent == consistentB O P.cover) && p.rows.all (rowB P))

/-- Acceptance fixes the complete source vocabulary and all publication bits
under the direct OWL semantics, independently of the candidate producer. -/
theorem checkPrepared_exact {O : Ontology} (P : Prepared O) (p : Publication)
    (DM : DatatypeMap) :
    checkPrepared P p = true ↔
      ((∀ a ∈ p.names, a ∈ O.classNames) ∧
       (∀ a ∈ O.classNames, a ∈ p.names) ∧ p.names.Nodup) ∧
      ((p.consistent = true ↔
        ∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I) ∧
       ∀ row ∈ p.rows, RowExact O row) := by
  simp only [checkPrepared, Bool.and_eq_true, signatureB_exact,
    FiniteInterpretation.bool_eq_iff, consistentB_exact (DM := DM) P.cover_mem P.supported,
    List.all_eq_true, rowB_exact]

/-- External candidates are checked only after validating source support
and locating a cover in the actual source axiom list. -/
def checkPublication (O : Ontology) (p : Publication) : Except String Bool := do
  let P ← prepare O
  pure (checkPrepared P p)

theorem checkPublication_sound {O : Ontology} {p : Publication}
    (h : checkPublication O p = .ok true) (DM : DatatypeMap) :
    (∀ a, a ∈ p.names ↔ a ∈ O.classNames) ∧ p.names.Nodup ∧
    (p.consistent = true ↔
      ∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I) ∧
    ∀ row ∈ p.rows, RowExact O row := by
  unfold checkPublication at h
  cases hp : prepare O with
  | error e => simp [hp] at h
  | ok P =>
      simp [hp] at h
      obtain ⟨⟨hsub, hsup, hnd⟩, hcon, hrows⟩ := (checkPrepared_exact P p DM).1 h
      exact ⟨fun a => ⟨hsub a, hsup a⟩, hnd, hcon, hrows⟩

/-- Every non-reflexive bit in a satisfiable class row is exact, including
absence from the row. The source signature is fixed separately above. -/
theorem checked_inclusion_iff {O : Ontology} {p : Publication}
    (h : checkPublication O p = .ok true) {row : PublicationRow} (hr : row ∈ p.rows)
    {supers : List IRI} (hs : row.supers = some supers) {b : IRI}
    (hb : b ∈ O.classNames) (hne : b ≠ row.iri) :
    b ∈ supers ↔ EntailsSub O row.iri b := by
  have he := (checkPublication_sound h DatatypeMap.trivial).2.2.2 row hr
  simp only [RowExact, hs] at he
  exact (he.2.2 b hb).resolve_left hne

#print axioms signatureB_exact
#print axioms rowB_exact
#print axioms checkPrepared_exact
#print axioms checkPublication_sound
#print axioms checked_inclusion_iff

end ContextCalculus.OWLFrontend.FiniteCover
