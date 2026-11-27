import ContextCalculus.OWLFrontend.SROIQGeneralReference
import ContextCalculus.OWLFrontend.RowsG

/-! Source-bound queries for the general nominal reference. Query individuals
retain their named/anonymous tags. Counterexample axioms are appended before
anonymous renaming, so fresh query symbols share the same interpretation as
the source. Admission is stated on the actual extended ontology. -/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

/-- Six source query forms; type queries allow every admitted class expression. -/
inductive GeneralNominalQuery
  | sub (a b : IRI)
  | type (c : ClassExpr) (a : Individual)
  | same (a b : Individual)
  | different (a b : Individual)
  | role (r : ObjProp) (a b : Individual)
  | negativeRole (r : ObjProp) (a b : Individual)

def GeneralNominalQuery.counterexample (O : Ontology) : GeneralNominalQuery → List Axiom
  | .sub a b => subAxs O a b
  | .type c a => [.classAssertion (.not c) a]
  | .same a b => [.differentIndividuals [a,b]]
  | .different a b => [.sameIndividual [a,b]]
  | .role r a b => [.negativeObjectPropertyAssertion r a b]
  | .negativeRole r a b => [.objectPropertyAssertion r a b]

def GeneralNominalQuery.entails (DM : DatatypeMap) (O : Ontology) : GeneralNominalQuery → Prop
  | .sub a b => EntailsSubAt DM O a b
  | .type c a => EntailsAt DM O (.classAssertion c a)
  | .same a b => EntailsAt DM O (.sameIndividual [a,b])
  | .different a b => EntailsAt DM O (.differentIndividuals [a,b])
  | .role r a b => EntailsAt DM O (.objectPropertyAssertion r a b)
  | .negativeRole r a b => EntailsAt DM O (.negativeObjectPropertyAssertion r a b)

theorem generalNominalConsSound : ConsSound owlGeneralNominalConsistent :=
  fun pat _ _ _ h => owlGeneralNominalConsistent_sound pat h

def owlGeneralNominalQuery (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) : Option Bool :=
  rowG owlGeneralNominalConsistent O (q.counterexample O) hint

private theorem same_pair {DM : DatatypeMap} {D : Type} (I : Interp DM D)
    (N : List IRI) (a b : Individual) :
    I.sat N (.sameIndividual [a,b]) ↔ I.ind a = I.ind b := by
  simp only [Interp.sat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  simp [eq_comm]

private theorem different_pair {DM : DatatypeMap} {D : Type} (I : Interp DM D)
    (N : List IRI) (a b : Individual) :
    I.sat N (.differentIndividuals [a,b]) ↔ I.ind a ≠ I.ind b := by
  simp [Interp.sat]

/-- Every returned Boolean answers the original typed source query exactly. -/
theorem owlGeneralNominalQuery_sound (pat : String → String → Prop)
    {O : Ontology} {q : GeneralNominalQuery} {hint : Option RawHint} {v : Bool}
    (h : owlGeneralNominalQuery O q hint = some v) :
    v = true ↔ q.entails (owl2MapP pat) O := by
  cases q with
  | sub a b => exact rowGSub_sound generalNominalConsSound pat h
  | type c a =>
      obtain ⟨hO,hL,hv⟩ := rowG_of generalNominalConsSound pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI
        by_contra hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI,
          by simpa [GeneralNominalQuery.counterexample, Interp.sat, Interp.ext] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        have hc := he D I hI
        simp only [GeneralNominalQuery.counterexample, List.mem_singleton, forall_eq,
          Interp.sat, Interp.ext] at hs hc
        exact hs hc
  | same a b =>
      obtain ⟨hO,hL,hv⟩ := rowG_of generalNominalConsSound pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI
        apply (same_pair I _ a b).2
        by_contra hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI, by
          simpa only [GeneralNominalQuery.counterexample, List.mem_singleton, forall_eq,
            different_pair] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        have hc := (same_pair I _ a b).1 (he D I hI)
        exact (different_pair I _ a b).1 (hs _ (by simp [GeneralNominalQuery.counterexample])) hc
  | different a b =>
      obtain ⟨hO,hL,hv⟩ := rowG_of generalNominalConsSound pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI
        apply (different_pair I _ a b).2
        intro hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI, by
          simpa only [GeneralNominalQuery.counterexample, List.mem_singleton, forall_eq,
            same_pair] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        exact (different_pair I _ a b).1 (he D I hI)
          ((same_pair I _ a b).1 (hs _ (by simp [GeneralNominalQuery.counterexample])))
  | role r a b =>
      obtain ⟨hO,hL,hv⟩ := rowG_of generalNominalConsSound pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI
        by_contra hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI, by
          simpa [GeneralNominalQuery.counterexample, Interp.sat] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        exact hs (.negativeObjectPropertyAssertion r a b) (by simp [GeneralNominalQuery.counterexample]) (he D I hI)
  | negativeRole r a b =>
      obtain ⟨hO,hL,hv⟩ := rowG_of generalNominalConsSound pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI, by
          simpa [GeneralNominalQuery.counterexample, Interp.sat] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        exact he D I hI (hs (.objectPropertyAssertion r a b) (by simp [GeneralNominalQuery.counterexample]))

/-- Returning an answer is equivalent to admitting the exact
counterexample ontology, including all source and query names. -/
theorem owlGeneralNominalQuery_isSome_iff (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) :
    (owlGeneralNominalQuery O q hint).isSome = true ↔
      (addAxs O (q.counterexample O)).noKey = true ∧
        GeneralNominalAdmitted (addAxs O (q.counterexample O)) := by
  unfold owlGeneralNominalQuery rowG
  by_cases hk : (addAxs O (q.counterexample O)).noKey = true
  · rw [if_pos hk, Option.isSome_map, owlGeneralNominalConsistent_isSome_iff]
    simp only [hk, true_and]
  · rw [if_neg hk]
    simp [hk]

/-- Executable admission inspection without invoking the solver. -/
def generalNominalQueryAdmittedB (O : Ontology) (q : GeneralNominalQuery) : Bool :=
  let X := addAxs O (q.counterexample O)
  X.noKey && generalNominalAdmittedB X

theorem generalNominalQueryAdmittedB_iff (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) :
    generalNominalQueryAdmittedB O q = true ↔
      (owlGeneralNominalQuery O q hint).isSome = true := by
  rw [owlGeneralNominalQuery_isSome_iff]
  simp only [generalNominalQueryAdmittedB, Bool.and_eq_true, generalNominalAdmittedB_iff]

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalQuery_sound
#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalQuery_isSome_iff

#print axioms ContextCalculus.OWLFrontend.generalNominalQueryAdmittedB_iff
