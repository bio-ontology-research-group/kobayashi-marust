import ContextCalculus.OWLFrontend.GeneralSelfReference

/-! Typed source queries for the general nominal Self route. Counterexample
extensions are bound to the same source before all proved transformations. -/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

def queryUsing (P : Ontology → Option RawHint → Option Bool)
    (O : Ontology) (q : GeneralNominalQuery) (hint : Option RawHint) : Option Bool :=
  rowG P O (q.counterexample O) hint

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
theorem queryUsing_sound {P : Ontology → Option RawHint → Option Bool} (hP : ConsSound P) (pat : String → String → Prop)
    {O : Ontology} {q : GeneralNominalQuery} {hint : Option RawHint} {v : Bool}
    (h : queryUsing P O q hint = some v) :
    v = true ↔ q.entails (owl2MapP pat) O := by
  cases q with
  | sub a b => exact rowGSub_sound hP pat h
  | type c a =>
      obtain ⟨hO,hL,hv⟩ := rowG_of hP pat h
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
      obtain ⟨hO,hL,hv⟩ := rowG_of hP pat h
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
      obtain ⟨hO,hL,hv⟩ := rowG_of hP pat h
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
      obtain ⟨hO,hL,hv⟩ := rowG_of hP pat h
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
      obtain ⟨hO,hL,hv⟩ := rowG_of hP pat h
      rw [hv, consistentAt_iff_not, not_not]
      constructor
      · intro hi D _ I hI hc
        exact hi D I ((model_addAxs_noKey hO hL I).2 ⟨hI, by
          simpa [GeneralNominalQuery.counterexample, Interp.sat] using hc⟩)
      · intro he D _ I hI
        obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
        exact he D I hI (hs (.objectPropertyAssertion r a b) (by simp [GeneralNominalQuery.counterexample]))


theorem generalSelfConsSound : ConsSound owlGeneralSelfConsistent :=
  fun pat _ _ _ h => owlGeneralSelfConsistent_sound pat h

def owlGeneralSelfQuery (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) : Option Bool := queryUsing owlGeneralSelfConsistent O q hint

theorem owlGeneralSelfQuery_sound (pat : String → String → Prop)
    {O : Ontology} {q : GeneralNominalQuery} {hint : Option RawHint} {v : Bool}
    (h : owlGeneralSelfQuery O q hint = some v) :
    v = true ↔ q.entails (owl2MapP pat) O :=
  queryUsing_sound generalSelfConsSound pat h

theorem owlGeneralSelfQuery_isSome_iff (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) :
    (owlGeneralSelfQuery O q hint).isSome = true ↔
      (addAxs O (q.counterexample O)).noKey = true ∧
        GeneralSelfAdmitted (addAxs O (q.counterexample O)) := by
  unfold owlGeneralSelfQuery queryUsing rowG
  by_cases hk : (addAxs O (q.counterexample O)).noKey = true
  · rw [if_pos hk, Option.isSome_map, owlGeneralSelfConsistent_isSome_iff]
    simp only [hk, true_and]
  · rw [if_neg hk]
    simp [hk]

def generalSelfQueryAdmittedB (O : Ontology) (q : GeneralNominalQuery) : Bool :=
  let X := addAxs O (q.counterexample O)
  X.noKey && generalSelfAdmittedB X

theorem generalSelfQueryAdmittedB_iff (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) : generalSelfQueryAdmittedB O q = true ↔
      (owlGeneralSelfQuery O q hint).isSome = true := by
  rw [owlGeneralSelfQuery_isSome_iff]
  simp only [generalSelfQueryAdmittedB, Bool.and_eq_true, generalSelfAdmittedB_iff]

end ContextCalculus.OWLFrontend
#print axioms ContextCalculus.OWLFrontend.owlGeneralSelfQuery_sound
#print axioms ContextCalculus.OWLFrontend.owlGeneralSelfQuery_isSome_iff

#print axioms ContextCalculus.OWLFrontend.generalSelfQueryAdmittedB_iff
