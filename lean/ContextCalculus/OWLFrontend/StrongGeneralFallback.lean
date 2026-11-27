import ContextCalculus.OWLFrontend.StrongGeneralSelfReference
import ContextCalculus.OWLFrontend.RankedGeneralFallback

/-! Automatic strong-order role compilation as a preserving source fallback.
Every answer refers to the original OWL ontology and datatype map, and typed
query admission checks the exact counterexample ontology. Existing ordinary,
Self, and ranked answers, including false answers, retain precedence. -/
namespace ContextCalculus.OWLFrontend.StrongGeneral
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open RankedGeneral (first first_sound first_isSome first_preserves)

def strong := first owlStrongNominalConsistent owlStrongSelfConsistent

def consistent := first RankedGeneral.consistent strong

theorem consistent_sound : ConsSound consistent :=
  first_sound RankedGeneral.consistent_sound
    (first_sound (fun pat _ _ _ h => owlStrongNominalConsistent_sound pat h)
      (fun pat _ _ _ h => owlStrongSelfConsistent_sound pat h))

theorem consistent_preserves_ranked {O : Ontology} {hint : Option RawHint} {v : Bool}
    (h : RankedGeneral.consistent O hint = some v) : consistent O hint = some v :=
  first_preserves h

def Admitted (O : Ontology) : Prop :=
  RankedGeneral.Admitted O ∨ (StrongNominalAdmitted O ∨ StrongSelfAdmitted O)

theorem consistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (consistent O hint).isSome = true ↔ Admitted O := by
  simp only [consistent, strong, first_isSome, RankedGeneral.consistent_isSome_iff,
    owlStrongNominalConsistent_isSome_iff, owlStrongSelfConsistent_isSome_iff, Admitted]

def admittedB (O : Ontology) : Bool :=
  RankedGeneral.admittedB O || (strongNominalAdmittedB O || strongSelfAdmittedB O)

theorem admittedB_iff (O : Ontology) : admittedB O = true ↔ Admitted O := by
  simp only [admittedB, Bool.or_eq_true, RankedGeneral.admittedB_iff,
    strongNominalAdmittedB_iff, strongSelfAdmittedB_iff, Admitted]

def query (O : Ontology) (q : GeneralNominalQuery) (hint : Option RawHint) : Option Bool :=
  queryUsing consistent O q hint

theorem query_sound (pat : String → String → Prop)
    {O : Ontology} {q : GeneralNominalQuery} {hint : Option RawHint} {v : Bool}
    (h : query O q hint = some v) : v = true ↔ q.entails (owl2MapP pat) O :=
  queryUsing_sound consistent_sound pat h

theorem query_isSome_iff (O : Ontology) (q : GeneralNominalQuery) (hint : Option RawHint) :
    (query O q hint).isSome = true ↔
      (addAxs O (q.counterexample O)).noKey = true ∧
        Admitted (addAxs O (q.counterexample O)) := by
  unfold query queryUsing rowG
  by_cases hk : (addAxs O (q.counterexample O)).noKey = true
  · rw [if_pos hk, Option.isSome_map, consistent_isSome_iff]
    simp only [hk, true_and]
  · rw [if_neg hk]
    simp [hk]

/-- Admission of the exact source extension used by the typed query. -/
def queryAdmittedB (O : Ontology) (q : GeneralNominalQuery) : Bool :=
  let X := addAxs O (q.counterexample O)
  X.noKey && admittedB X

theorem queryAdmittedB_iff (O : Ontology) (q : GeneralNominalQuery)
    (hint : Option RawHint) : queryAdmittedB O q = true ↔
      (query O q hint).isSome = true := by
  rw [query_isSome_iff]
  simp only [queryAdmittedB, Bool.and_eq_true, admittedB_iff]


/-- Total exact answers on the admitted source domain, for every hint. -/
theorem consistent_true_iff (pat : String → String → Prop) {O : Ontology}
    (ha : Admitted O) (hint : Option RawHint) :
    consistent O hint = some true ↔ ConsistentAt (owl2MapP pat) O := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((consistent_isSome_iff O hint).2 ha)
  rw [hv, Option.some.injEq, consistent_sound pat O hint v hv]

/-- Total exact typed query answers on the checked counterexample domain. -/
theorem query_true_iff (pat : String → String → Prop) {O : Ontology}
    {q : GeneralNominalQuery} (ha : queryAdmittedB O q = true) (hint : Option RawHint) :
    query O q hint = some true ↔ q.entails (owl2MapP pat) O := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((queryAdmittedB_iff O q hint).1 ha)
  rw [hv, Option.some.injEq, query_sound pat hv]

end ContextCalculus.OWLFrontend.StrongGeneral
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.consistent_sound
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.consistent_preserves_ranked
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.consistent_isSome_iff
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.admittedB_iff
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.query_sound
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.query_isSome_iff
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.queryAdmittedB_iff

#print axioms ContextCalculus.OWLFrontend.StrongGeneral.consistent_true_iff
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.query_true_iff
