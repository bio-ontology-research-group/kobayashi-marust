import ContextCalculus.OWLFrontend.RankedGeneralSelfReference
import ContextCalculus.OWLFrontend.GeneralSelfRows

/-! Optional ranked fallback, preserving the existing ordinary/Self routes.
The ranked branches enumerate all stacks supplied by the synthesized rank;
there is no exploration fuel. This does not assert that every regular role
system admits such a rank. -/
namespace ContextCalculus.OWLFrontend.RankedGeneral
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

/-- The second solver is evaluated only when the first declines. -/
def first (P Q : Ontology → Option RawHint → Option Bool)
    (O : Ontology) (hint : Option RawHint) : Option Bool :=
  match P O hint with
  | some v => some v
  | none => Q O hint

theorem first_sound {P Q : Ontology → Option RawHint → Option Bool}
    (hP : ConsSound P) (hQ : ConsSound Q) : ConsSound (first P Q) := by
  intro pat O hint v h
  unfold first at h
  cases hp : P O hint with
  | none => exact hQ pat O hint v (by simpa [hp] using h)
  | some w =>
    have hw : w = v := by simpa [hp] using h
    exact hP pat O hint v (hw ▸ hp)

theorem first_isSome (P Q : Ontology → Option RawHint → Option Bool)
    (O : Ontology) (hint : Option RawHint) :
    (first P Q O hint).isSome = true ↔
      (P O hint).isSome = true ∨ (Q O hint).isSome = true := by
  cases hp : P O hint <;> simp [first, hp]

theorem first_preserves {P Q : Ontology → Option RawHint → Option Bool}
    {O : Ontology} {hint : Option RawHint} {v : Bool} (h : P O hint = some v) :
    first P Q O hint = some v := by simp [first, h]

def legacy := first owlGeneralNominalConsistent owlGeneralSelfConsistent

def ranked := first owlRankedNominalConsistent owlRankedSelfConsistent

def consistent := first legacy ranked

theorem consistent_sound : ConsSound consistent :=
  first_sound
    (first_sound (fun pat _ _ _ h => owlGeneralNominalConsistent_sound pat h)
      generalSelfConsSound)
    (first_sound (fun pat _ _ _ h => owlRankedNominalConsistent_sound pat h)
      (fun pat _ _ _ h => owlRankedSelfConsistent_sound pat h))

/-- Every existing answer is preserved, including negative answers. -/
theorem consistent_preserves_legacy {O : Ontology} {hint : Option RawHint} {v : Bool}
    (h : legacy O hint = some v) : consistent O hint = some v := first_preserves h

def Admitted (O : Ontology) : Prop :=
  (GeneralNominalAdmitted O ∨ GeneralSelfAdmitted O) ∨
    (RankedNominalAdmitted O ∨ RankedSelfAdmitted O)

theorem consistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (consistent O hint).isSome = true ↔ Admitted O := by
  simp only [consistent, legacy, ranked, first_isSome,
    owlGeneralNominalConsistent_isSome_iff, owlGeneralSelfConsistent_isSome_iff,
    owlRankedNominalConsistent_isSome_iff, owlRankedSelfConsistent_isSome_iff, Admitted]

/-- These guards decide admission without running model search. -/
def admittedB (O : Ontology) : Bool :=
  (generalNominalAdmittedB O || generalSelfAdmittedB O) ||
    (rankedNominalAdmittedB O || rankedSelfAdmittedB O)

theorem admittedB_iff (O : Ontology) : admittedB O = true ↔ Admitted O := by
  simp only [admittedB, Bool.or_eq_true, generalNominalAdmittedB_iff,
    generalSelfAdmittedB_iff, rankedNominalAdmittedB_iff, rankedSelfAdmittedB_iff, Admitted]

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

end ContextCalculus.OWLFrontend.RankedGeneral
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.consistent_sound
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.consistent_preserves_legacy
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.consistent_isSome_iff
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.admittedB_iff
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.query_sound
#print axioms ContextCalculus.OWLFrontend.RankedGeneral.query_isSome_iff

#print axioms ContextCalculus.OWLFrontend.RankedGeneral.queryAdmittedB_iff
