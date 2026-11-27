import ContextCalculus.OWLFrontend.GeneralRuleQueries
import ContextCalculus.OWLFrontend.RuleReservedRoles

/-! All six typed general queries over DL-safe rules and object keys.
Reserve query roles without changing the named-individual grounding domain,
then add the counterexample only to the encoded source. -/
namespace ContextCalculus.OWLFrontend.GeneralRules
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

/-- Atomic source proposition represented by a typed query. -/
def queryAxiom : GeneralNominalQuery → Axiom
  | .sub a b => .subClassOf (.cls a) (.cls b)
  | .type c a => .classAssertion c a
  | .same a b => .sameIndividual [a,b]
  | .different a b => .differentIndividuals [a,b]
  | .role r a b => .objectPropertyAssertion r a b
  | .negativeRole r a b => .negativeObjectPropertyAssertion r a b

def typedEntails (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR)
    (q : GeneralNominalQuery) : Prop := EntailsAtR DM bi R (queryAxiom q)

theorem ordinary_entails_iff (DM : DatatypeMap) (O : Ontology) (q : GeneralNominalQuery) :
    q.entails DM O ↔ EntailsAt DM O (queryAxiom q) := by
  cases q <;> simp only [GeneralNominalQuery.entails, queryAxiom]
  simp only [EntailsSubAt, EntailsAt, Interp.sat, Interp.ext]

/-- Add only role declarations before grounding. Query individuals, both
named and anonymous, are introduced only by the later counterexample. -/
def typedSource (R : OntologyR) (q : GeneralNominalQuery) : Option Ontology :=
  RuleReservedRoles.encode R (queryAxiom q).objectPropertyNames

theorem typedSource_entails (DM : DatatypeMap) [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {q : GeneralNominalQuery} {O : Ontology}
    (h : typedSource R q = some O) :
    typedEntails DM bi R q ↔ q.entails DM O := by
  rw [ordinary_entails_iff]
  exact RuleReservedRoles.entails_encode bi h (queryAxiom q) (fun _ hr => hr)

def typedQuery (R : OntologyR) (q : GeneralNominalQuery) (hint : Option RawHint) : Option Bool :=
  (typedSource R q).bind fun O => StrongGeneral.query O q hint

theorem typedQuery_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {q : GeneralNominalQuery} {hint : Option RawHint} {v : Bool}
    (h : typedQuery R q hint = some v) :
    v = true ↔ typedEntails (owl2MapP pat) bi R q := by
  obtain ⟨O,hO,hv⟩ := Option.bind_eq_some_iff.1 h
  rw [typedSource_entails (owl2MapP pat) bi hO]
  exact StrongGeneral.query_sound pat hv

def typedQueryAdmittedB (R : OntologyR) (q : GeneralNominalQuery) : Bool :=
  (typedSource R q).any fun O => StrongGeneral.queryAdmittedB O q

/-- Exact search-free admission of the actual reserved/grounded source and
its actual typed counterexample. Source grounding restrictions still apply. -/
theorem typedQuery_isSome_iff (R : OntologyR) (q : GeneralNominalQuery) (hint : Option RawHint) :
    (typedQuery R q hint).isSome = true ↔ typedQueryAdmittedB R q = true := by
  unfold typedQuery typedQueryAdmittedB
  cases h : typedSource R q with
  | none => simp [h]
  | some O => simpa [h] using (StrongGeneral.queryAdmittedB_iff O q hint).symm

/-- Completeness and exactness for both positive and negative answers.
The only domain premise is the executable transformed-source admission. -/
theorem typedQuery_result_iff (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    (R : OntologyR) (q : GeneralNominalQuery) (hint : Option RawHint) (v : Bool) :
    typedQuery R q hint = some v ↔ typedQueryAdmittedB R q = true ∧
      (v = true ↔ typedEntails (owl2MapP pat) bi R q) := by
  constructor
  · intro h
    exact ⟨(typedQuery_isSome_iff R q hint).1 (by simp [h]),typedQuery_sound pat bi h⟩
  · rintro ⟨ha,he⟩
    have hs := (typedQuery_isSome_iff R q hint).2 ha
    cases h : typedQuery R q hint with
    | none => simp [h] at hs
    | some w =>
      have hw := typedQuery_sound pat bi h
      have heq : w = v := by cases w <;> cases v <;> simp_all
      simpa [heq] using h

end ContextCalculus.OWLFrontend.GeneralRules
#print axioms ContextCalculus.OWLFrontend.GeneralRules.typedSource_entails
#print axioms ContextCalculus.OWLFrontend.GeneralRules.typedQuery_sound
#print axioms ContextCalculus.OWLFrontend.GeneralRules.typedQuery_isSome_iff
#print axioms ContextCalculus.OWLFrontend.GeneralRules.typedQuery_result_iff
