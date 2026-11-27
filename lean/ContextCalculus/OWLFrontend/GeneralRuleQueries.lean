import ContextCalculus.OWLFrontend.StrongGeneralFallback
import ContextCalculus.OWLFrontend.RuleQueryTransport

/-! Exact general nominal/ranked decisions over source DL-safe rules and
object keys. Ground the original named domain before introducing query
individuals. Data-property keys remain outside `rulesOntoK` admission. -/
namespace ContextCalculus.OWLFrontend.GeneralRules
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
variable {DM : DatatypeMap}

/-- Rules and object keys are encoded before any query extension. -/
def consistent (R : OntologyR) (hint : Option RawHint) : Option Bool :=
  (rulesOntoK R).bind fun O => StrongGeneral.consistent O hint

theorem consistent_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {hint : Option RawHint} {v : Bool}
    (h : consistent R hint = some v) :
    v = true ↔ ConsistentAtR (owl2MapP pat) bi R := by
  obtain ⟨O,hO,hv⟩ := Option.bind_eq_some_iff.1 h
  rw [consistentAtR_rulesOntoK bi hO]
  exact StrongGeneral.consistent_sound pat O hint v hv

def admittedB (R : OntologyR) : Bool := (rulesOntoK R).any StrongGeneral.admittedB

theorem consistent_isSome_iff (R : OntologyR) (hint : Option RawHint) :
    (consistent R hint).isSome = true ↔ admittedB R = true := by
  unfold consistent admittedB
  cases h : rulesOntoK R with
  | none => simp [h]
  | some O =>
    simpa [h] using (StrongGeneral.consistent_isSome_iff O hint).trans (StrongGeneral.admittedB_iff O).symm

/-- Atomic class and identity queries need only the already proved class/
individual model preservation. Type class IRIs include exact OWL built-ins;
subsumption compares ordinary class names. Individuals retain their tags. -/
inductive Query
  | sub (a b : IRI)
  | type (c : IRI) (a : Individual)
  | same (a b : Individual)
  | different (a b : Individual)

def Query.ordinary : Query → GeneralNominalQuery
  | .sub a b => .sub a b
  | .type c a => .type (clsOf c) a
  | .same a b => .same a b
  | .different a b => .different a b

def Query.entails (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR) : Query → Prop
  | .sub a b => EntailsSubCER DM bi R (.cls a) (.cls b)
  | .type c a => EntailsAtR DM bi R (.classAssertion (clsOf c) a)
  | .same a b => EntailsAtR DM bi R (.sameIndividual [a,b])
  | .different a b => EntailsAtR DM bi R (.differentIndividuals [a,b])

/-- Query constants, including fresh named and anonymous individuals, never
enter the source rule-grounding domain. -/
theorem entails_rulesOntoK [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOntoK R = some O) (q : Query) :
    q.entails DM bi R ↔ q.ordinary.entails DM O := by
  constructor
  · intro he
    cases q with
    | sub a b =>
      intro D _ I hI
      simpa only [Interp.ext] using he D I (modelR_of_rulesOntoK bi h I hI)
    | type c a => exact fun D _ I hI => he D I (modelR_of_rulesOntoK bi h I hI)
    | same a b => exact fun D _ I hI => he D I (modelR_of_rulesOntoK bi h I hI)
    | different a b => exact fun D _ I hI => he D I (modelR_of_rulesOntoK bi h I hI)
  · intro he
    cases q with
    | sub a b =>
      intro D _ I hI
      obtain ⟨J,hJ,hc,hi⟩ := model_extension_rulesOntoK bi h I hI
      simpa [Query.ordinary, GeneralNominalQuery.entails, EntailsSubAt, Interp.ext, hc] using he D J hJ
    | type c a =>
      intro D _ I hI
      obtain ⟨J,hJ,hc,hi⟩ := model_extension_rulesOntoK bi h I hI
      have ht := he D J hJ
      simp only [Query.ordinary, GeneralNominalQuery.entails, Interp.sat, clsOf] at ht ⊢
      split_ifs at ht ⊢ <;> simp_all [Interp.ext]
    | same a b =>
      intro D _ I hI
      obtain ⟨J,hJ,hc,hi⟩ := model_extension_rulesOntoK bi h I hI
      simpa [Query.ordinary, GeneralNominalQuery.entails, Interp.sat, hi] using he D J hJ
    | different a b =>
      intro D _ I hI
      obtain ⟨J,hJ,hc,hi⟩ := model_extension_rulesOntoK bi h I hI
      simpa [Query.ordinary, GeneralNominalQuery.entails, Interp.sat, hi] using he D J hJ

def query (R : OntologyR) (q : Query) (hint : Option RawHint) : Option Bool :=
  (rulesOntoK R).bind fun O => StrongGeneral.query O q.ordinary hint

theorem query_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {q : Query} {hint : Option RawHint} {v : Bool}
    (h : query R q hint = some v) :
    v = true ↔ q.entails (owl2MapP pat) bi R := by
  obtain ⟨O,hO,hv⟩ := Option.bind_eq_some_iff.1 h
  rw [entails_rulesOntoK bi hO]
  exact StrongGeneral.query_sound pat hv

def queryAdmittedB (R : OntologyR) (q : Query) : Bool :=
  (rulesOntoK R).any fun O => StrongGeneral.queryAdmittedB O q.ordinary

theorem query_isSome_iff (R : OntologyR) (q : Query) (hint : Option RawHint) :
    (query R q hint).isSome = true ↔ queryAdmittedB R q = true := by
  unfold query queryAdmittedB
  cases h : rulesOntoK R with
  | none => simp [h]
  | some O => simpa [h] using (StrongGeneral.queryAdmittedB_iff O q.ordinary hint).symm

end ContextCalculus.OWLFrontend.GeneralRules
#print axioms ContextCalculus.OWLFrontend.GeneralRules.consistent_sound
#print axioms ContextCalculus.OWLFrontend.GeneralRules.consistent_isSome_iff
#print axioms ContextCalculus.OWLFrontend.GeneralRules.entails_rulesOntoK
#print axioms ContextCalculus.OWLFrontend.GeneralRules.query_sound
#print axioms ContextCalculus.OWLFrontend.GeneralRules.query_isSome_iff
