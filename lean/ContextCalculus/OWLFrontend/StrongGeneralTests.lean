import ContextCalculus.OWLFrontend.StrongGeneralFallback
import ContextCalculus.OWL.Parse

/-! A source-level extension beyond the existing ranked union. The roles r,s
are equivalent and r∘r⊑s is transitivity modulo that equivalence. Evaluated
checks establish admission; exact decision theorems below connect every hint to
original OWL models/queries without evaluating the enormous model search. -/
namespace ContextCalculus.OWLFrontend.StrongGeneral.Tests
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def r : ObjProp := .named "http://ex/r"
def s : ObjProp := .named "http://ex/s"
def a : Individual := .named "http://ex/a"
def b : Individual := .named "http://ex/b"
def c : Individual := .anon "c"
def source : Ontology := ⟨[
  .equivalentObjectProperties [r,s],
  .subObjectPropertyOf [r,r] s,
  .objectPropertyAssertion r a b,
  .objectPropertyAssertion r b c]⟩

def sourceText : String := "Prefix(:=<http://ex/>)\nOntology(\nEquivalentObjectProperties(:r :s)\nSubObjectPropertyOf(ObjectPropertyChain(:r :r) :s)\nObjectPropertyAssertion(:r :a :b)\nObjectPropertyAssertion(:r :b _:c)\n)"
#guard reprStr (((OWL.parse sourceText).toOption.map (·.axioms)).getD []) == reprStr source.axioms

-- Evaluated source guards, without model search or externally supplied states.
#guard !RankedGeneral.admittedB source
#guard strongNominalAdmittedB source
#guard admittedB source
#guard queryAdmittedB source (.role s a c)
#guard queryAdmittedB source (.type .thing c)
#guard queryAdmittedB source (.type .nothing c)

def unsafeCount : Ontology := addAxs source [.subClassOf .thing (.max 1 r .thing)]
def safeSelf : Ontology := addAxs source [.subClassOf (.cls "http://ex/A") (.hasSelf (.named "http://ex/t"))]
def unsafeSelf : Ontology := addAxs source [.subClassOf (.cls "http://ex/A") (.not (.hasSelf r))]
#guard !strongNominalAdmittedB unsafeCount
#guard !strongSelfAdmittedB unsafeSelf
#guard strongSelfAdmittedB safeSelf

def totalModel (DM : DatatypeMap) : Interp DM Unit where
  cls _ _ := True
  role _ _ _ := True
  ind _ := ()
  dprop _ _ _ := False
  dtype _ _ := False

theorem source_consistent (DM : DatatypeMap) : ConsistentAt DM source := by
  refine ⟨Unit, inferInstance, totalModel DM, ?_⟩
  simp [OWL.Model, source, Interp.sat, Interp.prop, totalModel, r, s]

theorem source_entails (DM : DatatypeMap) :
    GeneralNominalQuery.entails DM source (.role s a c) := by
  intro D hD I hI
  have hchain := hI (.subObjectPropertyOf [r,r] s) (by simp [source])
  have hab := hI (.objectPropertyAssertion r a b) (by simp [source])
  have hbc := hI (.objectPropertyAssertion r b c) (by simp [source])
  exact hchain _ _ ⟨I.ind b, hab, by simpa [Interp.chain] using hbc⟩

/-- The generic exactness proof specialized to this original source. The guard
is evaluated above; it is retained as an explicit premise in this theorem,
rather than adding native evaluation to the trusted axiom boundary. -/
theorem source_answer (pat : String → String → Prop) (hint : Option RawHint)
    (ha : strongNominalAdmittedB source = true) :
    consistent source hint = some true :=
  (consistent_true_iff pat (Or.inr (Or.inl ((strongNominalAdmittedB_iff _).1 ha))) hint).2
    (source_consistent _)

theorem source_query_answer (pat : String → String → Prop) (hint : Option RawHint)
    (ha : queryAdmittedB source (.role s a c) = true) :
    query source (.role s a c) hint = some true :=
  (query_true_iff pat ha hint).2 (source_entails _)

end ContextCalculus.OWLFrontend.StrongGeneral.Tests
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.Tests.source_consistent
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.Tests.source_entails
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.Tests.source_answer
#print axioms ContextCalculus.OWLFrontend.StrongGeneral.Tests.source_query_answer
