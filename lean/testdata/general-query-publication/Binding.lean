import ContextCalculus.OWLFrontend.GeneralQueryPublication

/-! Interpreted parser/binding/answer controls on small actual decisions. -/
namespace GeneralQueryBindingTests
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open GeneralQueryPublication

def source := "Prefix(:=<urn:q:>) Ontology()"
def doc (body : String) := "Prefix(:=<urn:q:>) Ontology(" ++ body ++ ")"
def topQ := doc "ClassAssertion(owl:Thing :a)"
def bottomQ := doc "ClassAssertion(owl:Nothing :a)"
def check (s q : String) (answer : Bool) :=
  (checkPublication s q ⟨s,q,answer⟩).toOption
#guard (parseQuery (doc "SubClassOf(:A :B)")).toOption.isSome
#guard (parseQuery (doc "ClassAssertion(ObjectIntersectionOf(:A :B) _:x)")).toOption.isSome
#guard (parseQuery (doc "SameIndividual(_:x <_:x>)")).toOption.isSome
#guard (parseQuery (doc "DifferentIndividuals(:a :b)")).toOption.isSome
#guard (parseQuery (doc "ObjectPropertyAssertion(ObjectInverseOf(:r) :a :b)")).toOption.isSome
#guard (parseQuery (doc "NegativeObjectPropertyAssertion(:r :a _:x)")).toOption.isSome
#guard (parseQuery (doc "SubClassOf(owl:Nothing :B)")).toOption.isNone
#guard (parseQuery (doc "SubClassOf(:A owl:Thing)")).toOption.isNone
#guard (parseQuery (doc "SubClassOf(ObjectIntersectionOf(:A :B) :A)")).toOption.isNone
#guard (parseQuery (doc "SameIndividual(:a :b :c)")).toOption.isNone
#guard (parseQuery (doc "")).toOption.isNone
#guard (parseQuery (doc "ClassAssertion(owl:Thing :a) ClassAssertion(owl:Thing :b)")).toOption.isNone
#guard check source topQ true == some true
#guard check source topQ false == some false
#guard check source bottomQ false == some true
#guard check source bottomQ true == some false
#guard (checkPublication source topQ ⟨source ++ " ",topQ,true⟩).toOption == some false
#guard (checkPublication source topQ ⟨source,topQ ++ " ",true⟩).toOption == some false
#guard (checkPublication source topQ ⟨source,doc "ClassAssertion(owl:Thing :b)",true⟩).toOption == some false
#guard check (doc "DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))")
  (doc "ClassAssertion(:B :fresh)") false == some true
#guard check (doc "HasKey(:A () (:d))") topQ true == none
end GeneralQueryBindingTests
