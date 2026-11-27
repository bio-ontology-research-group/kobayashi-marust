import ContextCalculus.OWLFrontend.GeneralQueryBatchPublication

namespace GeneralQueryBatchBindingTests
open ContextCalculus.OWLFrontend.GeneralQueryBatchPublication

def source := "Prefix(:=<urn:q:>) Ontology()"
def doc (body : String) := "Prefix(:=<urn:q:>) Ontology(" ++ body ++ ")"
def topQ := doc "ClassAssertion(owl:Thing :a)"
def bottomQ := doc "ClassAssertion(owl:Nothing :a)"
def otherTop := doc "ClassAssertion(owl:Thing :b)"
def check (s : String) (qs : List String) (bs : List Bool) :=
  (checkPublication s ⟨s,qs⟩ ⟨s,qs,bs⟩).toOption
#guard check source [] [] == some true
#guard check "bad source" [] [] == none
#guard check source [] [true] == some false
#guard check source [topQ] [] == some false
#guard check source [topQ,bottomQ] [true,false] == some true
#guard check source [topQ,bottomQ] [false,false] == some false
#guard check source [topQ,bottomQ] [true,true] == some false
#guard check source [topQ,bottomQ] [true] == some false
#guard check source [topQ,bottomQ] [true,false,false] == some false
#guard check source [topQ,topQ] [true,true] == some true
#guard check source [topQ,topQ] [true,false] == some false
#guard (checkPublication source ⟨source,[topQ,otherTop]⟩ ⟨source,[otherTop,topQ],[true,true]⟩).toOption == some false
#guard (checkPublication source ⟨source,[topQ,otherTop]⟩ ⟨source,[topQ,topQ],[true,true]⟩).toOption == some false
#guard (checkPublication source ⟨source,[topQ]⟩ ⟨source,[otherTop],[true]⟩).toOption == some false
#guard (checkPublication source ⟨source ++ " ",[topQ]⟩ ⟨source,[topQ],[true]⟩).toOption == some false
#guard (checkPublication source ⟨source,[topQ]⟩ ⟨source ++ " ",[topQ],[true]⟩).toOption == some false
#guard check source [topQ,doc "SubClassOf(owl:Nothing :A)"] [true,true] == none
#guard check source [topQ,"bad query"] [true,true] == none
#guard check (doc "HasKey(:A () (:d))") [topQ] [true] == none
#guard check (doc "HasKey(:A () (:d))") [] [] == some true
end GeneralQueryBatchBindingTests
