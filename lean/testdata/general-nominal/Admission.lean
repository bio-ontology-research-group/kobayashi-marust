import ContextCalculus.OWLFrontend.GeneralNominalRows
import ContextCalculus.OWL.Parse

/-! Admission-only regression checks: these never invoke exhaustive search.
They distinguish general-nominal extension from the unchanged C2a route. -/
namespace GeneralNominalAdmission
open ContextCalculus.OWL ContextCalculus.OWLFrontend

def source (body : String) : Except String Ontology :=
  ContextCalculus.OWL.parse ("Prefix(:=<http://ex/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n" ++ body ++ "\n)")

def nonC2aBody := "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:o)))\n" ++
  "SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:r)))\nClassAssertion(:A :a)"

def nonC2a := (source nonC2aBody).toOption.getD ⟨[]⟩
#guard (source nonC2aBody).toOption.isSome
#guard owlSROIQDC2aConsistent nonC2a none == none
#guard generalNominalAdmittedB nonC2a
#guard generalNominalQueryAdmittedB nonC2a (.type (.cls "http://ex/A") (.named "http://ex/a"))
#guard generalNominalQueryAdmittedB nonC2a (.type (.cls "http://ex/Fresh") (.anon "a"))
#guard generalNominalQueryAdmittedB nonC2a (.same (.anon "a") (.named "http://ex/a"))
#guard generalNominalQueryAdmittedB nonC2a (.different (.anon "a") (.anon "b"))
#guard generalNominalQueryAdmittedB nonC2a (.role (.inv "http://ex/r") (.anon "a") (.named "http://ex/o"))
#guard generalNominalQueryAdmittedB nonC2a (.negativeRole (.named "http://ex/r") (.named "http://ex/a") (.anon "o"))
#guard generalNominalQueryAdmittedB nonC2a (.sub "http://ex/Fresh" "http://ex/A")

-- This ontology forces a loop at a nonnominal element; general LoopNom is false.
def loopBody := "SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(:t :X))\n" ++
  "DisjointClasses(:X ObjectOneOf(:o))\n" ++
  "SubClassOf(:X ObjectSomeValuesFrom(:r ObjectOneOf(:o)))\n" ++
  "SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:r) :X))\n" ++
  "SubClassOf(:X ObjectSomeValuesFrom(:s :X))"
#guard (source loopBody).toOption.isSome
#guard generalNominalAdmittedB ((source loopBody).toOption.getD ⟨[]⟩)

#guard generalNominalAdmittedB ⟨[.classAssertion (.cls "A") (.anon "x")]⟩
#guard generalNominalAdmittedB ⟨[.disjointUnion "A" [.cls "B", .cls "C"]]⟩
#guard !generalNominalAdmittedB ⟨[.subClassOf (.cls "A") (.hasSelf (.named "r"))]⟩
#guard !generalNominalQueryAdmittedB nonC2a (.type (.hasSelf (.named "r")) (.anon "a"))

end GeneralNominalAdmission
