import ContextCalculus.OWLFrontend.GeneralSelfRows
import ContextCalculus.OWL.Parse

/-! General Self admission checks. No search is executed. -/
namespace GeneralSelfAdmission
open ContextCalculus.OWL ContextCalculus.OWLFrontend

def source (body : String) : Except String Ontology :=
  ContextCalculus.OWL.parse ("Prefix(:=<http://ex/>)\nOntology(\n" ++ body ++ "\n)")
def loopBody := "SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(:t :X))\n" ++
  "DisjointClasses(:X ObjectOneOf(:o))\n" ++
  "SubClassOf(:X ObjectSomeValuesFrom(:r ObjectOneOf(:o)))\n" ++
  "SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:r) :X))\n" ++
  "SubClassOf(:X ObjectSomeValuesFrom(:s :X))"
def loopO := (source loopBody).toOption.getD ⟨[]⟩
def irreflexiveLoop := (source (loopBody ++ "\nIrreflexiveObjectProperty(:s)")).toOption.getD ⟨[]⟩
#guard (source loopBody).toOption.isSome
#guard (source (loopBody ++ "\nIrreflexiveObjectProperty(:s)")).toOption.isSome
#guard generalSelfAdmittedB loopO
#guard generalSelfAdmittedB irreflexiveLoop
#guard generalSelfQueryAdmittedB loopO (.type (.hasSelf (.named "http://ex/s")) (.anon "x"))
#guard generalSelfQueryAdmittedB loopO (.type (.not (.hasSelf (.inv "http://ex/s"))) (.named "http://ex/o"))
#guard generalSelfAdmittedB ⟨[.subClassOf (.cls "A") (.hasSelf (.named "r"))]⟩
#guard generalSelfAdmittedB ⟨[.subClassOf (.hasSelf (.named "r")) (.cls "A")]⟩
#guard generalSelfAdmittedB ⟨[.classAssertion (.hasSelf (.named "r")) (.anon "x")]⟩
#guard generalSelfAdmittedB ⟨[.irreflexive (.named "r")]⟩
#guard generalSelfAdmittedB ⟨[.reflexive (.named "r")]⟩
#guard generalSelfAdmittedB ⟨[]⟩
#guard generalSelfQueryAdmittedB loopO (.same (.anon "x") (.named "http://ex/o"))
#guard generalSelfQueryAdmittedB loopO (.different (.anon "x") (.anon "y"))
#guard generalSelfQueryAdmittedB loopO (.role (.inv "http://ex/r") (.anon "x") (.named "http://ex/o"))
#guard generalSelfQueryAdmittedB loopO (.negativeRole (.named "http://ex/r") (.anon "x") (.anon "y"))
#guard generalSelfQueryAdmittedB loopO (.sub "http://ex/Fresh" "http://ex/X")
-- The independent simple-role requirement for negative Self remains.
#guard !generalSelfAdmittedB ⟨[.subObjectPropertyOf [.named "r", .named "r"] (.named "r"),
  .irreflexive (.named "r")]⟩
end GeneralSelfAdmission
