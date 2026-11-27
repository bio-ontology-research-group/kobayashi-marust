import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.GeneralPublication

/-! Source/query admission controls for the ranked publication fallback.
No exhaustive stack listing or nominal model search is evaluated here. -/
namespace GeneralPublicationRankedAdmission
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open GeneralPublication
open FiniteCover (Publication)

def longChain : Ontology :=
  (ContextCalculus.OWL.parse ("Prefix(:=<urn:ex:>) Ontology(" ++
    "SubObjectPropertyOf(ObjectPropertyChain(" ++ String.intercalate " " (List.replicate 65 ":b") ++
    ") :a) SubClassOf(:A ObjectAllValuesFrom(:a :B)))")).toOption.getD ⟨[]⟩
def p : Publication := ⟨true,[⟨"urn:ex:A",some []⟩,⟨"urn:ex:B",some []⟩]⟩
#guard longChain.axioms.length == 2
#guard !generalNominalAdmittedB longChain
#guard !generalSelfAdmittedB longChain
#guard RankedGeneral.admittedB longChain
#guard consistentAdmittedB longChain
#guard extensionAdmittedB longChain (unsatAxs longChain "urn:ex:A")
#guard extensionAdmittedB longChain (subAxs longChain "urn:ex:A" "urn:ex:B")
#guard rowAdmittedB longChain ⟨"urn:ex:A",some []⟩
#guard publicationAdmittedB longChain p
#guard !(FiniteCover.signatureB longChain ⟨true,[]⟩)
end GeneralPublicationRankedAdmission
