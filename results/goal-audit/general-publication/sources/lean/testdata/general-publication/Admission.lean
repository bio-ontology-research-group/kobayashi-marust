import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.GeneralPublication

/-! Interpreted admission checks; no exhaustive decision search or admissions. -/
namespace GeneralPublicationAdmission
open ContextCalculus.OWL ContextCalculus.OWLFrontend.GeneralPublication
open ContextCalculus.OWLFrontend.FiniteCover (Publication)
def source (s : String) : Ontology :=
  (ContextCalculus.OWL.parse ("Prefix(:=<urn:ex:>) Ontology(" ++ s ++ ")")).toOption.getD ⟨[]⟩
def p : Publication := ⟨true, [⟨"urn:ex:A",some []⟩]⟩
#guard publicationAdmittedB (source "") ⟨true,[]⟩
#guard publicationAdmittedB (source "Declaration(Class(:A))") p
#guard publicationAdmittedB (source "SubClassOf(:A owl:Nothing)") p
#guard publicationAdmittedB (source "ClassAssertion(:A _:x)") p
#guard publicationAdmittedB (source "ClassAssertion(:A <_:x>)") p
#guard publicationAdmittedB (source "SubClassOf(:A ObjectHasSelf(:r))") p
#guard publicationAdmittedB (source "SubClassOf(ObjectHasSelf(:r) :A)") p
#guard publicationAdmittedB (source "IrreflexiveObjectProperty(:r) Declaration(Class(:A))") p
#guard !publicationAdmittedB (source "HasKey(:A (:r) ())") p
#guard !publicationAdmittedB (source "TransitiveObjectProperty(:r) IrreflexiveObjectProperty(:r)") ⟨true,[]⟩
#guard (source "Declaration(Class(owl:Thing)) Declaration(Class(owl:Nothing))").classNames.isEmpty
#guard (source "Declaration(Class(<owl:Nothing>))").classNames == ["owl:Nothing"]
#guard publicationAdmittedB (source "Declaration(Class(<owl:Nothing>))") ⟨true,[⟨"owl:Nothing",some []⟩]⟩
#guard !(ContextCalculus.OWLFrontend.FiniteCover.signatureB (source "Declaration(Class(:A))") ⟨false,[]⟩)
end GeneralPublicationAdmission
