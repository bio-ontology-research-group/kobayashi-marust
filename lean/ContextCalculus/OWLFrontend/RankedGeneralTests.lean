import ContextCalculus.OWLFrontend.RankedGeneralFallback
import ContextCalculus.OWL.Parse
import ContextCalculus.SROIQ.AutomatonClosureObstacle

/-! Small evaluated controls for the optional ranked routes. These evaluate
actual stack-list construction and source admission, not exhaustive nominal
model search. Soundness and answer preservation are proved in the imports. -/
namespace ContextCalculus.OWLFrontend.RankedGeneral.Tests
open ContextCalculus.OWL

def source (body : String) : Ontology :=
  (ContextCalculus.OWL.parse ("Prefix(:=<http://ex/>)\nOntology(\n" ++ body ++ "\n)")).toOption.getD ⟨[]⟩

def transitive := source "TransitiveObjectProperty(:r)\nSubClassOf(:A ObjectAllValuesFrom(:r :B))"
def nominal := source "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:o)))\nSubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:r)))\nClassAssertion(:A :a)"
def self := source "SubClassOf(:A ObjectHasSelf(:r))"
def negativeSelf := source "SubClassOf(:A ObjectComplementOf(ObjectHasSelf(:r)))"
def unsafeCount := source "TransitiveObjectProperty(:r)\nSubClassOf(:A ObjectMaxCardinality(1 :r))"
def unsupportedData := source "SubClassOf(:A DataSomeValuesFrom(:d DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string> <http://www.w3.org/2001/XMLSchema#pattern> \"a\")))"

#guard transitive.axioms.length == 2
#guard nominal.axioms.length == 3
#guard self.axioms.length == 1
#guard rankedNominalAdmittedB transitive
#guard rankedNominalAdmittedB nominal
#guard !rankedNominalAdmittedB self
#guard rankedSelfAdmittedB self
#guard rankedSelfAdmittedB negativeSelf
#guard !rankedNominalAdmittedB unsafeCount
#guard !rankedNominalAdmittedB unsupportedData
#guard admittedB transitive
#guard admittedB nominal
#guard admittedB self

-- A finite ranked language whose necessary path exceeds the legacy 64 rounds.
-- Admission evaluates ranks only; it does not allocate the exhaustive listing.
def longChain := source ("SubObjectPropertyOf(ObjectPropertyChain(" ++
  String.intercalate " " (List.replicate 65 ":b") ++ ") :a)\n" ++
  "SubClassOf(:A ObjectAllValuesFrom(:a :B))")
#guard longChain.axioms.length == 2
#guard !generalNominalAdmittedB longChain
#guard !generalSelfAdmittedB longChain
#guard rankedNominalAdmittedB longChain
#guard admittedB longChain
#guard queryAdmittedB longChain (.type .thing (.anon "fresh"))

-- This evaluates the uncapped listing, not merely its proof of closure.
def r : SRI.RoleT (Fin 1) := .pos 0
def oneRole : SRIQ.Ontology (Fin 1) (Fin 1) := [.chain [r,r] r]
#guard SROIQ.Ranked.admittedB oneRole
#guard (SROIQ.Ranked.automaticListing oneRole r).contains [(r,false)]
#guard SROIQ.Proc.closedB oneRole (SROIQ.Ranked.automaticListing oneRole r)

-- Accepted regularity alone is intentionally insufficient for this fallback.
#guard SROIQ.Proc.regularB SROIQ.AutomatonClosureObstacle.ontology
#guard !SROIQ.Ranked.admittedB SROIQ.AutomatonClosureObstacle.ontology

-- First-choice composition must preserve both truth values and propagate refusal.
#guard first (fun _ _ => some true) (fun _ _ => some false) ⟨[]⟩ none == some true
#guard first (fun _ _ => some false) (fun _ _ => some true) ⟨[]⟩ none == some false
#guard first (fun _ _ => none) (fun _ _ => some false) ⟨[]⟩ none == some false
#guard first (fun _ _ => none) (fun _ _ => none) ⟨[]⟩ none == none

end ContextCalculus.OWLFrontend.RankedGeneral.Tests
