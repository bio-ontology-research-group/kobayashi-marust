import ContextCalculus.OWLFrontend.GeneralRulePublication

/-! Original rule-signature controls, including actual small publication
checks whose source grounding has an empty named domain. -/
namespace GeneralRulePublicationTests
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open GeneralRulePublication
open FiniteCover (Publication)

def emptyDomain : OntologyR := ⟨⟨[]⟩,
  [⟨[.cls .thing (.var "x")],[.cls (.cls "B") (.var "x")]⟩]⟩
def exactCandidate : Publication := ⟨true,[⟨"B",some []⟩]⟩
def omittedCandidate : Publication := ⟨true,[]⟩
def falseUnsatCandidate : Publication := ⟨true,[⟨"B",none⟩]⟩
def literalBuiltin : OntologyR := ⟨⟨[]⟩,
  [⟨[.cls .thing (.var "x")],[.cls .nothing (.var "x"),.cls (.cls "owl:Nothing") (.var "x")]⟩]⟩
def mixed : OntologyR := ⟨⟨[.declareClass "A"]⟩,emptyDomain.rules⟩
def objectKeyEmpty : OntologyR := ⟨⟨[.hasKey (.cls "A") [] []]⟩,[]⟩
def dataKey : OntologyR := ⟨⟨[.hasKey (.cls "A") [] [.named "d"]]⟩,[]⟩

#guard emptyDomain.named.isEmpty
#guard classNames emptyDomain == ["B"]
#guard (rulesOntoK emptyDomain).map (·.classNames) == some []
#guard signatureB emptyDomain exactCandidate
#guard !signatureB emptyDomain omittedCandidate
#guard classNames literalBuiltin == ["owl:Nothing"]
#guard classNames mixed == ["A","B"]
#guard classNames objectKeyEmpty == ["A"]
#guard publicationAdmittedB emptyDomain exactCandidate
#guard publicationAdmittedB emptyDomain falseUnsatCandidate
#guard !publicationAdmittedB dataKey ⟨true,[⟨"A",some []⟩]⟩
-- These evaluate actual decisions, not just admission.
#guard checkPublication emptyDomain exactCandidate == some true
#guard checkPublication emptyDomain omittedCandidate == some false
#guard checkPublication emptyDomain falseUnsatCandidate == some false
#guard checkPublication literalBuiltin ⟨true,[⟨"owl:Nothing",some []⟩]⟩ == some true
#guard checkPublication objectKeyEmpty ⟨true,[⟨"A",some []⟩]⟩ == some true
def parsedRule := (ContextCalculus.OWL.parseR
  "Prefix(:=<urn:rules:>) Ontology(DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>)))))").toOption.getD default
def parsedLiteral := (ContextCalculus.OWL.parseR
  "Ontology(DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(<owl:Nothing> Variable(<urn:x>)))))").toOption.getD default
def parsedBottom := (ContextCalculus.OWL.parseR
  "Ontology(DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(owl:Nothing Variable(<urn:x>)))))").toOption.getD default
#guard parsedRule.rules.length == 1
#guard classNames parsedRule == ["urn:rules:B"]
#guard (rulesOntoK parsedRule).map (·.classNames) == some []
#guard checkPublication parsedRule ⟨true,[⟨"urn:rules:B",some []⟩]⟩ == some true
#guard checkPublication parsedRule omittedCandidate == some false
#guard classNames parsedLiteral == ["owl:Nothing"]
#guard checkPublication parsedLiteral ⟨true,[⟨"owl:Nothing",some []⟩]⟩ == some true
#guard classNames parsedBottom == []
#guard checkPublication parsedBottom ⟨true,[]⟩ == some true
end GeneralRulePublicationTests
