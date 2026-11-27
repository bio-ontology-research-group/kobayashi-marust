import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries

/-! Interpreted source/query admission and grounding-capture controls.
These do not execute exhaustive model search. -/
namespace GeneralRuleAdmission
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open GeneralRules

def emptyDomain : OntologyR := ⟨⟨[]⟩,
  [⟨[.cls .thing (.var "x")],[.cls (.cls "B") (.var "x")]⟩]⟩
def namedDomain : OntologyR := ⟨⟨[.declareNamedIndividual "o"]⟩,emptyDomain.rules⟩
def capture : OntologyR := ⟨⟨[.declareNamedIndividual "o"]⟩,
  [⟨[.cls .thing (.var "x")],[.cls .thing (.var "x")]⟩]⟩
def collision : GeneralNominalQuery :=
  .role (.named (ruleU capture)) (.named (ruleH capture)) (.named "o")
def collisionAx := queryAxiom collision
def isCollisionAx : Axiom → Bool
  | .objectPropertyAssertion (.named r) (.named a) (.named b) =>
      r == ruleU capture && a == ruleH capture && b == "o"
  | _ => false
def isReserved : Axiom → Bool
  | .declareObjectProperty r => r == ruleU capture
  | _ => false

def objectKey : OntologyR := ⟨⟨[.hasKey (.cls "A") [.named "r"] [],
  .classAssertion (.cls "A") (.named "a"),.classAssertion (.cls "A") (.named "b"),
  .objectPropertyAssertion (.named "r") (.named "a") (.named "o"),
  .objectPropertyAssertion (.named "r") (.named "b") (.named "o")]⟩,[]⟩
def dataKey : OntologyR := ⟨⟨[.hasKey (.cls "A") [] [.named "d"]]⟩,[]⟩

#guard emptyDomain.named.isEmpty
#guard (RuleReservedRoles.reserve emptyDomain ["fresh-role"]).named.isEmpty
#guard (RuleReservedRoles.reserve namedDomain ["fresh-role"]).named == namedDomain.named
#guard admittedB emptyDomain
#guard queryAdmittedB emptyDomain (.type "B" (.named "fresh"))
#guard queryAdmittedB emptyDomain (.type Parse.owlThing (.anon "fresh"))
#guard queryAdmittedB emptyDomain (.type Parse.owlNothing (.named "fresh"))
#guard typedQueryAdmittedB emptyDomain (.type (.cls "B") (.anon "fresh"))
#guard typedQueryAdmittedB namedDomain (.sub "B" "Fresh")
#guard typedQueryAdmittedB namedDomain (.same (.named "o") (.anon "fresh"))
#guard typedQueryAdmittedB namedDomain (.different (.named "o") (.named "fresh"))
#guard typedQueryAdmittedB namedDomain (.type (.hasSelf (.named "fresh-role")) (.anon "fresh"))
#guard typedQueryAdmittedB namedDomain (.type (.not (.hasSelf (.inv "fresh-role"))) (.named "fresh"))
#guard typedQueryAdmittedB namedDomain (.role (.inv "fresh-role") (.anon "x") (.named "fresh"))
#guard typedQueryAdmittedB namedDomain (.negativeRole (.named "fresh-role") (.named "fresh") (.anon "x"))
-- The unreserved encoder forces the fresh helper edge; the query-aware
-- encoder moves its helper instead of changing the original role query.
#guard (rulesOntoK capture).isSome
#guard ((rulesOntoK capture).getD ⟨[]⟩).axioms.any isCollisionAx
#guard (typedSource capture collision).isSome
#guard !((typedSource capture collision).getD ⟨[]⟩).axioms.any isCollisionAx
#guard ((typedSource capture collision).getD ⟨[]⟩).axioms.any isReserved
#guard (RuleReservedRoles.reserve capture collisionAx.objectPropertyNames).named == capture.named
#guard ruleU (RuleReservedRoles.reserve capture collisionAx.objectPropertyNames) != ruleU capture
#guard typedQueryAdmittedB capture collision
#guard admittedB objectKey
#guard typedQueryAdmittedB objectKey (.same (.named "a") (.named "b"))
#guard typedQueryAdmittedB objectKey (.type (.cls "A") (.anon "fresh"))
#guard !admittedB dataKey
#guard !typedQueryAdmittedB dataKey (.type .thing (.named "fresh"))
end GeneralRuleAdmission
