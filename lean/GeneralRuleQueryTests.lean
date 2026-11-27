import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries
import ContextCalculus.SRIQN.GeneralNominalHintFast

/-! Small executable controls. A separate bounded runner treats a timeout,
resource failure or refusal as a failed test, never a negative answer. -/
namespace GeneralRuleQueryTests
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open GeneralRules

def emptyDomain : OntologyR := ⟨⟨[]⟩,
  [⟨[.cls .thing (.var "x")],[.cls (.cls "B") (.var "x")]⟩]⟩
def namedDomain : OntologyR := ⟨⟨[.declareNamedIndividual "o"]⟩,emptyDomain.rules⟩
def capture : OntologyR := ⟨⟨[.declareNamedIndividual "o"]⟩,
  [⟨[.cls .thing (.var "x")],[.cls .thing (.var "x")]⟩]⟩
def collision : GeneralNominalQuery :=
  .role (.named (ruleU capture)) (.named (ruleH capture)) (.named "o")
def objectKey : OntologyR := ⟨⟨[.hasKey .thing [] [],
  .declareNamedIndividual "a",.declareNamedIndividual "b"]⟩,[]⟩
def dataKey : OntologyR := ⟨⟨[.hasKey (.cls "A") [] [.named "d"]]⟩,[]⟩

def main (args : List String) : IO UInt32 := do
  let result : Option (Bool × Bool) := match args with
    | ["empty-consistent"] => (consistent emptyDomain none).map (·,true)
    | ["empty-fresh-type"] => (typedQuery emptyDomain (.type (.cls "B") (.named "fresh")) none).map (·,false)
    | ["empty-anonymous-type"] => (typedQuery emptyDomain (.type (.cls "B") (.anon "fresh")) none).map (·,false)
    | ["empty-top"] => (typedQuery emptyDomain (.type .thing (.anon "fresh")) none).map (·,true)
    | ["empty-bottom"] => (typedQuery emptyDomain (.type .nothing (.named "fresh")) none).map (·,false)
    | ["named-rule-type"] => (typedQuery namedDomain (.type (.cls "B") (.named "o")) none).map (·,true)
    | ["fresh-not-in-rule-domain"] => (typedQuery namedDomain (.type (.cls "B") (.named "fresh")) none).map (·,false)
    | ["anonymous-not-in-rule-domain"] => (typedQuery namedDomain (.type (.cls "B") (.anon "o")) none).map (·,false)
    | ["helper-capture-control"] => ((rulesOntoK capture).bind fun O => RankedGeneral.query O collision none).map (·,true)
    | ["helper-capture-avoided"] => (typedQuery capture collision none).map (·,false)
    | ["fresh-self-role"] => (typedQuery capture (.type (.hasSelf (.named (ruleU capture))) (.anon "x")) none).map (·,false)
    | ["object-key-equality"] => (typedQuery objectKey (.same (.named "a") (.named "b")) none).map (·,true)
    | ["object-key-fresh-outside-domain"] => (typedQuery objectKey (.same (.named "a") (.named "fresh")) none).map (·,false)
    | ["data-key-refused"] => some ((typedQuery dataKey (.type .thing (.named "fresh")) none).isNone,true)
    | _ => none
  match result with
  | none => IO.eprintln "query refused or unknown test"; return (2 : UInt32)
  | some (got,want) =>
    if got == want then IO.println s!"PASS {args.head!}: {got}"; return (0 : UInt32)
    else IO.eprintln s!"FAIL {args.head!}: {got}, expected {want}"; return (1 : UInt32)
end GeneralRuleQueryTests

def main := GeneralRuleQueryTests.main
