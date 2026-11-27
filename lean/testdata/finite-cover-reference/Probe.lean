import ContextCalculus.OWLFrontend.FiniteCoverDecision

/-! Interpreted regressions for the actual exhaustive decision function.
Every failed expectation raises an IO error; no proof admission is used. -/

open ContextCalculus.OWL
open ContextCalculus.OWLFrontend.FiniteCover

def a : Individual := .named "urn:a"
def b : Individual := .named "urn:b"
def x : Individual := .anon "x"
def y : Individual := .anon "y"
def r : ObjProp := .named "urn:r"
def c : ClassExpr := .cls "urn:A"
def cover (xs : List Individual) : Axiom := .subClassOf .thing (.oneOf xs)
def one : Ontology := ⟨[cover [a]]⟩
def two : Ontology := ⟨[cover [a,b], .differentIndividuals [a,b]]⟩
def anonTwo : Ontology := ⟨[cover [x,y], .differentIndividuals [x,y]]⟩

def allObjects : Ontology := ⟨[
  cover [a], .classAssertion c a, .objectPropertyAssertion r a a,
  .declareClass "urn:A", .declareObjectProperty "urn:r", .declareNamedIndividual "urn:b",
  .declareDataProperty "urn:d", .declareDatatype "urn:dt", .declareAnnotationProperty "urn:ann",
  .subClassOf .thing c, .equivalentClasses [c,.thing], .disjointClasses [c,.nothing],
  .disjointUnion "urn:A" [.thing,.nothing], .domain r c, .range r c,
  .subObjectPropertyOf [r,r] r, .equivalentObjectProperties [r,.inv "urn:r"],
  .inverseObjectProperties r r, .transitive r, .symmetric r, .functional r,
  .inverseFunctional r, .reflexive r, .irreflexive .bot, .asymmetric .bot,
  .disjointObjectProperties [r,.bot], .sameIndividual [a,b], .differentIndividuals [a],
  .negativeObjectPropertyAssertion .bot a b,
  .classAssertion (.and [c, .not .nothing, .or [.nothing,c]]) a,
  .classAssertion (.some r c) a, .classAssertion (.all r c) a,
  .classAssertion (.oneOf [a,b]) a, .classAssertion (.hasValue r b) a,
  .classAssertion (.hasSelf r) a, .classAssertion (.min 1 r c) a,
  .classAssertion (.max 1 r c) a, .classAssertion (.exact 1 r c) a]⟩

def check (label : String) (actual expected : Except String Bool) : IO Unit := do
  unless actual == expected do throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")
  IO.println s!"PASS {label}"

#eval do
  check "no cover rejected" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[]⟩ none) (.error "no explicit nominal cover")
  check "empty cover inconsistent" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover []]⟩ none) (.ok false)
  check "empty cover entails false" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover []]⟩ (some (.subClassOf .thing .nothing))) (.ok true)
  check "one object consistent" (ContextCalculus.OWLFrontend.FiniteCover.decide one none) (.ok true)
  check "two distinct objects consistent" (ContextCalculus.OWLFrontend.FiniteCover.decide two none) (.ok true)
  check "anonymous two objects consistent" (ContextCalculus.OWLFrontend.FiniteCover.decide anonTwo none) (.ok true)
  check "named and anonymous identifiers stay distinct"
    (ContextCalculus.OWLFrontend.FiniteCover.decide
      ⟨[cover [.named "x",.anon "x"], .differentIndividuals [.named "x",.anon "x"]]⟩ none) (.ok true)
  check "anonymous equality not entailed" (ContextCalculus.OWLFrontend.FiniteCover.decide anonTwo (some (.sameIndividual [x,y]))) (.ok false)
  check "fresh anonymous query not fixed to zero" (ContextCalculus.OWLFrontend.FiniteCover.decide two (some (.sameIndividual [a,x]))) (.ok false)
  check "fresh named query not fixed to zero" (ContextCalculus.OWLFrontend.FiniteCover.decide two (some (.sameIndividual [a,.named "urn:fresh"]))) (.ok false)
  check "fresh query class not fixed empty" (ContextCalculus.OWLFrontend.FiniteCover.decide one (some (.subClassOf (.cls "urn:fresh") .nothing))) (.ok false)
  check "fresh query role not fixed empty" (ContextCalculus.OWLFrontend.FiniteCover.decide two (some (.transitive (.named "urn:freshR")))) (.ok false)
  check "top-bottom inclusion false" (ContextCalculus.OWLFrontend.FiniteCover.decide one (some (.subClassOf .thing .nothing))) (.ok false)
  check "bottom-top inclusion true" (ContextCalculus.OWLFrontend.FiniteCover.decide one (some (.subClassOf .nothing .thing))) (.ok true)
  check "one-object role transitive" (ContextCalculus.OWLFrontend.FiniteCover.decide one (some (.transitive r))) (.ok true)
  check "two-object unconstrained role not transitive" (ContextCalculus.OWLFrontend.FiniteCover.decide two (some (.transitive r))) (.ok false)
  check "source transitivity entails transitivity" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨two.axioms ++ [Axiom.transitive r]⟩ (some (.transitive r))) (.ok true)
  check "duplicate DifferentIndividuals inconsistent" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover [a],.differentIndividuals [a,a]]⟩ none) (.ok false)
  check "duplicate nonempty disjoint class inconsistent" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover [a],.classAssertion c a,.disjointClasses [c,c]]⟩ none) (.ok false)
  check "same names count once" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover [a,b],.sameIndividual [a,b],.objectPropertyAssertion r a b,
    .classAssertion (.exact 1 r (.oneOf [a,b])) a]⟩ none) (.ok true)
  check "all object constructors consistent" (ContextCalculus.OWLFrontend.FiniteCover.decide allObjects none) (.ok true)
  for ax in allObjects.axioms do
    check "source object axiom entailed" (ContextCalculus.OWLFrontend.FiniteCover.decide allObjects (some ax)) (.ok true)
  check "unsupported source refused" (ContextCalculus.OWLFrontend.FiniteCover.decide ⟨[cover [a],.functionalData (.named "urn:d")]⟩ none)
    (.error "unsupported source axiom")
  check "unsupported query refused" (ContextCalculus.OWLFrontend.FiniteCover.decide one (some (.hasKey .thing [] [])))
    (.error "unsupported query axiom")
  IO.println "All finite enumeration checks passed."
