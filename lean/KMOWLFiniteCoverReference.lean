import Lean.Data.Json
import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.FiniteCoverDecision

/-!
Complete exhaustive reference decisions for the supported object-only nominal
cover domain. The mathematical search has no arbitrary cutoff. A process
interrupted by resource limits emits no completed answer.
-/

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend

namespace KMOWLFiniteCoverReference

def iri (s : String) : String :=
  let s := s.trimAscii.toString
  if s.startsWith "<" && s.endsWith ">" then (s.drop 1).dropEnd 1 |>.toString else s

def className (s : String) : ClassExpr :=
  let raw := s.trimAscii.toString
  let full := iri s
  if raw == "owl:Thing" || full == "http://www.w3.org/2002/07/owl#Thing" then .thing
  else if raw == "owl:Nothing" || full == "http://www.w3.org/2002/07/owl#Nothing" then .nothing
  else .cls full

def individualName (s : String) : Individual :=
  let raw := s.trimAscii.toString
  if raw.startsWith "_:" then .anon ((raw.drop 2).toString) else .named (iri s)

inductive Request where
  | consistent
  | sub (a b : String)
  | type (c a : String)
  | axiom (source : String) (q : Axiom)
      (parsed : ContextCalculus.OWL.parse source = .ok ⟨[q]⟩)

def Request.query : Request → Option Axiom
  | .consistent => none
  | .sub a b => some (.subClassOf (className a) (className b))
  | .type c a => some (.classAssertion (className c) (individualName a))
  | .axiom _ q _ => some q

def Request.json : Request → Json
  | .consistent => Json.mkObj [("kind", "consistent")]
  | .sub a b => Json.mkObj [("kind", "sub"), ("sub", toJson a), ("super", toJson b)]
  | .type c a => Json.mkObj [("kind", "type"), ("class", toJson c), ("individual", toJson a)]
  | .axiom source _ _ => Json.mkObj [("kind", "axiom"), ("source", toJson source)]

/-- The printed request and result come from the same decision equation. -/
def publish (O : Ontology) (request : Request) (value : Bool)
    (_h : FiniteCover.decide O request.query = .ok value) : IO UInt32 := do
  IO.println (Json.mkObj [("format", "owl-finite-cover-v1"),
    ("query", request.json), ("result", toJson value)]).compress
  return 0

def run (path : String) (request : Request) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match ContextCalculus.OWL.parse text with
  | .error reason => IO.eprintln s!"finite-cover reference declined: {reason}"; return 3
  | .ok O =>
    match h : FiniteCover.decide O request.query with
    | .error reason => IO.eprintln s!"finite-cover reference declined: {reason}"; return 3
    | .ok value => publish O request value h

def usage : IO UInt32 := do
  IO.eprintln "usage: km-owl-finite-cover-reference SOURCE.ofn [--sub A B | --type C a | --entails QUERY.ofn]"
  IO.eprintln "Class/individual arguments are full IRIs; standard OWL class shorthands and _:anonymous IDs are also accepted."
  return 2

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [path] => run path .consistent
    | [path, "--sub", a, b] => run path (.sub a b)
    | [path, "--type", c, a] => run path (.type c a)
    | [path, "--entails", queryPath] =>
      let text ← IO.FS.readFile queryPath
      match hp : ContextCalculus.OWL.parse text with
      | .error reason => IO.eprintln s!"query rejected: {reason}"; return (3 : UInt32)
      | .ok ⟨[q]⟩ => run path (.axiom text q hp)
      | .ok _ => IO.eprintln "query file must contain one axiom, without declarations"; return (2 : UInt32)
    | _ => usage
  catch e =>
    IO.eprintln s!"finite-cover reference IO error: {e}"
    return (2 : UInt32)

end KMOWLFiniteCoverReference

def main := KMOWLFiniteCoverReference.main
