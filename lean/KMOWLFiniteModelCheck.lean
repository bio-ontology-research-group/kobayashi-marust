import Lean.Data.Json
import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.FiniteModelCheck

/-!
Independent finite-model certificate reader. The supplied model is evaluated
against the original parsed OWL source, never the Rust ground clauses. Missing
class/role entries mean false and missing individual entries denote element 0.
The domain is nonempty, all indices are checked, and duplicate symbol tables
are rejected. Acceptance uses the proved `checkModel` / negative-query checks.
-/

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend.FiniteCover

namespace FiniteModelWire

structure ClassTable where
  iri : String
  elements : Array Nat
deriving FromJson

structure RoleTable where
  iri : String
  edges : Array (Array Nat)
deriving FromJson

structure IndividualTable where
  iri : String
  element : Nat
deriving FromJson

structure Model where
  format : String
  domain_size : Nat
  classes : Array ClassTable
  roles : Array RoleTable
  individuals : Array IndividualTable
deriving FromJson

def element (n x : Nat) : Except String (Fin (n + 1)) :=
  if h : x < n + 1 then .ok ⟨x, h⟩ else .error s!"element {x} outside domain of size {n + 1}"

def unique (kind : String) (names : List String) : Except String Unit :=
  if names.eraseDups.length == names.length then .ok ()
  else .error s!"duplicate {kind} table"

def decode (raw : Model) : Except String (Σ n, FiniteInterpretation (n + 1)) := do
  unless raw.format == "km-finite-model-v1" do throw "unsupported finite-model format"
  match raw.domain_size with
  | 0 => throw "empty object domain"
  | n + 1 =>
    -- This is a resource limit of this wire reader, not a logical restriction
    -- of the finite interpretation theorem. The production producer uses ≤ 4.
    if n ≥ 64 then throw "finite-model domain exceeds 64 elements"
    unique "class" (raw.classes.toList.map (·.iri))
    unique "role" (raw.roles.toList.map (·.iri))
    unique "individual" (raw.individuals.toList.map (·.iri))
    let classes ← raw.classes.toList.mapM fun table => do
      let xs ← table.elements.toList.mapM (element n)
      pure (table.iri, xs)
    let roles ← raw.roles.toList.mapM fun table => do
      let xs ← table.edges.toList.mapM fun edge => do
        match edge.toList with
        | [a, b] => pure (← element n a, ← element n b)
        | _ => throw "a role edge must contain exactly two elements"
      pure (table.iri, xs)
    let inds ← raw.individuals.toList.mapM fun table => do
      pure (table.iri, ← element n table.element)
    let I : FiniteInterpretation (n + 1) := {
      cls := fun a x => ((classes.lookup a).getD []).contains x
      role := fun r x y => ((roles.lookup r).getD []).contains (x, y)
      ind := fun a => match a with
        | .named iri => (inds.lookup iri).getD 0
        | .anon _ => 0
    }
    return ⟨n, I⟩

/-- CLI names are full IRIs; the conventional OWL class constants are also
accepted. Full-IRI angle brackets are optional, as on the Rust producer. -/
def name (s : String) : String :=
  let s := s.trimAscii.toString
  if s.startsWith "<" && s.endsWith ">" then (s.drop 1).dropEnd 1 |>.toString else s

def className (s : String) : ClassExpr :=
  let raw := s.trimAscii.toString
  let full := name s
  if raw == "owl:Thing" || full == "http://www.w3.org/2002/07/owl#Thing" then .thing
  else if raw == "owl:Nothing" || full == "http://www.w3.org/2002/07/owl#Nothing" then .nothing
  else .cls full

def check (O : Ontology) (M : Σ n, FiniteInterpretation (n + 1))
    (query : List String) : Except String Bool :=
  match query with
  | [] => .ok (M.2.checkModel O)
  | ["nonsub", a, b] => .ok (M.2.checkNonSub O (className a) (className b))
  | ["nontype", c, a] => .ok (M.2.checkNonType O (className c) (.named (name a)))
  | _ => .error "expected no query, nonsub A B, or nontype C a"

end FiniteModelWire

def main (args : List String) : IO UInt32 := do
  match args with
  | source :: certificate :: query =>
    try
      let text ← IO.FS.readFile source
      let model ← IO.FS.readFile certificate
      let result : Except String Bool := do
        let O ← ContextCalculus.OWL.parse text
        let raw : FiniteModelWire.Model ← fromJson? (← Json.parse model)
        let M ← FiniteModelWire.decode raw
        FiniteModelWire.check O M query
      match result with
      | .ok true => IO.println "finite model accepted"; return (0 : UInt32)
      | .ok false => IO.eprintln "finite model rejected: source axiom or requested witness failed"; return (1 : UInt32)
      | .error e => IO.eprintln s!"finite model rejected: {e}"; return (1 : UInt32)
    catch e =>
      IO.eprintln s!"finite model read error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-finite-model-check SOURCE.ofn MODEL.json [nonsub A B | nontype C a]"
    return (2 : UInt32)
