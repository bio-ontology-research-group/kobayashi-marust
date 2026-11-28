import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import ContextCalculus.OWLFrontend.FiniteCoverPublication

/-!
Decoder of the published classification (`km classify --iris full`), shared
by the model and refutation certificate checkers. It is trusted: it fixes
which claims the soundness theorems are about.
-/

open Lean ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover

namespace KMHTModelCert

def strArr (j : Json) (k : String) : Except String (Array String) :=
  match j.getObjVal? k with
  | .ok v => do
      let a ← v.getArr?
      a.mapM fun x => x.getStr?
  | .error _ => pure #[]

/-- The published classification of `km classify --iris full` (JSON). -/
def decodeClassification (O : Ontology) (j : Json) : Except String Publication := do
  let consistent ← j.getObjValAs? Bool "consistent"
  let unsat ← strArr j "unsatisfiable"
  let subsJ ← (← j.getObjVal? "subsumptions").getArr?
  let mut subs : Std.HashMap String (Array String) := {}
  for s in subsJ do
    match ← (do let a ← s.getArr?; a.mapM (·.getStr?)) with
    | #[a, b] => subs := subs.insert a ((subs.getD a #[]).push b)
    | _ => throw "a subsumption must be a pair [sub, sup]"
  let names := O.classNames
  -- The published superclasses of `a`: everything reachable from `a` along
  -- the published pairs (a taxonomy may list only some of the implied pairs;
  -- reading it transitively closed makes the claim weaker, never stronger).
  let reach := fun (a : String) => Id.run do
    let mut seen : Std.HashSet String := {}
    let mut todo := (subs.getD a #[]).toList
    for _ in [0:2 * subsJ.size + 1] do
      match todo with
      | [] => break
      | b :: rest =>
        todo := rest
        if !seen.contains b then
          seen := seen.insert b
          todo := (subs.getD b #[]).toList ++ todo
    return seen.toList
  let rows := names.map fun a =>
    if unsat.contains a then ({ iri := a, supers := none } : PublicationRow)
    else { iri := a, supers := some ((reach a).filter (· != a)) }
  pure { consistent := consistent, rows := rows }

end KMHTModelCert
