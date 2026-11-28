import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import ContextCalculus.OWL.Parse
import ContextCalculus.KoncludeHT.Cert.ModelCert

/-!
`km-ht-model-cert-check SOURCE.ofn EXPORT.jsonl CLASSIFICATION.json [EXPORT.jsonl ...]`

Further export files (for example the per-fixpoint files that
`KM_HT_CERT_DIR` makes the port write) add models.

Reads the source ontology with the Lean OWL parser, the model export of the
Konclude port (`km classify --export-model`, format `km-model-v1`: the
primary model from `element`/`edge`/`same` lines, the auxiliary base model
from `aux_*` lines) and the published classification (`km classify --iris
full` JSON: `consistent`, `unsatisfiable`, `subsumptions` with `sub`/`sup`
lists, see `decodeClassification`). Accepts exactly when
`ContextCalculus.KoncludeHT.Cert.checkNeg` holds, whose soundness theorem
`checkNeg_sound` says: the ontology is consistent, every class published as
satisfiable is satisfiable, and no inclusion between source class names
outside the published taxonomy is entailed.

The decoders below are not trusted for the meaning of the result: any table
they build is an interpretation that is checked against every source axiom.
The classification decoder *is* part of what is checked: it fixes which
claims the theorem is about, so it reads the output fields literally.
-/

open Lean ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.KoncludeHT.Cert

namespace KMHTModelCert

structure Raw where
  index : Std.HashMap String Nat := {}
  cls : Std.HashSet (String × Nat) := {}
  role : Std.HashSet (String × Nat × Nat) := {}
  ind : Std.HashMap String Nat := {}
  pendingEdges : Array (String × String × String) := #[]
  pendingInds : Array (String × String) := #[]

def strArr (j : Json) (k : String) : Except String (Array String) :=
  match j.getObjVal? k with
  | .ok v => do
      let a ← v.getArr?
      a.mapM fun x => x.getStr?
  | .error _ => pure #[]

/-- Prefix declarations `Prefix(p:=<iri>)` of the source text. -/
def prefixes (text : String) : List (String × String) :=
  (text.splitOn "Prefix(").drop 1 |>.filterMap fun chunk =>
    match chunk.splitOn ":=<" with
    | p :: rest :: _ => some (p.trimAscii.toString, (rest.splitOn ">").headD "")
    | _ => none

/-- Expand an abbreviated name of the export to a full IRI. -/
def expand (pfx : List (String × String)) (s : String) : String :=
  if s.startsWith "<" && s.endsWith ">" then ((s.drop 1).dropEnd 1).toString
  else if s.startsWith "_:" || s.startsWith "http://" || s.startsWith "https://" || s.startsWith "urn:" then s
  else match s.splitOn ":" with
    | p :: rest@(_ :: _) =>
      match pfx.lookup p with
      | some iri => iri ++ ":".intercalate rest
      | none => s
    | _ => s

def addLine (pfx : List (String × String)) (aux : Bool) (r : Raw) (j : Json) : Except String Raw := do
  let strArr := fun j k => do let a ← strArr j k; pure (a.map (expand pfx))
  let kind ← (← j.getObjVal? "kind").getStr?
  let pre := if aux then "aux_" else ""
  if kind == pre ++ "element" then
    let id ← (← j.getObjVal? "id").getStr?
    if r.index.contains id then throw s!"duplicate element {id}"
    let k := r.index.size
    let cs ← strArr j "classes"
    let is ← strArr j "individuals"
    pure { r with index := r.index.insert id k,
                  cls := cs.foldl (fun s c => s.insert (c, k)) r.cls,
                  pendingInds := r.pendingInds ++ is.map (·, id) }
  else if kind == pre ++ "edge" then
    let ro := expand pfx (← (← j.getObjVal? "role").getStr?)
    let f ← (← j.getObjVal? "from").getStr?
    let t ← (← j.getObjVal? "to").getStr?
    pure { r with pendingEdges := r.pendingEdges.push (ro, f, t) }
  else if kind == pre ++ "same" then
    let e ← (← j.getObjVal? "element").getStr?
    let is ← strArr j "individuals"
    pure { r with pendingInds := r.pendingInds ++ is.map (·, e) }
  else pure r

def elem (r : Raw) (id : String) : Except String Nat :=
  match r.index.get? id with
  | some k => pure k
  | none => throw s!"unknown element {id}"

/-- Build one finite structure from the lines of one model. -/
def build (pfx : List (String × String)) (aux : Bool) (lines : Array Json) :
    Except String (Option FModel) := do
  let mut r : Raw := {}
  for j in lines do
    r ← addLine pfx aux r j
  if r.index.size == 0 then return none
  for (ro, f, t) in r.pendingEdges do
    let a ← elem r f
    let b ← elem r t
    r := { r with role := r.role.insert (ro, a, b) }
  for (i, e) in r.pendingInds do
    let k ← elem r e
    match r.ind.get? i with
    | some k' => if k' != k then throw s!"individual {i} on two elements"
    | none => r := { r with ind := r.ind.insert i k }
  let n := r.index.size - 1
  let fin : Nat → Fin (n + 1) := fun k => ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let cls := r.cls
  let role := r.role
  let ind := r.ind
  let I : FiniteInterpretation (n + 1) := {
    cls := fun a x => cls.contains (a, x.val)
    role := fun ro x y => role.contains (ro, x.val, y.val)
    ind := fun i => match i with
      | .named iri => fin ((ind.get? iri).getD 0)
      | .anon l => fin ((ind.get? ("_:" ++ l)).getD 0)
  }
  return some ⟨n, I⟩

def readExport (pfx : List (String × String)) (text : String) : Except String (String × List FModel) := do
  let js ← (text.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty) |>.mapM Json.parse
  let header ← match js.find? (fun j => (j.getObjValAs? String "kind").toOption == some "model") with
    | some h => pure h
    | none => throw "no model header line"
  let status ← header.getObjValAs? String "status"
  let arr := js.toArray
  let m0 ← build pfx false arr
  let m1 ← build pfx true arr
  pure (status, m0.toList ++ m1.toList)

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

/-- Why a certificate was rejected (reporting only; not part of the check). -/
def diagnose (O : Ontology) (ms : List FModel) (p : Publication) : List String := Id.run do
  let mut out : List String := []
  let mut i := 0
  for M in ms do
    match O.axioms.find? (fun ax => !(supportedAxiom ax && M.2.evalAxiom ax)) with
    | some ax => out := out ++ [s!"structure {i} is not a model (dropped): fails {((toString (repr ax)).replace "\n" " ").take 300}"]
    | none => pure ()
    i := i + 1
  let ms := goodModels O ms
  if !signatureB O p then out := out ++ ["published rows do not cover the source class signature"]
  for row in p.rows do
    match row.supers with
    | none => pure ()
    | some supers =>
      if !witB ms row.iri then out := out ++ [s!"no element in satisfiable class {row.iri}"]
      else
        for b in O.classNames do
          if !(b == row.iri || supers.contains b || sepB ms row.iri b) then
            out := out ++ [s!"unseparated: {row.iri} not published below {b}"]
  return out

end KMHTModelCert

def main (args : List String) : IO UInt32 := do
  match args with
  | source :: exportFile :: classification :: more =>
    try
      let text ← IO.FS.readFile source
      let ex ← IO.FS.readFile exportFile
      let cl ← IO.FS.readFile classification
      let exs ← more.mapM IO.FS.readFile
      let result : Except String (String × String × Bool × List String) := do
        let O ← ContextCalculus.OWL.parse text
        let pfx := KMHTModelCert.prefixes text
        let (status, ms) ← KMHTModelCert.readExport pfx ex
        let extra ← exs.mapM (KMHTModelCert.readExport pfx)
        let ms := ms ++ (extra.map (·.2)).flatten
        let p ← KMHTModelCert.decodeClassification O (← Json.parse cl)
        let ok := checkNeg O ms p
        pure (status, s!"{(goodModels O ms).length} of {ms.length}", ok, if ok then [] else KMHTModelCert.diagnose O ms p)
      match result with
      | .ok (st, k, true, _) =>
        IO.println s!"model certificate accepted ({k} structures are models, export status {st})"
        return (0 : UInt32)
      | .ok (st, k, false, why) =>
        IO.eprintln s!"model certificate rejected ({k} structures are models, export status {st})"
        for w in why.take 20 do IO.eprintln s!"  {w}"
        if why.length > 20 then IO.eprintln s!"  ... {why.length - 20} more"
        return (1 : UInt32)
      | .error e =>
        IO.eprintln s!"model certificate declined: {e}"
        return (3 : UInt32)
    catch e =>
      IO.eprintln s!"model certificate IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-ht-model-cert-check SOURCE.ofn EXPORT.jsonl CLASSIFICATION.json [EXPORT.jsonl ...]"
    return (2 : UInt32)
