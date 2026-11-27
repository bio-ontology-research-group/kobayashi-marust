import Lean.Data.Json
import ContextCalculus.OWLFrontend.GeneralQueryPublication
import ContextCalculus.OWLFrontend.GeneralQueryDecision
import ContextCalculus.SRIQN.GeneralNominalHintFast

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend.GeneralQueryPublication

namespace KMOWLGeneralQueryPublication
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Parse the flat candidate object without silently overwriting duplicate
keys. Escaped spellings are compared after JSON string decoding. -/
partial def fields (seen : List String) (acc : List (String × Json)) : Parser Json := do
  Json.Parser.lookahead (· == '"') "object key"; skip
  let key ← Json.Parser.str
  unless ["format","source","query","answer"].contains key do fail "unknown candidate field"
  if seen.contains key then fail "duplicate candidate field"
  ws
  Json.Parser.lookahead (· == ':') ":"; skip; ws
  let value ← Json.Parser.anyCore
  let next ← any
  if next == '}' then
    ws
    unless seen.length + 1 == 4 do fail "missing candidate field"
    return Json.mkObj ((key,value)::acc)
  else if next == ',' then
    ws
    fields (key::seen) ((key,value)::acc)
  else fail "expected comma or object end"

def candidateJson : Parser Json := do
  ws
  Json.Parser.lookahead (· == '{') "candidate object"; skip; ws
  let value ← fields [] []
  eof
  return value

structure WireClaim where
  format : String
  source : String
  query : String
  answer : Bool
deriving FromJson

def decode (text : String) : Except String Claim := do
  let json ← Parser.run candidateJson text
  let w : WireClaim ← fromJson? json
  unless w.format == "km-typed-query-answer-v1" do throw "unsupported query answer format"
  pure ⟨w.source,w.query,w.answer⟩

/-- Invalid UTF-8 is refused rather than replaced before text binding. -/
def readUTF8 (path : String) : IO String := do
  let bytes ← IO.FS.readBinFile path
  match String.fromUTF8? bytes with
  | some text => pure text
  | none => throw (IO.userError s!"invalid UTF-8 in {path}")

/-- Only an exact checked source/query/answer equation can reach this output. -/
def publish {source query : String} (p : Claim)
    (_h : checkPublication source query p = .ok true) : IO UInt32 := do
  IO.println (Json.mkObj [("format",Json.str "owl-typed-query-publication-v1"),
    ("accepted",Json.bool true),("source",Json.str p.source),("query",Json.str p.query),
    ("answer",Json.bool p.answer)]).compress
  return (0 : UInt32)

theorem publish_sound (pat : String → String → Prop) (bi : BuiltIns (Datatypes.owl2MapP pat))
    {source query : String} {p : Claim} (h : checkPublication source query p = .ok true) :
    p.source = source ∧ p.query = query ∧
      ∃ R q, ContextCalculus.OWL.parseR source = .ok R ∧ parseQuery query = .ok q ∧
        (p.answer = true ↔ ContextCalculus.OWLFrontend.GeneralRules.typedEntails
          (Datatypes.owl2MapP pat) bi R q) :=
  checkPublication_sound pat bi h

/-- The decision branch has no candidate input; the actual computed Boolean
is connected to the same publication contract by a kernel-checked equation. -/
def publishDecision {source query : String} (p : Claim)
    (h : ContextCalculus.OWLFrontend.GeneralQueryDecision.decide source query = .ok p) : IO UInt32 :=
  publish p (ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_accepts h)

theorem publishDecision_sound (pat : String → String → Prop) (bi : BuiltIns (Datatypes.owl2MapP pat))
    {source query : String} {p : Claim}
    (h : ContextCalculus.OWLFrontend.GeneralQueryDecision.decide source query = .ok p) :
    p.source = source ∧ p.query = query ∧
      ∃ R q, ContextCalculus.OWL.parseR source = .ok R ∧ parseQuery query = .ok q ∧
        (p.answer = true ↔ ContextCalculus.OWLFrontend.GeneralRules.typedEntails
          (Datatypes.owl2MapP pat) bi R q) :=
  ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_sound pat bi h

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--decide",sourcePath,queryPath] =>
    try
      let source ← readUTF8 sourcePath
      let query ← readUTF8 queryPath
      match h : ContextCalculus.OWLFrontend.GeneralQueryDecision.decide source query with
      | .ok p => publishDecision p h
      | .error reason =>
          IO.eprintln s!"typed query decision declined: {reason}"
          return (3 : UInt32)
    catch e =>
      IO.eprintln s!"typed query decision IO error: {e}"
      return (2 : UInt32)
  | [sourcePath,queryPath,candidatePath] =>
    try
      let source ← readUTF8 sourcePath
      let query ← readUTF8 queryPath
      let candidate ← readUTF8 candidatePath
      match decode candidate with
      | .error reason => IO.eprintln s!"typed query publication declined: {reason}"; return (3 : UInt32)
      | .ok p =>
        match h : checkPublication source query p with
        | .ok true => publish p h
        | .ok false =>
          IO.eprintln "typed query publication rejected: source/query binding or Boolean mismatch"
          return (1 : UInt32)
        | .error reason =>
          IO.eprintln s!"typed query publication declined: {reason}"
          return (3 : UInt32)
    catch e =>
      IO.eprintln s!"typed query publication IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-general-query-publication SOURCE.ofn QUERY.ofn CANDIDATE.json | --decide SOURCE.ofn QUERY.ofn"
    return (2 : UInt32)
end KMOWLGeneralQueryPublication

def main := KMOWLGeneralQueryPublication.main
#print axioms KMOWLGeneralQueryPublication.publish_sound

#print axioms KMOWLGeneralQueryPublication.publishDecision_sound
