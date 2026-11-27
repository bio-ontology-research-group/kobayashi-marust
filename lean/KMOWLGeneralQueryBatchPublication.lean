import Lean.Data.Json
import ContextCalculus.OWLFrontend.GeneralQueryBatchPublication
import ContextCalculus.SRIQN.GeneralNominalHintFast

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend.GeneralQueryBatchPublication

namespace KMOWLGeneralQueryBatchPublication
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Exact flat-object keys, compared after JSON escape decoding. -/
partial def fields (allowed seen : List String) (acc : List (String × Json)) : Parser Json := do
  Json.Parser.lookahead (· == '"') "object key"; skip
  let key ← Json.Parser.str
  unless allowed.contains key do fail "unknown field"
  if seen.contains key then fail "duplicate field"
  ws
  Json.Parser.lookahead (· == ':') ":"; skip; ws
  let value ← Json.Parser.anyCore
  let next ← any
  if next == '}' then
    ws
    unless seen.length + 1 == allowed.length do fail "missing field"
    return Json.mkObj ((key,value)::acc)
  else if next == ',' then
    ws
    fields allowed (key::seen) ((key,value)::acc)
  else fail "expected comma or object end"

def objectJson (allowed : List String) : Parser Json := do
  ws
  Json.Parser.lookahead (· == '{') "object"; skip; ws
  let value ← fields allowed [] []
  eof
  return value

structure WireRequest where
  format : String
  source : String
  queries : List String
 deriving FromJson
structure WireCandidate where
  format : String
  source : String
  queries : List String
  answers : List Bool
 deriving FromJson

def decodeRequest (text : String) : Except String Request := do
  let json ← Parser.run (objectJson ["format","source","queries"]) text
  let w : WireRequest ← fromJson? json
  unless w.format == "km-typed-query-batch-request-v1" do throw "unsupported batch request format"
  pure ⟨w.source,w.queries⟩

def decodeCandidate (text : String) : Except String Candidate := do
  let json ← Parser.run (objectJson ["format","source","queries","answers"]) text
  let w : WireCandidate ← fromJson? json
  unless w.format == "km-typed-query-batch-answer-v1" do throw "unsupported batch answer format"
  pure ⟨w.source,w.queries,w.answers⟩

def readUTF8 (path : String) : IO String := do
  let bytes ← IO.FS.readBinFile path
  match String.fromUTF8? bytes with
  | some text => pure text
  | none => throw (IO.userError s!"invalid UTF-8 in {path}")

def publish {source : String} (request : Request) (candidate : Candidate)
    (_h : checkPublication source request candidate = .ok true) : IO UInt32 := do
  IO.println (Json.mkObj [("format",Json.str "owl-typed-query-batch-publication-v1"),
    ("accepted",Json.bool true),("source",Json.str request.source),
    ("queries",toJson request.queries),("answers",toJson candidate.answers)]).compress
  return (0 : UInt32)

theorem publish_sound (pat : String → String → Prop) (bi : BuiltIns (Datatypes.owl2MapP pat))
    {source : String} {request : Request} {candidate : Candidate}
    (h : checkPublication source request candidate = .ok true) :
    request.source = source ∧ candidate.source = source ∧ candidate.queries = request.queries ∧
      (∃ R, ContextCalculus.OWL.parseR source = .ok R) ∧
      List.Forall₂ (AnswerExactAt pat bi source) request.queries candidate.answers :=
  checkPublication_sound pat bi h

def main (args : List String) : IO UInt32 := do
  match args with
  | [sourcePath,requestPath,candidatePath] =>
    try
      let source ← readUTF8 sourcePath
      let requestText ← readUTF8 requestPath
      let candidateText ← readUTF8 candidatePath
      match decodeRequest requestText, decodeCandidate candidateText with
      | .error e, _ | _, .error e =>
        IO.eprintln s!"typed query batch declined: {e}"
        return (3 : UInt32)
      | .ok request, .ok candidate =>
        match h : checkPublication source request candidate with
        | .ok true => publish request candidate h
        | .ok false =>
          IO.eprintln "typed query batch rejected: source/query list binding, answer count or Boolean mismatch"
          return (1 : UInt32)
        | .error e =>
          IO.eprintln s!"typed query batch declined: {e}"
          return (3 : UInt32)
    catch e =>
      IO.eprintln s!"typed query batch IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-general-query-batch-publication SOURCE.ofn REQUEST.json CANDIDATE.json"
    return (2 : UInt32)
end KMOWLGeneralQueryBatchPublication

def main := KMOWLGeneralQueryBatchPublication.main
#print axioms KMOWLGeneralQueryBatchPublication.publish_sound
