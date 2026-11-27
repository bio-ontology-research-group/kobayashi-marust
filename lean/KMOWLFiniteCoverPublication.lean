import Lean.Data.Json
import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.FiniteCoverPublication

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend.FiniteCover

namespace KMOWLFiniteCoverPublication

structure WireRow where
  iri : String
  supers : Option (Array String)
deriving FromJson

structure WirePublication where
  format : String
  consistent : Bool
  rows : Array WireRow
deriving FromJson

def WirePublication.decode (w : WirePublication) : Except String Publication := do
  unless w.format == "km-finite-cover-classification-v1" do
    throw "unsupported finite-cover publication format"
  pure {
    consistent := w.consistent
    rows := w.rows.toList.map fun r => ⟨r.iri, r.supers.map Array.toList⟩ }

def main (args : List String) : IO UInt32 := do
  match args with
  | [source, candidate] =>
    try
      let text ← IO.FS.readFile source
      let wire ← IO.FS.readFile candidate
      let result : Except String Bool := do
        let O ← ContextCalculus.OWL.parse text
        let w : WirePublication ← fromJson? (← Json.parse wire)
        let p ← w.decode
        checkPublication O p
      match result with
      | .ok true =>
        IO.println "{\"format\":\"owl-finite-cover-publication-v1\",\"accepted\":true}"
        return (0 : UInt32)
      | .ok false =>
        IO.eprintln "finite-cover publication rejected: signature or answer mismatch"
        return (1 : UInt32)
      | .error reason =>
        IO.eprintln s!"finite-cover publication declined: {reason}"
        return (3 : UInt32)
    catch e =>
      IO.eprintln s!"finite-cover publication IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-finite-cover-publication SOURCE.ofn CANDIDATE.json"
    return (2 : UInt32)

end KMOWLFiniteCoverPublication

def main := KMOWLFiniteCoverPublication.main
