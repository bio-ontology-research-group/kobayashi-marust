import Lean.Data.Json
import ContextCalculus.OWL.Rules
import ContextCalculus.OWLFrontend.GeneralRulePublication
import ContextCalculus.SRIQN.GeneralNominalHintFast

open Lean ContextCalculus.OWL
open ContextCalculus.OWLFrontend.FiniteCover (Publication)
open ContextCalculus.OWLFrontend.GeneralRulePublication

namespace KMOWLGeneralRulePublication

structure WireRow where
  iri : String
  supers : Option (Array String)
deriving FromJson

structure WirePublication where
  format : String
  consistent : Bool
  rows : Array WireRow
deriving FromJson

/-- Wire strings are exact IRIs, not prefixed tokens. The typed original
source determines the complete signature, including declaration-only names. -/
def WirePublication.decode (w : WirePublication) : Except String Publication := do
  unless w.format == "km-finite-cover-classification-v1" do
    throw "unsupported publication format"
  pure {
    consistent := w.consistent
    rows := w.rows.toList.map fun r => ⟨r.iri, r.supers.map Array.toList⟩ }

/-- This is the only acceptance output path, and its argument is the
checked equation for this source and this candidate. -/
def publish {R : OntologyR} {p : Publication}
    (_h : checkPublication R p = some true) : IO UInt32 := do
  IO.println "{\"format\":\"owl-general-rule-publication-v1\",\"accepted\":true}"
  return (0 : UInt32)

theorem publish_sound (pat : String → String → Prop) (bi : BuiltIns (Datatypes.owl2MapP pat)) {R : OntologyR} {p : Publication}
    (h : checkPublication R p = some true) :
    PublicationExactAt (Datatypes.owl2MapP pat) bi R p :=
  (checkPublication_exact pat bi h).1 rfl

def main (args : List String) : IO UInt32 := do
  match args with
  | [source, candidate] =>
    try
      let text ← IO.FS.readFile source
      let wire ← IO.FS.readFile candidate
      let parsed : Except String (OntologyR × Publication) := do
        let R ← ContextCalculus.OWL.parseR text
        let w : WirePublication ← fromJson? (← Json.parse wire)
        let p ← w.decode
        pure (R,p)
      match parsed with
      | .error reason =>
        IO.eprintln s!"general rule publication declined: {reason}"
        return (3 : UInt32)
      | .ok (R,p) =>
        match h : checkPublication R p with
        | some true => publish h
        | some false =>
          IO.eprintln "general rule publication rejected: signature or answer mismatch"
          return (1 : UInt32)
        | none =>
          IO.eprintln "general rule publication declined: source or a required query is outside the admitted fragment"
          return (3 : UInt32)
    catch e =>
      IO.eprintln s!"general rule publication IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-general-rule-publication SOURCE.ofn CANDIDATE.json"
    return (2 : UInt32)

end KMOWLGeneralRulePublication

def main := KMOWLGeneralRulePublication.main
#print axioms KMOWLGeneralRulePublication.publish_sound
