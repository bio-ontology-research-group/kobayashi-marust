import Lean.Data.Json
import ContextCalculus.OWL.Parse
import ContextCalculus.OWLFrontend.GeneralRulePublication
import ContextCalculus.SRIQN.GeneralNominalHintFast

open Lean ContextCalculus.OWL ContextCalculus.OWLFrontend
open ContextCalculus.OWLFrontend.FiniteCover (Publication)
open ContextCalculus.OWLFrontend.GeneralPublication

namespace KMOWLGeneralPublication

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

/-- Ordinary-source acceptance requires the checked equation for this
source and this candidate. The rule/key fallback has its own proved path. -/
def publish {O : Ontology} {p : Publication}
    (_h : checkPublication O p = some true) : IO UInt32 := do
  IO.println "{\"format\":\"owl-general-publication-v1\",\"accepted\":true}"
  return (0 : UInt32)

theorem publish_sound (pat : String → String → Prop) {O : Ontology} {p : Publication}
    (h : checkPublication O p = some true) :
    PublicationExactAt (Datatypes.owl2MapP pat) O p :=
  (checkPublication_exact pat h).1 rfl

/-- The rule/key fallback checks the same original text and complete candidate.
Its accepted output uses the primary classification protocol. -/
def publishRules {R : OntologyR} {p : Publication}
    (_h : GeneralRulePublication.checkPublication R p = some true) : IO UInt32 := do
  IO.println "{\"format\":\"owl-general-publication-v1\",\"accepted\":true}"
  return (0 : UInt32)

theorem publishRules_sound (pat : String → String → Prop)
    (bi : BuiltIns (Datatypes.owl2MapP pat)) {R : OntologyR} {p : Publication}
    (h : GeneralRulePublication.checkPublication R p = some true) :
    GeneralRulePublication.PublicationExactAt (Datatypes.owl2MapP pat) bi R p :=
  (GeneralRulePublication.checkPublication_exact pat bi h).1 rfl

def checkRules (text : String) (p : Publication) : IO UInt32 := do
  match ContextCalculus.OWL.parseR text with
  | .error reason =>
    IO.eprintln s!"general publication declined: {reason}"
    return (3 : UInt32)
  | .ok R =>
    match h : GeneralRulePublication.checkPublication R p with
    | some true => publishRules h
    | some false =>
      IO.eprintln "general publication rejected: signature or answer mismatch"
      return (1 : UInt32)
    | none =>
      IO.eprintln "general publication declined: source or a required query is outside the admitted fragment"
      return (3 : UInt32)

def main (args : List String) : IO UInt32 := do
  match args with
  | [source, candidate] =>
    try
      let text ← IO.FS.readFile source
      let wire ← IO.FS.readFile candidate
      let candidate : Except String Publication := do
        let w : WirePublication ← fromJson? (← Json.parse wire)
        w.decode
      match candidate with
      | .error reason =>
        IO.eprintln s!"general publication declined: {reason}"
        return (3 : UInt32)
      | .ok p =>
        match ContextCalculus.OWL.parse text with
        | .error _ => checkRules text p
        | .ok O =>
          match h : checkPublication O p with
          | some true => publish h
          | some false =>
            IO.eprintln "general publication rejected: signature or answer mismatch"
            return (1 : UInt32)
          | none => checkRules text p
    catch e =>
      IO.eprintln s!"general publication IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-owl-general-publication SOURCE.ofn CANDIDATE.json"
    return (2 : UInt32)

end KMOWLGeneralPublication

def main := KMOWLGeneralPublication.main
#print axioms KMOWLGeneralPublication.publish_sound

#print axioms KMOWLGeneralPublication.publishRules_sound
