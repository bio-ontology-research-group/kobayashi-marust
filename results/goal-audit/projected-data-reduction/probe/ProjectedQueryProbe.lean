import ContextCalculus.OWLFrontend.GeneralQueryPublication
import ContextCalculus.SRIQN.ProjectedDataReduction
open ContextCalculus ContextCalculus.OWL ContextCalculus.OWLFrontend
open ContextCalculus.OWLFrontend.SHOIQ ContextCalculus.OWLFrontend.SHIQD ContextCalculus.OWL.Datatypes

def projectedParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsGeneralNProjected (encC T L E) cs (cellSize as)
    (SRIQD.splitCell cs (cellSize as) (sroiqBound T L E) (owlE sp)) (owlE sp) none

def report {n m p q : Nat} (O : SRIQN.DOntology (Fin n) (Fin m) (Fin p) (Fin q)) : IO Unit := do
  let expanded := SRIQN.Proc.encTransDN O
  let names := SRIQD.Proc.DataProjection.names (SRIQN.dbase expanded)
  IO.println s!"concepts={n} roles={m} dataProperties={p} dataAtoms={q} encodedConcepts={n+SRIQN.Proc.encKD O} dataSubjects={names.map Fin.val}"
  for cl in SRIQN.dbase expanded do
    match cl with
    | .obj _ => pure ()
    | _ => IO.println s!"{repr cl}"
  (← IO.getStdout).flush

def phaseReport (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : IO Unit := do
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  let O := encC T L E
  let split := SRIQD.splitCell cs (cellSize as) (sroiqBound T L E) (owlE sp)
  let parts := SRIQD.partsOf (cellSize as) (allFrees sp).length (cs.filter split)
  IO.println s!"parts={parts.length}"
  for part in parts.take 1 do
    let card := SRIQD.partCard cs (cellSize as) split (owlE sp) (SRIQD.toPart _ part)
    let before ← IO.monoMsNow
    let reduced := SRIQN.Proc.DataProjection.reduce (SRIQN.Proc.encTransDN O) card
    IO.println s!"reducedClauses={reduced.length} noms={SRIQN.noms reduced} c2a={decide (SRIQN.IsC2a reduced)}"
    let prepared := SRIQN.Support.restrictSupport (SRIQN.NominalFacts.prepareRoles reduced)
    IO.println s!"preparedClauses={prepared.length}"
    IO.println s!"preparationMs={(← IO.monoMsNow)-before}"
    for cl in prepared do IO.println s!"{repr cl}"
    (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [source,query] := args | throw (IO.userError "source query")
  let .ok R := ContextCalculus.OWL.parseR (← IO.FS.readFile source) | throw (IO.userError "parse source")
  let .ok q := GeneralQueryPublication.parseQuery (← IO.FS.readFile query) | throw (IO.userError "parse query")
  let some O := GeneralRules.typedSource R q | throw (IO.userError "source refused")
  let X := generalNominalPrep (addAxs O (q.counterexample O))
  let some T := translateSHOIQD (roleOff X) [] | throw (IO.userError "translation refused")
  let L := nomNames (roleOff X) []
  let some E := roleCls T X | throw (IO.userError "roles refused")
  unless sroiqGeneralOK T L E do throw (IO.userError "ordinary general guard refused")
  report (encC T L E)
  phaseReport T L E
  let before ← IO.monoMsNow
  let answer := !(projectedParts T L E)
  IO.println s!"answer={answer} milliseconds={(← IO.monoMsNow)-before}"
