import ContextCalculus.SRIQD.SharedDataABox
import ContextCalculus.OWLFrontend.SRIQDKBReference
import ContextCalculus.OWLFrontend.ReferenceReadout
open ContextCalculus ContextCalculus.OWLFrontend
open ContextCalculus.OWL.Datatypes

def partAliveRuntime (T : SRIQDTranslation) :=
  let sp := SHIQD.spec T.tab
  let bs := allBases sp
  let cs := cellsOf bs
  let split := SRIQD.splitCell cs (cellSize bs) (partBound T) (owlE sp)
  (SRIQD.partsOf (cellSize bs) (allFrees sp).length (cs.filter split)).map fun x =>
    SRIQD.Proc.aliveD (SRIQD.Proc.encTransQD T.ontology).2
      (SRIQD.partCard cs (cellSize bs) split (owlE sp)
        (SRIQD.toPart (allFrees sp).length x))

example (T : SRIQDTranslation) : partAliveRuntime T = partAlive T := rfl

def kbdRuntime (T : SRIQDKBTranslation) : Bool :=
  let sp := SHIQD.spec T.tab
  let bs := allBases sp
  let cs := cellsOf bs
  let split := SRIQD.splitCell cs (cellSize bs) (kbdBound T) (owlE sp)
  (SRIQD.partsOf (cellSize bs) (allFrees sp).length (cs.filter split)).any fun x =>
    SRIQD.Proc.consistentKBD (SRIQD.Proc.encTransQD T.ontology).2
      (SRIQD.partCard cs (cellSize bs) split (owlE sp)
        (SRIQD.toPart (allFrees sp).length x))
      (SRIQD.Proc.encABoxD T.ontology T.abox) none

example (T : SRIQDKBTranslation) : kbdRuntime T = kbdConsistent T none := rfl

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | return 2
  let text ← IO.FS.readFile path
  let .ok O := OWL.parse text | IO.eprintln "parse failure"; return 3
  let before ← IO.monoMsNow
  if args.contains "tbox" then
    let some T := translateSRIQD O (O.classNames ++ [probeB]) | return 3
    let rows ← IO.lazyPure fun _ => partAliveRuntime T
    IO.println s!"alive_parts={rows.length} records={rows.map Finset.card}"
  else
    let some T := translateSRIQDKB O [] [] | return 3
    let result ← IO.lazyPure fun _ => kbdRuntime T
    IO.println s!"consistent={result}"
  let after ← IO.monoMsNow
  IO.eprintln s!"elapsed_ms={after-before}"
  return 0
