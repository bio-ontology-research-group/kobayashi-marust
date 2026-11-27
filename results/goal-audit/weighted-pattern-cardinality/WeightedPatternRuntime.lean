import ContextCalculus.OWL.Datatypes.FinitePatternWeightedTests
open ContextCalculus.OWL.Datatypes.XSDPattern

def main : IO Unit := do
  let dot := 1112031
  let controls : List (String × List String × Option (Option Nat)) :=
    [("", [], some (some 1)), ("", ["",""], some (some 0)),
     ("a|a", [], some (some 1)), (".", [], some (some dot)),
     ("α|😀", ["😀","😀","outside"], some (some 1)),
     ("a.|.a", [], some (some (2*dot-1))),
     (".|\\n", [], some (some (dot+1))),
     ("\\r|\\n", ["\n","\n"], some (some 1)),
     ("..|a.", [], some (some (dot^2))),
     ("^$", [], some (some 1)), ("a*", [], none)]
  for (patternText,excluded,want) in controls do
    let start ← IO.monoMsNow
    let got := parseSizeWithout patternText excluded
    unless got == want do
      throw (IO.userError s!"weighted pattern count failed: {patternText}: {got}, expected {want}")
    let stop ← IO.monoMsNow
    IO.println s!"PASS weighted {patternText}: {stop-start} ms"
    (← IO.getStdout).flush
  let literal := String.ofList (List.replicate 64 'α')
  let start ← IO.monoMsNow
  unless parseSizeWithout literal [] == some (some 1) do
    throw (IO.userError "64-character literal count failed")
  let stop ← IO.monoMsNow
  IO.println s!"PASS weighted 64-character literal: {stop-start} ms"
  IO.println "12 weighted Unicode pattern controls passed"

  let step := fun (_ : Fin 1) (_ : Unit) => (0 : Fin 1)
  let counts := [ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSizeWindow step (fun _ => true) 0 (fun _ => 1),
    ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSizeWindow step (fun _ => false) 0 (fun _ => 1),
    ContextCalculus.OWL.Datatypes.FiniteDFA.weightedSizeWindow step (fun _ => true) 0 (fun _ => 0)]
  unless counts == [none, some 0, some 1] do
    throw (IO.userError "shared count window boundary case failed")
  IO.println "3 shared-window boundary controls passed"
