import ContextCalculus.OWL.Datatypes.FinitePatternMembershipTests
open ContextCalculus.OWL.Datatypes
open ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler

def main : IO Unit := do
  let controls : List (String × List (String × Bool) × List (Fin 3 × Nat) × List (ValOf ℚ) × Option (Option Nat)) :=
    [("xml-one",[],[(0,1)],[],some (some 1112033)),
     ("xml-empty",[],[(2,0)],[],some (some 1)),
     ("xml-tail",[],[(1,1)],[],some none),
     ("dot-minus-literal",[(".",true),("a",false)],[],[],some (some 1112030)),
     ("negative-dot-length-one",[(".",false)],[(0,1)],[],some (some 2)),
     ("negative-literal-tail",[("a",false)],[(1,2)],[],some none),
     ("contradictory-polarities",[("a",true),("a",false)],[],[],some (some 0)),
     ("contradictory-lengths",[("a",false)],[(1,3),(2,1)],[],some (some 0)),
     ("unicode-overlap",[("α|😀",true),("😀",false)],[],[],some (some 1)),
     ("duplicate-exclusion",[("a|α",true)],[],[.str "a" none,.str "a" none],some (some 1)),
     ("foreign-values-do-not-remove",[("a",true)],[],[.str "a" (some "en"),.uri "a"],some (some 1)),
     ("invalid-xml-does-not-remove",[(".",false)],[(0,1)],[.str "\x00" none],some (some 2)),
     ("negative-empty-excluded",[("a",false)],[(0,0)],[.str "" none,.str "" none],some (some 0)),
     ("supplementary-scalar",[("😀",true)],[(0,1)],[],some (some 1)),
     ("positive-pattern-tail-empty",[("a",true)],[(1,2)],[],some (some 0)),
     ("unbounded-complement",[("a",false)],[],[],some none),
     ("unsupported-negative",[("a*",false)],[],[],none),
     ("unsupported-later",[("a",false),("[α-ω]",false)],[],[],none)]
  for (name,patterns,bounds,points,want) in controls do
    let start ← IO.monoMsNow
    let got := parsedSize patterns bounds points
    unless got == want do throw (IO.userError s!"{name}: got {got}, expected {want}")
    let stop ← IO.monoMsNow
    IO.println s!"PASS {name}: {stop-start} ms"
    (← IO.getStdout).flush
  IO.println s!"{controls.length} Boolean pattern value-cell controls passed"
