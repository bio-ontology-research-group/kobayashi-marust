import ContextCalculus.OWL.Datatypes.StringProfilePatternTests
open ContextCalculus.OWL.Datatypes
open ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition

def main : IO Unit := do
  let controls : List (String × List (String × Bool) × Fin 7 × List (Fin 3 × Nat) × List (ValOf ℚ) × Option (Option Nat)) :=
    [("unnormalized-one",[],0,[(0,1)],[],some (some 3)),
     ("normalized-not-token-one",[],1,[(0,1)],[],some (some 1)),
     ("token-not-nmtoken-one",[],2,[(0,1)],[],some (some 140396)),
     ("nmtoken-not-name-one",[],3,[(0,1)],[],some (some 127)),
     ("name-not-ncname-one",[],4,[(0,1)],[],some (some 1)),
     ("ncname-not-language-one",[],5,[(0,1)],[],some (some 971453)),
     ("language-one",[],6,[(0,1)],[],some (some 52)),
     ("token-empty",[],2,[(0,0)],[],some (some 1)),
     ("language-empty",[],6,[(0,0)],[],some (some 0)),
     ("negative-dot-unnormalized",[(".",false)],0,[(0,1)],[],some (some 2)),
     ("dot-unnormalized",[(".",true)],0,[],[],some (some 1)),
     ("dot-ncname-minus-alpha",[(".",true),("α",false)],5,[],[],some (some 971452)),
     ("name-colon",[(".",true)],4,[],[],some (some 1)),
     ("language-minus-a",[(".",true),("a",false)],6,[],[],some (some 51)),
     ("unicode-overlap",[("α|😀|a",true),("😀",false)],5,[],[],some (some 1)),
     ("duplicate-exclusion",[("α|😀",true)],5,[],[.str "α" none,.str "α" none],some (some 1)),
     ("foreign-values-retained",[("α",true)],5,[],[.str "α" (some "el"),.uri "α"],some (some 1)),
     ("wrong-profile-exclusion",[(".",true)],6,[],[.str "α" none,.str ":" none],some (some 52)),
     ("nonxml-exclusion",[(".",false)],0,[(0,1)],[.str "\x00" none],some (some 2)),
     ("contradictory-patterns",[("α",true),("α",false)],5,[],[],some (some 0)),
     ("contradictory-lengths",[],6,[(1,3),(2,1)],[],some (some 0)),
     ("language-tail",[],6,[(1,1)],[],some none),
     ("name-with-colon-tail",[],4,[(1,1)],[],some none),
     ("unsupported-negative",[("a*",false)],6,[],[],none)]
  for (name,patterns,level,bounds,points,want) in controls do
    let start ← IO.monoMsNow
    let got := parsedProfileSize patterns level bounds points
    unless got == want do throw (IO.userError s!"{name}: got {got}, expected {want}")
    let stop ← IO.monoMsNow
    IO.println s!"PASS {name}: {stop-start} ms"
    (← IO.getStdout).flush
  IO.println s!"{controls.length} shared string-profile pattern controls passed"
