import ContextCalculus.OWL.Datatypes.FinitePatternReadingTests
open ContextCalculus.OWL.Datatypes
open ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading

def count (as : List BAtom) (patterns : List (String × Bool)) (level : Fin 7) (len : Option Nat) :=
  strRSize as (fun i : Fin patterns.length => (patterns.get i).1)
    (fun i : Fin patterns.length => (patterns.get i).2) level len

def main : IO Unit := do
  let exactOne : List BAtom := [.strL .string [(0,1)]]
  let controls : List (String × List BAtom × List (String × Bool) × Fin 7 × Option Nat × Option (Option Nat)) :=
    [("existing-unnormalized-one",exactOne,[],0,some 1,some (some 3)),
     ("existing-normalized-not-token-one",exactOne,[],1,some 1,some (some 1)),
     ("existing-token-not-nmtoken-one",exactOne,[],2,some 1,some (some 140396)),
     ("existing-nmtoken-not-name-one",exactOne,[],3,some 1,some (some 127)),
     ("existing-name-not-ncname-one",exactOne,[],4,some 1,some (some 1)),
     ("existing-ncname-not-language-one",exactOne,[],5,some 1,some (some 971453)),
     ("existing-language-one",exactOne,[],6,some 1,some (some 52)),
     ("source-dot-minus-alpha",exactOne,[(".",true),("α",false)],5,some 1,some (some 971452)),
     ("negative-dot-controls",exactOne,[(".",false)],0,some 1,some (some 2)),
     ("escaped-newline",[],[("\\n",true)],0,none,some (some 1)),
     ("caret-dollar-ordinary",[],[("^a$",true)],2,none,some (some 1)),
     ("empty-branch-token",[],[("a|",true)],2,none,some (some 1)),
     ("empty-branch-language",[],[("a|",true)],6,none,some (some 1)),
     ("supplementary-name",[],[("😀",true)],5,none,some (some 1)),
     ("literal-point-excluded",[.lit (.str "α" none)],[("α",true)],5,none,some (some 0)),
     ("duplicate-literal-points",[.lit (.str "α" none),.lit (.str "α" none)],[("α|😀",true)],5,none,some (some 1)),
     ("foreign-points-retained",[.lit (.str "α" (some "el")),.lit (.uri "α")],[("α",true)],5,none,some (some 1)),
     ("tail-excludes-short",[.strL .string [(2,3)]],[("α",true)],5,none,some (some 0)),
     ("negative-tail-infinite",[.strL .string [(2,3)]],[("a",false)],6,none,some none),
     ("contradictory-row",[],[("a",true),("a",false)],6,none,some (some 0)),
     ("unsupported-negative",[],[("a*",false)],6,none,none),
     ("unsupported-later",[],[("a",true),("[a-z]",false)],6,none,none),
     ("unknown-escape",[],[("\\q",true)],6,none,none),
     ("invalid-cell-index",[],[],6,some 0,none)]
  for (name,as,patterns,level,len,want) in controls do
    let start ← IO.monoMsNow
    let got := count as patterns level len
    unless got == want do throw (IO.userError s!"{name}: got {got}, expected {want}")
    let stop ← IO.monoMsNow
    IO.println s!"PASS {name}: {stop-start} ms"
    (← IO.getStdout).flush
  IO.println s!"{controls.length} source-bound production-cell refinement controls passed"
