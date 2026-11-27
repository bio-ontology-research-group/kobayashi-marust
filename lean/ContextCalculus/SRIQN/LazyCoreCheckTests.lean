import ContextCalculus.SRIQN.LazyCoreCheck

namespace ContextCalculus.SRIQN.Proc

/-- Forty-three concepts would make the old full record universe enormous. -/
def nominalLower43 : SRIQ.Ontology (Fin 43) (Fin 1) :=
  [.exRight 1 (.pos 0) 0]

def oneCore43 : Fin 1 → Finset (Fin 43) := fun _ => {0, 1}

def impossibleLower43 : SRIQ.Ontology (Fin 43) (Fin 1) :=
  [.exRight 1 (.pos 0) 0, .atMost 1 0 (.pos 0) 0]

example : NoAnonymousLower nominalLower43 [0] oneCore43 := by decide +kernel
example : NoAnonymousLower impossibleLower43 [0] oneCore43 := by decide +kernel

-- A missing nominal rejects before anonymous-record construction.

/-- With a nonnominal lower target the new check preserves the old fallback. -/
def anonymousLowerSmall : SRIQ.Ontology (Fin 1) (Fin 1) := [.exRight 0 (.pos 0) 0]
example : ¬ NoAnonymousLower anonymousLowerSmall [] (fun _ : Fin 1 => {0}) := by decide +kernel
example : tyCheckLazy anonymousLowerSmall [] (fun _ : Fin 1 => {0}) =
    tyCheck anonymousLowerSmall [] (fun _ : Fin 1 => {0}) :=
  tyCheckLazy_eq _ _ _

#eval show IO Unit from do
  unless tyCheckLazy nominalLower43 [0] oneCore43 do
    throw (IO.userError "nominal lower SAT core rejected")
  if tyCheckLazy impossibleLower43 [0] oneCore43 then
    throw (IO.userError "nominal lower contradictory core accepted")
  if tyCheckLazy nominalLower43 [0] (fun _ : Fin 1 => {1}) then
    throw (IO.userError "missing nominal accepted")
  IO.println "lazy core runtime: 43-concept SAT, UNSAT and missing-nominal controls passed"

end ContextCalculus.SRIQN.Proc
