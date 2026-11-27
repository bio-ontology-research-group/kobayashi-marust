import ContextCalculus.OWL.Datatypes.FinitePatternTests
open ContextCalculus.OWL.Datatypes.XSDPattern

def main : IO Unit := do
  let start ← IO.monoMsNow
  for (patternText, value, expected) in [
      ("α😀", "α😀", some true), ("a|bc", "bc", some true),
      ("a|bc", "ac", some false), ("^a$", "a", some false),
      ("^a$", "^a$", some true), (".", "\n", some false),
      (".", "😀", some true), ("\\|\\n", "|\n", some true),
      ("a*", "aaa", none), ("[a-z]", "a", none), ("\\d", "1", none)] do
    unless parseMatch patternText value == expected do
      throw (IO.userError s!"pattern control failed: {patternText}")
  let literal := String.ofList (List.replicate 64 'α')
  unless parseMatch literal literal == some true &&
      parseMatch literal (literal ++ "α") == some false do
    throw (IO.userError "long Unicode literal control failed")
  let stop ← IO.monoMsNow
  IO.println s!"13 finite-pattern controls passed in {stop-start} ms"
