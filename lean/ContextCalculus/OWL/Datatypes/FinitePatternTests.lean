import ContextCalculus.OWL.Datatypes.FinitePatternCardinality

namespace ContextCalculus.OWL.Datatypes.XSDPattern

example : parseMatch "" "" = some true := by decide +kernel
example : parseMatch "α😀" "α😀" = some true := by decide +kernel
example : parseMatch "α" "xα" = some false := by decide +kernel
example : parseMatch "^a$" "^a$" = some true := by decide +kernel
example : parseMatch "^a$" "a" = some false := by decide +kernel
example : parseMatch "a|bc" "bc" = some true := by decide +kernel
example : parseMatch "a|bc" "ac" = some false := by decide +kernel
example : parseMatch "a|" "" = some true := by decide +kernel
example : parseMatch "." "😀" = some true := by decide +kernel
example : parseMatch "." "\n" = some false := by decide +kernel
example : parseMatch "." "\t" = some true := by decide +kernel
example : parseMatch "." (String.singleton (Char.ofNat 0)) = some false := by decide +kernel
example : parseMatch "\\|\\n" "|\n" = some true := by decide +kernel
example : parseMatch "a*" "aaa" = none := by decide +kernel
example : parseMatch "[a-z]" "a" = none := by decide +kernel
example : parseMatch "\\d" "1" = none := by decide +kernel
example : parseMatch "(a)" "a" = none := by decide +kernel
example : parseMatch "\\" "" = none := by decide +kernel

example : (CharClass.range 'α' 'ω').test 'λ' = true := by decide +kernel
example : (CharClass.subtract (.range 'α' 'ω') (.literal 'λ')).test 'λ' = false := by decide +kernel
example : matchB (.seq (.alt (.atom (.literal 'α')) (.atom (.literal 'β')))
    (.atom .wildcard)) "β😀" = true := by decide +kernel

#eval show IO Unit from do
  for patternText in ["a*", "a+", "a?", "a{2}", "(a)", "[a-z]", "\\d", "\\p{L}", "\\$"] do
    unless (parse patternText).isNone do
      throw (IO.userError s!"unsupported syntax accepted: {patternText}")
  let literal := String.ofList (List.replicate 64 'α')
  unless parseMatch literal literal == some true do
    throw (IO.userError "64-character Unicode literal failed")
  unless parseMatch literal (literal ++ "α") == some false do
    throw (IO.userError "whole-string matching failed")
  IO.println "finite pattern runtime: unsupported syntax rejected; 64-character Unicode literal and whole-string controls passed"

end ContextCalculus.OWL.Datatypes.XSDPattern

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.matchB_correct
