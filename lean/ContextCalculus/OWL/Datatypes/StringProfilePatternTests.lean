import ContextCalculus.OWL.Datatypes.StringProfilePatternCells

namespace ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.Tests

example : (List.finRange 10).map weights = [31,3,1,140396,116,10,1,1,52,971453] := by decide +kernel
example : (["\t"," ","!","0",":","α","a"].map fun s => (profile s.toList).val) =
    [0,1,2,3,4,5,6] := by decide +kernel
example : (profileMachine 2).stringTest classify "" = true := by decide +kernel
example : (profileMachine 0).stringTest classify "\x00" = false := by decide +kernel
example : (profileMachine 5).stringTest classify "😀" = true := by decide +kernel
example : languageMachine.stringTest classify "α" = false := by decide +kernel
example : languageMachine.stringTest classify "en-GB" = true := by decide +kernel
example : tokenMachine.stringTest classify "a b" = true := by decide +kernel
example : tokenMachine.stringTest classify "a  b" = false := by decide +kernel
example : nameMachine.stringTest classify "a:b" = true := by decide +kernel
example : ncnameMachine.stringTest classify "a:b" = false := by decide +kernel
example : (letters {'a','α',':','\r','\n'}).length = 15 := by
  simp [letters]; decide +kernel
example : letterWeights {'a','α',':','\r','\n'} (.inl 1) = 1 := by decide +kernel
example : letterWeights {'a','α',':','\r','\n'} (.inl 7) = 0 := by decide +kernel
example : letterWeights {'a','α',':','\r','\n'} (.inl 8) = 51 := by decide +kernel
example : letterWeights {'a','α',':','\r','\n'} (.inl 9) = 971452 := by decide +kernel
example : XSDPattern.CellCompiler.parseRequirements [("a*",false)] = none := by decide +kernel

example : XSDPattern.CellCompiler.finiteBound [] [(1,9),(2,2)] = some 2 := by decide +kernel
example : XSDPattern.CellCompiler.finiteBound [] [(1,9)] = none := by decide +kernel
example : XSDPattern.CellCompiler.finiteBound [] [(0,0)] = some 0 := by decide +kernel

end ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.Tests
