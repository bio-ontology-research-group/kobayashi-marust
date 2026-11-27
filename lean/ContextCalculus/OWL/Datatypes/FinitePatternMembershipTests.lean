import ContextCalculus.OWL.Datatypes.FinitePatternMembershipCells

namespace ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.Tests
open FiniteDFA

example : parseRequirements [("a*",false)] = none := by decide +kernel
example : parseRequirements [("a",true),("[α-ω]",false)] = none := by decide +kernel
example : lengthBound [(0,3),(1,7),(2,4)] = 7 := by decide +kernel
example : lengthTest [(1,3),(2,1)] 2 = false := by decide +kernel
example : (Machine.lengthState 3 1000000).val = 4 := by decide +kernel
example : (allChars (fun c : Char => isXMLChar c)).stringTest id "😀α" = true := by decide +kernel
example : (allChars (fun c : Char => isXMLChar c)).stringTest id "\x00" = false := by decide +kernel
example : StringRefinement.Length.stringPoints
    [.str "a" none,.str "a" none,.str "a" (some "en"),.uri "a"] = ["a"] := by decide +kernel

end ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.Tests
