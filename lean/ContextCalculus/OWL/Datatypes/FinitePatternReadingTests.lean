import ContextCalculus.OWL.Datatypes.FinitePatternCellRefinement

namespace ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.Tests

example : admitted "" = true := by decide +kernel
example : admitted "|a|" = true := by decide +kernel
example : admitted "α😀^$-" = true := by decide +kernel
example : admitted "\\n\\r\\t\\\\\\|\\.\\?\\*\\+\\(\\)\\{\\}\\-\\[\\]\\^" = true := by decide +kernel
example : admitted "a*" = false := by decide +kernel
example : admitted "(a)" = false := by decide +kernel
example : admitted "[a-z]" = false := by decide +kernel
example : admitted "\\p{L}" = false := by decide +kernel
example : admitted "\\q" = false := by decide +kernel
example : admitted "\\" = false := by decide +kernel
example : admitted "\x00" = false := by decide +kernel
example : parseMatch "a|" "" = some true := by decide +kernel
example : parseMatch "a|" "b" = some false := by decide +kernel
example : parseMatch "a" "ba" = some false := by decide +kernel
example : parseMatch "^a$" "^a$" = some true := by decide +kernel
example : parseMatch "." "\n" = some false := by decide +kernel
example : parseMatch "." "\r" = some false := by decide +kernel
example : parseMatch "." "\t" = some true := by decide +kernel
example : parseMatch "\\n" "\n" = some true := by decide +kernel
example : parseMatch "." "😀" = some true := by decide +kernel

example (fallback : String → String → Prop) (s : String) :
    reading fallback "a*" s ↔ fallback "a*" s :=
  reading_unsupported fallback (by decide +kernel) s

example : cellBounds [.strL .string [(0,1)]] none = [(1,2)] := by decide +kernel
example : cellBounds [] none = [(1,0)] := by decide +kernel
example : strRSize [] (fun _ : Fin 1 => "a*") (fun _ => false) 6 none = none := by
  apply strRSize_rejected
  exact ⟨0,by decide +kernel⟩
example : strRSize [] (fun _ : Fin 0 => "a") (fun _ => true) 6 (some 0) = none := by
  simp [strRSize,lengthCells,lengthLimit]

end ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.Tests
