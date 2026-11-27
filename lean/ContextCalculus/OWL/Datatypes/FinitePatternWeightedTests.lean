import ContextCalculus.OWL.Datatypes.FinitePatternCountAPI

namespace ContextCalculus.OWL.Datatypes.XSDPattern.Tests
example : weights ({'\n','\r','α'} : Finset Char) (some none) = 1112030 := by decide +kernel
example : weights ({'\n','\r','α'} : Finset Char) none = 31 := by decide +kernel
example : weights ({'\x00','\n','\r'} : Finset Char) none = 30 := by decide +kernel
example : parse "a*" = none := by decide +kernel
example : parse "[α-ω]" = none := by decide +kernel
example : classify ({'\n','\r'} : Finset Char) '😀' = some none := by decide +kernel
example : classify ({'\n','\r'} : Finset Char) '\x00' = none := by decide +kernel

-- The shared window also preserves the infinite/empty/zero-weight cases.
example : FiniteDFA.weightedSizeWindow (fun (_ : Fin 1) (_ : Unit) => 0)
    (fun _ => true) 0 (fun _ => 1) = none := by decide +kernel
example : FiniteDFA.weightedSizeWindow (fun (_ : Fin 1) (_ : Unit) => 0)
    (fun _ => false) 0 (fun _ => 1) = some 0 := by decide +kernel
example : FiniteDFA.weightedSizeWindow (fun (_ : Fin 1) (_ : Unit) => 0)
    (fun _ => true) 0 (fun _ => 0) = some 1 := by decide +kernel

end ContextCalculus.OWL.Datatypes.XSDPattern.Tests
