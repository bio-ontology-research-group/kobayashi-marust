import ContextCalculus.OWL.Datatypes.ValueLengthCells

/-! Concrete controls use power formulas and small interpreted point lists;
the reference enumeration of byte sequences is never evaluated. -/

namespace ContextCalculus.OWL.Datatypes.ValueLength.Tests

theorem empty_binary_counts : binaryFixedSize true [] 0 = 1 ∧
    binaryFixedSize false [] 0 = 1 := by decide +kernel

theorem one_octet_counts : binaryFixedSize true [] 1 = 256 ∧
    binaryFixedSize false [] 1 = 256 ∧ binaryFixedSize true [] 2 = 65536 := by decide +kernel

def binaryPointsControl : List (ValOf ℚ) :=
  [.hex [0], .hex [0], .hex [1], .b64 [0], .b64 [1, 2], .hex [], .num 0]

theorem binary_disjoint_dedup :
    binaryFixedSize true binaryPointsControl 1 = 254 ∧
    binaryFixedSize false binaryPointsControl 1 = 255 ∧
    binaryFixedSize true binaryPointsControl 0 = 0 ∧
    binaryFixedSize false binaryPointsControl 0 = 1 := by decide +kernel

theorem uri_unicode_points :
    uriFixedSize [.uri "α", .uri "α", .uri "𐀀", .str "a" none,
      .uri "ab", .uri "\u0000"] 1 = 1112031 := by decide +kernel

theorem uri_empty_points : uriFixedSize [.uri "", .uri "", .str "" none] 0 = 0 ∧
    uriFixedSize [] 0 = 1 := by decide +kernel

def literal (text datatype : String) : Literal :=
  { lexical := text, datatype := Parse.xsdNs ++ datatype, lang := none }

theorem decoded_binary_literals :
    litVal (literal "0a" "hexBinary") = some (.hex [10]) ∧
    litVal (literal "0A" "hexBinary") = some (.hex [10]) ∧
    litVal (literal "AQ==" "base64Binary") = some (.b64 [1]) := by decide +kernel

theorem decoded_literal_dedup :
    binaryFixedSize true
      ([literal "0a" "hexBinary", literal "0A" "hexBinary"].filterMap litVal) 1 = 255 := by
  decide +kernel

theorem finite_removal_tail (points : List Val) :
    {v : Val | ∃ bs, v = binaryVal true bs ∧ 100 ≤ bs.length ∧ v ∉ points}.encard = ⊤ :=
  binary_tail_encard true 100 {v | v ∈ points} (List.finite_toSet points)

end ContextCalculus.OWL.Datatypes.ValueLength.Tests

#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.binary_disjoint_dedup
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.uri_unicode_points
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.decoded_literal_dedup
