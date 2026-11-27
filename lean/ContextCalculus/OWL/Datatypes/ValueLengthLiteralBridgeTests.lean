import ContextCalculus.OWL.Datatypes.ValueLengthLiteralBridge

namespace ContextCalculus.OWL.Datatypes.ValueLength.Tests

theorem uri_identity_and_scalar_length :
    litVal (typedLiteral " a\t b " "anyURI") = some (.uri " a\t b ") ∧
    litVal (typedLiteral "%41" "anyURI") = some (.uri "%41") ∧
    litVal (typedLiteral "../x" "anyURI") = some (.uri "../x") ∧
    valueLength (.uri "😀" : ValOf ℚ) = some 1 ∧
    valueLength (.uri "%41" : ValOf ℚ) = some 3 ∧
    litVal (typedLiteral "\x00" "anyURI") = none := by decide +kernel

theorem binary_decoding_before_length :
    litVal (typedLiteral "0a" "hexBinary") = some (.hex [10]) ∧
    litVal (typedLiteral "0A" "hexBinary") = some (.hex [10]) ∧
    litVal (typedLiteral "AQ==" "base64Binary") = some (.b64 [1]) ∧
    litVal (typedLiteral "A Q = =" "base64Binary") = some (.b64 [1]) ∧
    litVal (typedLiteral "AR==" "base64Binary") = none ∧
    valueLength (.hex [10] : ValOf ℚ) = some 1 ∧
    valueLength (.b64 [1] : ValOf ℚ) = some 1 := by decide +kernel

theorem interpreted_exclusions_are_distinct :
    binaryFixedSize true ([typedLiteral "0a" "hexBinary",typedLiteral "0A" "hexBinary",
      typedLiteral "Cg==" "base64Binary"].filterMap litVal) 1 = 255 ∧
    binaryFixedSize false ([typedLiteral "AQ==" "base64Binary",typedLiteral "A Q = =" "base64Binary",
      typedLiteral "AR==" "base64Binary",typedLiteral "01" "hexBinary"].filterMap litVal) 1 = 255 ∧
    uriFixedSize ([typedLiteral "😀" "anyURI",typedLiteral "😀" "anyURI",
      typedLiteral "😀" "string",typedLiteral "\x00" "anyURI"].filterMap litVal) 1 = 1112032 := by
  decide +kernel

-- No newly accepted facet kind follows merely from having a string component.
example : valueLengthKind .plainLiteral = false ∧ valueLengthKind .xmlLiteral = false ∧
    valueLengthKind (.integer none none) = false := by decide +kernel

end ContextCalculus.OWL.Datatypes.ValueLength.Tests
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.uri_identity_and_scalar_length
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.binary_decoding_before_length
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.Tests.interpreted_exclusions_are_distinct
