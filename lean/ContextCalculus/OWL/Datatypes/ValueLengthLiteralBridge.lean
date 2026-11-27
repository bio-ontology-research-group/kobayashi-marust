import ContextCalculus.OWL.Datatypes.ValueLengthCells
import ContextCalculus.OWL.Datatypes.ValueLengthSemantics

/-! Length counts exclude parsed values, never lexical spellings. URI lexical
mapping is identity at the current map; binary lexical forms are decoded first. -/
namespace ContextCalculus.OWL.Datatypes.ValueLength

def typedLiteral (text datatype : String) : Literal :=
  { lexical := text, datatype := Parse.xsdNs ++ datatype, lang := none }

/-- URI literals preserve every admitted XML character, including whitespace. -/
theorem uri_literal_value (text : String) :
    litVal (typedLiteral text "anyURI") =
      if xmlString text then some (.uri text) else none := by
  have hk : kindOf (Parse.xsdNs ++ "anyURI") = some .anyURI := by decide +kernel
  simp only [litVal,typedLiteral,hk]
  rfl

/-- Binary lexical length does not enter the interpreted value. -/
theorem hex_literal_value (text : String) :
    litVal (typedLiteral text "hexBinary") = (parseHex text.toList).map ValOf.hex := by
  have hk : kindOf (Parse.xsdNs ++ "hexBinary") = some .hexBinary := by decide +kernel
  simp only [litVal,typedLiteral,hk]
  rfl

theorem base64_literal_value (text : String) :
    litVal (typedLiteral text "base64Binary") = (parseB64 text.toList).map ValOf.b64 := by
  have hk : kindOf (Parse.xsdNs ++ "base64Binary") = some .base64Binary := by decide +kernel
  simp only [litVal,typedLiteral,hk]
  rfl

theorem parsed_point_iff (literals : List Literal) (v : Val) :
    (∃ point ∈ literals.filterMap litVal, toVal point = v) ↔
      ∃ literal ∈ literals, (litVal literal).map toVal = some v := by
  constructor
  · rintro ⟨point,hp,hv⟩
    obtain ⟨literal,hl,hp⟩ := List.mem_filterMap.1 hp
    exact ⟨literal,hl,by simp [hp,hv]⟩
  · rintro ⟨literal,hl,hv⟩
    cases hp : litVal literal with
    | none => simp [hp] at hv
    | some point =>
      exact ⟨point,List.mem_filterMap.2 ⟨literal,hl,hp⟩,by simpa [hp] using hv⟩

theorem binary_literal_exclusion (hex : Bool) (literals : List Literal) (bs : List UInt8) :
    bs ∈ binaryPoints hex (literals.filterMap litVal) ↔
      ∃ literal ∈ literals, (litVal literal).map toVal = some (binaryVal hex bs) := by
  rw [mem_binaryPoints,parsed_point_iff]

theorem uri_literal_exclusion (literals : List Literal) (s : String) :
    s ∈ uriPoints (literals.filterMap litVal) ↔
      ∃ literal ∈ literals, (litVal literal).map toVal = some (.uri s) := by
  rw [mem_uriPoints,parsed_point_iff]

/-- Distinct lexical forms of the same decoded value remove only one binary point. -/
theorem binary_literal_fixed_encard (hex : Bool) (literals : List Literal) (n : Nat) :
    {v : Val | ∃ bs, v = binaryVal hex bs ∧ bs.length = n ∧
      ¬ ∃ literal ∈ literals, (litVal literal).map toVal = some v}.encard =
      (binaryFixedSize hex (literals.filterMap litVal) n : ENat) := by
  simpa only [parsed_point_iff] using binary_fixed_encard hex (literals.filterMap litVal) n

theorem uri_literal_fixed_encard (literals : List Literal) (n : Nat) :
    {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧ s.length = n ∧
      ¬ ∃ literal ∈ literals, (litVal literal).map toVal = some v}.encard =
      (uriFixedSize (literals.filterMap litVal) n : ENat) := by
  simpa only [parsed_point_iff] using uri_fixed_encard (literals.filterMap litVal) n

/-- No string literal or binary of the other kind aliases a URI. -/
theorem constructors_disjoint (s : String) (bs : List UInt8) :
    (.uri s : Val) ≠ .str s none ∧ (.uri s : Val) ≠ .hex bs ∧
      (.hex bs : Val) ≠ .b64 bs := by simp

end ContextCalculus.OWL.Datatypes.ValueLength
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.uri_literal_value
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.binary_literal_fixed_encard
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.uri_literal_fixed_encard
