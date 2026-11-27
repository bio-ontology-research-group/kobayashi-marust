import ContextCalculus.OWL.Datatypes.Oracle
import ContextCalculus.OWL.Datatypes.ValueLengthLiteralBridgeTests

namespace ContextCalculus.OWL.Datatypes

/-- The seven previously enabled string kinds keep their original atom semantics. -/
theorem string_length_atom_preserved {k : Kind} (hk : stringLengthKind k = true)
    (bs : List (Fin 3 × Nat)) (v : Val) :
    (BAtom.strL k bs).sem v ↔ kindSem k v ∧
      ∃ s, v = .str s none ∧ ∀ b ∈ bs, lengthRel b.1 s.length b.2 := by
  simp only [BAtom.sem]
  refine and_congr_right fun hv => ?_
  obtain ⟨s,rfl,-⟩ := stringLengthKind_shape hk hv
  simp [valueLength]

namespace OracleValueLengthTests
open ContextCalculus.OWL

def xs (s : String) : String := Parse.xsdNs ++ s
def lit := ValueLength.typedLiteral

def sized (k : String) (n : Nat) : Fin 1 → DataRange := ![
  .restriction (xs k) [(xs "length",lit (toString n) "integer")]]

#guard owlCheck (sized "anyURI" 1)
#guard owlCheck (sized "hexBinary" 1)
#guard owlCheck (sized "base64Binary" 1)
#guard owlCard (sized "anyURI" 0) {0} = some 1
#guard owlCard (sized "anyURI" 1) {0} = some 1112033
#guard owlCard (sized "hexBinary" 0) {0} = some 1
#guard owlCard (sized "hexBinary" 1) {0} = some 256
#guard owlCard (sized "base64Binary" 0) {0} = some 1
#guard owlCard (sized "base64Binary" 1) {0} = some 256

def hexPoints : Fin 2 → DataRange := ![sized "hexBinary" 1 0,
  .oneOf [lit "0a" "hexBinary",lit "0A" "hexBinary",lit "Cg==" "base64Binary"]]
#guard owlCard hexPoints {0} = some 255
#guard owlCard hexPoints {0,1} = some 1
#guard owlCard hexPoints {1} = some 1

def base64Points : Fin 2 → DataRange := ![sized "base64Binary" 1 0,
  .oneOf [lit "AQ==" "base64Binary",lit "A Q = =" "base64Binary",lit "01" "hexBinary"]]
#guard owlCard base64Points {0} = some 255
#guard owlCard base64Points {0,1} = some 1
#guard owlCard base64Points {1} = some 1

def uriPoints : Fin 2 → DataRange := ![sized "anyURI" 1 0,
  .oneOf [lit "😀" "anyURI",lit "😀" "anyURI",lit "😀" "string",lit "%41" "anyURI"]]
#guard owlCard uriPoints {0} = some 1112032
#guard owlCard uriPoints {0,1} = some 1
#guard owlCard uriPoints {1} = some 2

def minOnly (k : String) : Fin 1 → DataRange := ![
  .restriction (xs k) [(xs "minLength",lit "3" "integer")]]
#guard owlCard (minOnly "anyURI") {0} = none
#guard owlCard (minOnly "hexBinary") {0} = none
#guard owlCard (minOnly "base64Binary") {0} = none

def impossible (k : String) : Fin 1 → DataRange := ![
  .restriction (xs k) [(xs "minLength",lit "2" "integer"),(xs "maxLength",lit "1" "integer")]]
#guard owlCard (impossible "anyURI") {0} = some 0
#guard owlCard (impossible "hexBinary") {0} = some 0
#guard owlCard (impossible "base64Binary") {0} = some 0

#guard !drSupported (.restriction (xs "anyURI") [(xs "pattern",lit "a" "string")])
#guard !drSupported (.restriction (xs "anyURI") [(xs "length",lit "1" "integer"),(xs "pattern",lit "a" "string")])
#guard !drSupported (.restriction (Parse.rdfNs ++ "PlainLiteral") [(xs "length",lit "1" "integer")])

end OracleValueLengthTests
end ContextCalculus.OWL.Datatypes
#print axioms ContextCalculus.OWL.Datatypes.string_length_atom_preserved
#print axioms ContextCalculus.OWL.Datatypes.facet_value_length
#print axioms ContextCalculus.OWL.Datatypes.encard_uriRest
#print axioms ContextCalculus.OWL.Datatypes.encard_binaryRest
#print axioms ContextCalculus.OWL.Datatypes.cellSpec
#print axioms ContextCalculus.OWL.Datatypes.evalCell_correct
#print axioms ContextCalculus.OWL.Datatypes.ext_iff_drEval
#print axioms ContextCalculus.OWL.Datatypes.oracleSpec_owl
