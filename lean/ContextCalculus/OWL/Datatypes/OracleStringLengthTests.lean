import ContextCalculus.OWL.Datatypes.OracleStringTests

/-! Production length-facet controls; prior supported-input tests are imported. -/

namespace ContextCalculus.OWL.Datatypes.OracleStringLengthTests

open ContextCalculus.OWL OracleTests

def atLength (kind : String) (n : Nat) : DataRange :=
  .restriction (xs kind) [(xs "length", L (toString n) "integer")]

def sized (kind : String) (n : Nat) : Fin 1 → DataRange := ![atLength kind n]

#guard owlCheck (sized "string" 0)
#guard owlCard (sized "string" 0) {0} = some 1
#guard owlCard (sized "token" 0) {0} = some 1
#guard owlCard (sized "Name" 0) {0} = some 0
#guard owlCard (sized "language" 0) {0} = some 0
#guard owlCard (sized "string" 1) {0} = some 1112033
#guard owlCard (sized "normalizedString" 1) {0} = some 1112030
#guard owlCard (sized "token" 1) {0} = some 1112029
#guard owlCard (sized "NMTOKEN" 1) {0} = some 971633
#guard owlCard (sized "Name" 1) {0} = some 971506
#guard owlCard (sized "NCName" 1) {0} = some 971505
#guard owlCard (sized "language" 1) {0} = some 52
#guard owlCard (sized "language" 3) {0} = some (52 ^ 3 + 52 * 62)

def minOnly : Fin 1 → DataRange := ![
  .restriction (xs "NCName") [(xs "minLength", L "3" "integer")]]
#guard owlCheck minOnly
#guard owlCard minOnly {0} = none

def range12 : Fin 1 → DataRange := ![
  .restriction (xs "language") [(xs "minLength", L "1" "integer"),
    (xs "maxLength", L "2" "integer")]]
#guard owlCard range12 {0} = some (52 + 52 ^ 2)

def impossible : Fin 1 → DataRange := ![
  .restriction (xs "token") [(xs "minLength", L "2" "integer"),
    (xs "maxLength", L "1" "integer")]]
#guard owlCheck impossible
#guard owlCard impossible {0} = some 0

def points : Fin 2 → DataRange := ![atLength "language" 1,
  .oneOf [L "A" "string", L "A" "token", L "B" "string", L "a-a" "string"]]
#guard owlCard points {0} = some 50
#guard owlCard points {0, 1} = some 2
#guard owlCard points {1} = some 1

def unicodePoints : Fin 2 → DataRange := ![atLength "NCName" 1,
  .oneOf [L "α" "string", L "𐀀" "string", L ":" "string"]]
#guard owlCard unicodePoints {0, 1} = some 2
#guard owlCard unicodePoints {0} = some 971503

def negative : Fin 1 → DataRange := ![
  .restriction (xs "token") [(xs "length", L "-1" "integer")]]
def fractional : Fin 1 → DataRange := ![
  .restriction (xs "token") [(xs "length", L "1.5" "decimal")]]
#guard owlCheck negative
#guard owlCard negative {0} = some 0
#guard owlCheck fractional
#guard owlCard fractional {0} = some 0

-- Unsupported predicates still decline, including mixed recognized/unknown facets.
#guard !drSupported (.restriction (xs "token") [(xs "pattern", L "a" "string")])
#guard !drSupported (.restriction (xs "token") [(xs "length", L "1" "integer"),
  (xs "pattern", L "a" "string")])
#guard !drSupported (.restriction (xs "anyURI") [(xs "length", L "1" "integer")])
#guard !drSupported (.restriction (xs "hexBinary") [(xs "length", L "1" "integer")])

end ContextCalculus.OWL.Datatypes.OracleStringLengthTests

#print axioms ContextCalculus.OWL.Datatypes.length_bound_lt
#print axioms ContextCalculus.OWL.Datatypes.lengthCellEval_correct
#print axioms ContextCalculus.OWL.Datatypes.restCell_strR_iff
#print axioms ContextCalculus.OWL.Datatypes.facet_string_length
#print axioms ContextCalculus.OWL.Datatypes.cellSpec
#print axioms ContextCalculus.OWL.Datatypes.evalCell_correct
#print axioms ContextCalculus.OWL.Datatypes.ext_iff_drEval
#print axioms ContextCalculus.OWL.Datatypes.oracleSpec_owl
