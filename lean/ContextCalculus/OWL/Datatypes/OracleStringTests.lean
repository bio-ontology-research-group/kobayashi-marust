import ContextCalculus.OWL.Datatypes.OracleTests
import ContextCalculus.OWL.Datatypes.StringRefinementTests

/-! Production-oracle regressions: new kinds, incompatible memberships, and
literal points. Importing OracleTests also checks the prior numeric, float,
date-time, free-datatype, and literal cardinalities with the refined cells. -/

namespace ContextCalculus.OWL.Datatypes.OracleStringTests

open ContextCalculus.OWL OracleTests

def strings : Fin 6 → DataRange := ![
  .datatype (xs "normalizedString"), .datatype (xs "token"), .datatype (xs "NMTOKEN"),
  .datatype (xs "Name"), .datatype (xs "NCName"), .datatype (xs "language")]

#guard owlCheck strings
-- The exact seven realizable membership profiles all have infinite size.
#guard owlCard strings ∅ = none
#guard owlCard strings {0} = none
#guard owlCard strings {0, 1} = none
#guard owlCard strings {0, 1, 2} = none
#guard owlCard strings {0, 1, 2, 3} = none
#guard owlCard strings {0, 1, 2, 3, 4} = none
#guard owlCard strings {0, 1, 2, 3, 4, 5} = none
-- Impossible signatures have no values.
#guard owlCard strings {1} = some 0
#guard owlCard strings {0, 1, 2, 4} = some 0
#guard owlCard strings {5} = some 0

def contradiction : Fin 1 → DataRange := ![
  .and [.datatype (xs "NCName"), .not (.datatype (xs "Name"))]]
#guard owlCheck contradiction
#guard owlCard contradiction {0} = some 0

def tokenPoint : Fin 2 → DataRange := ![
  .datatype (xs "token"), .oneOf [L "a" "string"]]
#guard owlCheck tokenPoint
#guard owlCard tokenPoint {0, 1} = some 1
#guard owlCard tokenPoint {0} = none
#guard owlCard tokenPoint {1} = some 0

def refinedLiteralPoints : Fin 2 → DataRange := ![
  .datatype (xs "NCName"), .oneOf [L "a" "string", L "a:b" "string", L "1" "string"]]
#guard owlCheck refinedLiteralPoints
#guard owlCard refinedLiteralPoints {0, 1} = some 1
#guard owlCard refinedLiteralPoints {1} = some 2
#guard owlCard refinedLiteralPoints {0} = none

-- Empty facet lists mean membership, whereas a length facet stays outside scope.
#guard drSupported (.restriction (xs "Name") [])
#guard !drSupported (.restriction (xs "token") [(xs "maxLength", L "3" "integer")])

end ContextCalculus.OWL.Datatypes.OracleStringTests
