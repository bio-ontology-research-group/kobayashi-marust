import ContextCalculus.SROIQ.LeftLinearRoleCompiler
import ContextCalculus.SROIQ.StrongRoleScope

/-! Actual computed admission and finite-machine controls. The compiler is
exercised on the six-role/four-inclusion omission, inverse words, unary cycles,
and a reflexive recursive component. Exactness is imported for all words. -/
namespace ContextCalculus.SROIQ.LeftLinear.Tests
open SRI (RoleT)
open SRIQ (Ontology)
open Proc (RT)
open RegularLanguageObstacle (a b c d p q)
open StrongRoleScope (ontology)

def accepted {n m : Nat} (O : Ontology (Fin n) (Fin m)) (R : RT m) (w : List (RT m)) : Bool :=
  (compiled O).final R (((compiled O).dfa R).eval w)

theorem omitted_admitted : admittedB ontology = true := by decide +kernel

theorem omitted_exact (R : RT 6) (w : List (RT 6)) :
    w ∈ ((compiled ontology).dfa R).accepts ↔ Gen ontology w R :=
  compiled_exact omitted_admitted R w

#guard !StrongRoleCompiler.admittedB ontology
#guard admittedB ontology
#guard (states 6).length == 7
#guard ((family ontology).compile.states).length == 128
#guard accepted ontology a [a]
#guard accepted ontology a [p]
#guard accepted ontology a [b,c]
#guard accepted ontology a [q,c,d,c]
#guard accepted ontology a [a,d,c,d,c,d,c]
#guard !accepted ontology a []
#guard !accepted ontology a [a,c,d]
#guard !accepted ontology a [b]
#guard accepted ontology a.flip [c.flip,d.flip,a.flip]
#guard !accepted ontology a.flip [a.flip,d.flip,c.flip]
#guard !accepted ontology a [a.flip]
#guard accepted ontology b [a,d]
#guard accepted ontology p [b,c]
#guard !accepted ontology p [a]
#guard accepted ontology q [a,d]
#guard accepted ontology c [c]
#guard !accepted ontology c [c,c]

-- Exercise the actual generic chain encoder with a universal restriction.
def withUniversal : Ontology (Fin 1) (Fin 6) := ontology ++ [.allRight 0 a 0]
#guard admittedB withUniversal
#guard (FiniteAutomaton.encode withUniversal (compiled withUniversal)).length == 1604

def reflexive : Ontology (Fin 1) (Fin 2) :=
  [.chain [] (.pos 0),.chain [.pos 0,.pos 1] (.pos 0)]
theorem reflexive_admitted : admittedB reflexive = true := by decide +kernel
#guard accepted reflexive (.pos 0) []
#guard accepted reflexive (.pos 0) [.pos 1,.pos 1]
#guard accepted reflexive (.inv 0) [.inv 1,.inv 0]
#guard !accepted reflexive (.pos 1) []

def aliases : Ontology (Fin 1) (Fin 2) :=
  [.chain [.pos 0] (.pos 1),.chain [.pos 1] (.pos 0)]
theorem aliases_admitted : admittedB aliases = true := by decide +kernel
#guard accepted aliases (.pos 0) [.pos 1]
#guard accepted aliases (.inv 1) [.inv 0]
#guard !accepted aliases (.pos 0) []

-- The new domain neither silently admits arbitrary nonlinear grammars nor
-- replaces the existing compiler for transitivity or other admitted fragments.
#guard !(admittedB ([.chain [.pos 0,.pos 0] (.pos 0)] : Ontology (Fin 1) (Fin 1)))
#guard !(admittedB ([.chain [.inv 0] (.pos 0)] : Ontology (Fin 1) (Fin 1)))
#guard !(admittedB ([.chain [.pos 0,.pos 1,.pos 1] (.pos 0)] : Ontology (Fin 1) (Fin 2)))

end ContextCalculus.SROIQ.LeftLinear.Tests
#print axioms ContextCalculus.SROIQ.LeftLinear.Tests.omitted_admitted
#print axioms ContextCalculus.SROIQ.LeftLinear.Tests.omitted_exact
#print axioms ContextCalculus.SROIQ.LeftLinear.Tests.reflexive_admitted
#print axioms ContextCalculus.SROIQ.LeftLinear.Tests.aliases_admitted
