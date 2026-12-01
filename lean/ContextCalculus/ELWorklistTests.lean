import ContextCalculus.ELWorklist
import ContextCalculus.ELAcyclicNF1
import ContextCalculus.ELFlatDirect
import ContextCalculus.ELKMClausify
import ContextCalculus.ELSparseHorn

/-!
# Executable checks of the ELC worklist and the acyclic NF1 fast path

Small inputs, compared against the reference saturation
(`ELReference.referenceBit`) and against hand-computed rows. These are
evaluation checks (`#guard`), not part of any claimed proof.

Concept `0` is `top`, `1` is `bottom`.
-/

namespace ContextCalculus.ELWorklistTests

open ContextCalculus.ELCompletion
open ContextCalculus.ELWorklist

/-- `A=2 ⊑ ∃r.B`, `∃r.B ⊑ C=4`, `r ⊑ s`, `∃s.B ⊑ D=7`, `E=8 ⊑ ∃r.F`, `F ⊑ ⊥`,
`r ∘ r ⊑ t`, `∃t.B ⊑ G=10`, `B=3 ⊑ ∃r.B`, reflexive `u`, `∃u.A ⊑ H=11`. -/
def O₁ : ELWorklist.Ontology :=
  [.nf3 2 5 3, .nf4 5 3 4, .nf6 5 6, .nf4 6 3 7, .nf3 8 5 9, .nf5 9,
   .nf7 5 5 12, .nf4 12 3 10, .nf3 3 5 3, .reflexive 13, .nf4 13 2 11]

def named₁ : List Nat := [2, 3, 4, 7, 8, 9, 10, 11]

/-- The worklist bit as read by a consumer. -/
def bit (named : List Nat) (O : ELWorklist.Ontology) (c d : Nat) : Bool :=
  readSub (inconsistent 0 1 named O) 0 1 (row 0 (classify 0 1 named O).facts c) c d

#guard (row 0 (classify 0 1 named₁ O₁).facts 2).toArray.qsort (· < ·) == #[4, 7, 10, 11]
#guard (row 0 (classify 0 1 named₁ O₁).facts 8) == [1]
#guard inconsistent 0 1 named₁ O₁ == false

-- agreement with the reference saturation on every requested pair
#guard named₁.all fun c => named₁.all fun d =>
  bit named₁ O₁ c d == ELReference.referenceBit 0 1 named₁ O₁ c d

/-- `⊤ ⊑ A`, `A ⊓ B ⊑ ⊥`, `⊤ ⊑ B`: inconsistent. -/
def O₂ : ELWorklist.Ontology := [.nf1 0 2, .nf2 2 3 1, .nf1 0 3]

#guard inconsistent 0 1 [2, 3] O₂ == true
#guard bit [2, 3] O₂ 2 3 == true

-- the acyclic NF1 fast path
#guard ((ELAcyclicNF1.acyclicNF1 0 [2, 3, 4, 5] [(2, 3), (3, 4), (2, 2), (4, 0), (5, 3)]).map
  fun r => [r 2, r 3, r 4, r 5]) == some [[3, 4], [4], [], [3, 4]]
#guard (ELAcyclicNF1.acyclicNF1 0 [2, 3] [(2, 3), (3, 2)]).isNone

end ContextCalculus.ELWorklistTests

namespace ContextCalculus.ELFlatDirectTests
open ContextCalculus.OWL ContextCalculus.ELFlatDirect

/-- `A ⊑ B ⊑ C ⊑ A`, `D ⊑ C`, `D ⊑ ∃r.E`, `Disjoint(E, A)`, transitive `r`. -/
def O : Ontology := ⟨[.subClassOf (.cls "A") (.cls "B"), .subClassOf (.cls "B") (.cls "C"),
  .subClassOf (.cls "C") (.cls "A"), .subClassOf (.cls "D") (.cls "C"),
  .subClassOf (.cls "D") (.some (.named "r") (.cls "E")), .disjointClasses [.cls "E", .cls "A"],
  .transitive (.named "r")]⟩

#guard ((flatDirect O).map fun r => ((r.2 "D").toArray.qsort (· < ·), (r.2 "A").toArray.qsort (· < ·)))
  == some (#["A", "B", "C"], #["B", "C"])
-- a disjoint pair with a common descendant declines
#guard (flatDirect ⟨O.axioms ++ [.subClassOf (.cls "E") (.cls "B")]⟩).isNone

end ContextCalculus.ELFlatDirectTests

namespace ContextCalculus.ELKMClausifyTests
open ContextCalculus ContextCalculus.OWL ContextCalculus.ELKMClausify ContextCalculus.ELAlgorithm

/-- A mixed EL ontology: nested existentials, intersections, `owl:Nothing`,
equivalence, disjointness, domain, a three-role chain, transitivity and a
reflexive role. -/
def O : Ontology := ⟨[
  .subClassOf (.cls "A") (.some (.named "r") (.and [.cls "B", .cls "C"])),
  .subClassOf (.some (.named "r") (.cls "B")) (.cls "D"),
  .subClassOf (.cls "E") (.some (.named "r") .nothing),
  .equivalentClasses [.cls "G", .and [.cls "A", .cls "D"]],
  .disjointClasses [.cls "H", .cls "D"],
  .subClassOf (.cls "J") (.cls "H"), .subClassOf (.cls "J") (.cls "A"),
  .domain (.named "s") (.cls "K"),
  .subObjectPropertyOf [.named "r", .named "s", .named "t"] (.named "s"),
  .transitive (.named "t"), .reflexive (.named "u"),
  .subClassOf (.some (.named "u") (.cls "A")) (.cls "L")]⟩

def req : List IRI := ["A", "B", "C", "D", "E", "G", "H", "J", "K", "L"]

def kmPairs : Option (List (IRI × IRI)) :=
  (kmClassify O req).map fun (K, R, _) =>
    req.flatMap fun a => (req.filter fun b => b != a &&
      clauseELBit (req.map fun a => K.U.idxOf (ELExpr.cls a)) R
        (K.U.idxOf (ELExpr.cls a)) (K.U.idxOf (ELExpr.cls b))).map fun b => (a, b)

def owlPairs : Option (List (IRI × IRI)) :=
  (owlELClassify O req).map fun (T, _) =>
    (List.range T.named.length).flatMap fun i =>
      ((List.range T.named.length).filter fun j => j != i && owlELBit T i j).map
        fun j => (T.named[i]!, T.named[j]!)

-- KM's clausification is accepted by the recognizer and agrees with the
-- direct OWL route.
#guard kmPairs.isSome
#guard kmPairs == owlPairs
#guard (kmPairs.getD []).contains ("A", "L") && (kmPairs.getD []).contains ("J", "E")

end ContextCalculus.ELKMClausifyTests

namespace ContextCalculus.ELSparseHornTests
open ContextCalculus.ELSparseHorn

/-- `A ⊑ B`, `A ⊑ C`, `B ⊓ C ⊑ D`, `A ⊑ ∃r.E`, `∃r.E ⊑ F`, transitive `t`,
`G ⊑ ∃t.H`, `H ⊑ ∃t.E`, `∃t.E ⊑ K` (A0 B1 C2 D3 E4 F5 G6 H7 K8; r0 t1). -/
def sh : SH :=
  { V := List.range 9, E := [(0, 1), (0, 2)], ex := [(0, 0, 4), (6, 1, 7), (7, 1, 4)],
    horn := [([1, 2], some 3)], exr := [(0, 4, 5), (1, 4, 8)], mixed := [], trans := [1] }

#guard ((sparseHorn sh).map fun r => ((r 0).toArray.qsort (· < ·), (r 6).toArray.qsort (· < ·)))
  == some (#[1, 2, 3, 5], #[8])
-- a disjointness clash declines
#guard (sparseHorn { sh with horn := sh.horn ++ [([3, 5], none)] }).isNone

end ContextCalculus.ELSparseHornTests
