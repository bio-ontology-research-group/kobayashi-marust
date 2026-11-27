import ContextCalculus.SRIQD.Procedure
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Basic

/-! Share exact data cardinalities and the valid-type set once per decision.
No count is capped, no type is removed, and no enumeration limit is imposed. -/
namespace ContextCalculus.SRIQD.Proc

/-- Every data value type, enumerated without noncomputable finset-to-list choice. -/
def cardTypes (q : Nat) : List (Finset (Fin q)) :=
  (List.finRange q).sublists.map List.toFinset

theorem mem_cardTypes {q : Nat} (t : Finset (Fin q)) : t ∈ cardTypes q := by
  unfold cardTypes
  refine List.mem_map.2 ⟨(List.finRange q).filter (fun a => a ∈ t), ?_, ?_⟩
  · exact List.mem_sublists.2 List.filter_sublist
  · ext a
    simp

/-- A materialized value, deliberately not a function-valued recursive cache. -/
structure CardTable (q : Nat) where
  entries : List (Finset (Fin q) × Option Nat)

def CardTable.read {q : Nat} (table : CardTable q) (t : Finset (Fin q)) : Option Nat :=
  (table.entries.lookup t).getD (some 0)

def makeCardTable {q : Nat} (card : Finset (Fin q) → Option Nat) : CardTable q :=
  ⟨(cardTypes q).map fun t => (t, card t)⟩

@[simp] theorem makeCardTable_read {q : Nat} (card : Finset (Fin q) → Option Nat) :
    (makeCardTable card).read = card := by
  funext t
  simp only [CardTable.read, makeCardTable, List.lookup_graph card (mem_cardTypes t), Option.getD_some]

/-- The arrays/lists needed by the per-record predicate are evaluated before it.
The table has 2^q entries; the original procedure already enumerates all q-atom
types. This implementation preserves the unrestricted exact cardinalities. -/
def aliveDShared {n m p q : Nat}
    (O : Ontology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) : Finset (SRIQ.Proc.QRec n m) :=
  let table := makeCardTable card
  let good := okTypes O table.read
  let initial := (SRIQ.Proc.init (objPart O)).filter fun r => r.1 ∈ good
  SRIQ.Proc.eliminate (objPart O) initial

theorem aliveDShared_correct {n m p q : Nat}
    (O : Ontology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) : aliveDShared O card = aliveD O card := by
  simp only [aliveDShared, makeCardTable_read, aliveD, initD]

@[csimp] theorem aliveD_eq_shared : @aliveD = @aliveDShared := by
  funext n m p q O card
  exact (aliveDShared_correct O card).symm

end ContextCalculus.SRIQD.Proc

#print axioms ContextCalculus.SRIQD.Proc.makeCardTable_read
#print axioms ContextCalculus.SRIQD.Proc.aliveDShared_correct
#print axioms ContextCalculus.SRIQD.Proc.aliveD_eq_shared
