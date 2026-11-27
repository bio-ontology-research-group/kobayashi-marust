import ContextCalculus.SRIQD.SharedDataProcedure
import ContextCalculus.SRIQD.ABoxProcedure

/-! Materialize the exact oracle once before the knowledge-base data reduction. -/
namespace ContextCalculus.SRIQD.Proc

variable {n m p q k : Nat}

def consistentKBDShared (O : Ontology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (A : ABox (Fin n) (Fin m) (Fin p) (Fin q) (Fin k))
    (hint : Option (SRIQ.Proc.Hint (n + k) m k)) : Bool :=
  let table := makeCardTable card
  SRIQ.Proc.consistentKB (reduceQ (encO O A) table.read) (encA A) hint

theorem consistentKBDShared_correct (O : Ontology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (A : ABox (Fin n) (Fin m) (Fin p) (Fin q) (Fin k))
    (hint : Option (SRIQ.Proc.Hint (n + k) m k)) :
    consistentKBDShared O card A hint = consistentKBD O card A hint := by
  simp only [consistentKBDShared, makeCardTable_read, consistentKBD]

@[csimp] theorem consistentKBD_eq_shared : @consistentKBD = @consistentKBDShared := by
  funext n m p q k O card A hint
  exact (consistentKBDShared_correct O card A hint).symm

end ContextCalculus.SRIQD.Proc

#print axioms ContextCalculus.SRIQD.Proc.consistentKBDShared_correct
#print axioms ContextCalculus.SRIQD.Proc.consistentKBD_eq_shared
