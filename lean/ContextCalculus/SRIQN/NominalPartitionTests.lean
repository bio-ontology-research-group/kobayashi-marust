import ContextCalculus.SRIQN.NominalPartition
import ContextCalculus.SRIQN.SupportedConceptsTests

namespace ContextCalculus.SRIQN.Proc.Tests
example : NominalPartition ({0,1} : Finset (Fin 3)) {0,1}
    (Fin.cons {0} (Fin.cons {1} Fin.elim0)) := by
  unfold NominalPartition ExistsUnique
  decide +kernel

example : ¬ NominalPartition ({0,1} : Finset (Fin 3)) {0,1}
    (Fin.cons {0} (Fin.cons {0,1} Fin.elim0)) := by
  unfold NominalPartition ExistsUnique
  decide +kernel

example : ¬ NominalPartition ({0,1} : Finset (Fin 3)) {0,1}
    (Fin.cons {0} (Fin.cons ∅ Fin.elim0)) := by
  unfold NominalPartition ExistsUnique
  decide +kernel

-- An already assigned nominal may not reappear in the remaining tail.
example : ¬ NominalPartition ({0,1} : Finset (Fin 3)) {1}
    (Fin.cons {0,1} Fin.elim0) := by
  unfold NominalPartition ExistsUnique
  decide +kernel

-- A nonnominal concept is unrestricted by the ownership invariant.
example : NominalPartition ({0,1} : Finset (Fin 3)) {1}
    (Fin.cons {1,2} Fin.elim0) := by
  unfold NominalPartition ExistsUnique
  decide +kernel
end ContextCalculus.SRIQN.Proc.Tests
