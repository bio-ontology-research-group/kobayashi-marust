import ContextCalculus.OWL.Datatypes.FiniteDFAWeighted

/-! Materialized finite-machine transitions. The table is built once outside
per-state closures; lookup equality covers every listed alphabet class. -/
namespace ContextCalculus.OWL.Datatypes.FiniteTransitionTable
variable {C : Type} [DecidableEq C] {m : Nat}

def tabulate (alphabet : List C) (step : Fin m → C → Fin m) : Array (List (Fin m)) :=
  Array.ofFn fun i => alphabet.map (step i)

def lookup (alphabet : List C) (table : Array (List (Fin m))) (fallback : Fin m)
    (i : Fin m) (c : C) : Fin m :=
  ((table[i.val]?).bind fun row => row[alphabet.idxOf c]?).getD fallback

theorem lookup_tabulate (alphabet : List C) (complete : ∀ c, c ∈ alphabet)
    (step : Fin m → C → Fin m) (fallback : Fin m) (i : Fin m) (c : C) :
    lookup alphabet (tabulate alphabet step) fallback i c = step i c := by
  simp [lookup,tabulate,Array.getElem?_ofFn,List.getElem?_map,List.getElem?_idxOf (complete c)]

def accept (table : Array Bool) (i : Fin m) : Bool := table[i.val]?.getD false

theorem accept_tabulate (f : Fin m → Bool) (i : Fin m) : accept (Array.ofFn f) i = f i := by
  simp [accept,Array.getElem?_ofFn]

end ContextCalculus.OWL.Datatypes.FiniteTransitionTable
#print axioms ContextCalculus.OWL.Datatypes.FiniteTransitionTable.lookup_tabulate
#print axioms ContextCalculus.OWL.Datatypes.FiniteTransitionTable.accept_tabulate
