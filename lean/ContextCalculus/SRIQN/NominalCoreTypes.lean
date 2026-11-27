import ContextCalculus.SRIQN.PrunedTypes

/-! In the proved C2a small-core construction, every core element carries a
nominal when the nominal list is nonempty. This GCI constrains only candidate
core-type generation; it is never added to the source ontology. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQ (Closed)
variable {n m : Nat}

def nominalCoreB (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n)) : SRIQ.Ontology (Fin n) (Fin m) :=
  if N.isEmpty then B else .gci [] N :: B

theorem closed_nominalCoreB (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (t : Finset (Fin n)) : Closed (nominalCoreB B N) t ↔
      Closed B t ∧ (N = [] ∨ ∃ a ∈ N, a ∈ t) := by
  by_cases hN : N = []
  · simp [nominalCoreB,hN]
  · have he : N.isEmpty = false := by simp [List.isEmpty_iff,hN]
    simp only [nominalCoreB,he,Bool.false_eq_true,if_false,hN,false_or]
    constructor
    · intro h
      have hc := SRIQ.closed_iff.1 h
      exact ⟨SRIQ.closed_iff.2 (fun body head hm hb => hc body head (List.mem_cons_of_mem _ hm) hb),
        hc [] N (by simp) (by simp)⟩
    · rintro ⟨hc,hn⟩
      apply SRIQ.closed_iff.2
      intro body head hm hb
      rcases List.mem_cons.1 hm with heq | hm
      · cases heq; exact hn
      · exact SRIQ.closed_iff.1 hc body head hm hb

def funsNominalClosedAny (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (k : Nat) (accept : (Fin k → Finset (Fin n)) → Bool) : Bool :=
  funsClosedAny (nominalCoreB B N) k accept

theorem funsNominalClosedAny_iff (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (k : Nat) (accept : (Fin k → Finset (Fin n)) → Bool) :
    funsNominalClosedAny B N k accept = true ↔
      ∃ ty, (∀ c, Closed B (ty c) ∧ (N = [] ∨ ∃ a ∈ N, a ∈ ty c)) ∧ accept ty = true := by
  simp only [funsNominalClosedAny,funsClosedAny_eq,funsAny_true_iff,mem_closedTypes,closed_nominalCoreB]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.closed_nominalCoreB
#print axioms ContextCalculus.SRIQN.Proc.funsNominalClosedAny_iff
