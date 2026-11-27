import ContextCalculus.SRIQN.NominalFactClosure
import ContextCalculus.SRIQN.NominalFactAugment
import ContextCalculus.SRIQN.ModelGuidedLoopFree

/-! Add only proved facts at existing nominal names before complete search.
The prefix length is an optimization choice: every length preserves every
model, and stopping propagation never returns a reasoning answer. -/
namespace ContextCalculus.SRIQN.NominalFacts
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat} {D : Type}

def prepareWith (O : Ontology (Fin n) (Fin m)) (rounds : Nat) : Ontology (Fin n) (Fin m) :=
  let facts := closure O rounds
  if (noms O).any (fun a => decide (Fact.neg a a ∈ facts)) then
    O ++ [.base (.gci [] [])]
  else augmentFacts O ((candidates O).filter (fun f => decide (f ∈ facts)))

def prepare (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  prepareWith O (n + 1)

theorem models_prepareWith (I : Interp D (Fin n) (Fin m)) (O : Ontology (Fin n) (Fin m))
    (rounds : Nat) : models I (prepareWith O rounds) ↔ models I O := by
  unfold prepareWith
  dsimp only
  split_ifs with hc
  · constructor
    · exact fun h cl hcl => h cl (List.mem_append_left _ hcl)
    · intro hI
      obtain ⟨a,ha,hf⟩ := List.any_eq_true.1 hc
      exact False.elim (no_negative_self hI ha (closure_sound hI rounds _ (of_decide_eq_true hf)))
  · constructor
    · exact models_of_augmentFacts
    · intro hI
      exact (models_augmentFacts O I _ (fun f hf => closure_sound hI rounds f
        (of_decide_eq_true (List.mem_filter.1 hf).2))).2 hI

@[simp] theorem models_prepare (I : Interp D (Fin n) (Fin m)) (O : Ontology (Fin n) (Fin m)) :
    models I (prepare O) ↔ models I O := models_prepareWith I O _

theorem consistent_prepare (O : Ontology (Fin n) (Fin m)) :
    ConsistentN (prepare O) ↔ ConsistentN O := by
  simp only [ConsistentN,models_prepare]

theorem loopFreeConsistent_prepare (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    LoopFreeConsistentN (prepare O) lam ↔ LoopFreeConsistentN O lam := by
  simp only [LoopFreeConsistentN,models_prepare]

@[simp] theorem noms_prepare (O : Ontology (Fin n) (Fin m)) : noms (prepare O) = noms O := by
  unfold prepare prepareWith
  dsimp only
  split_ifs
  · exact noms_gci O [] []
  · exact noms_augmentFacts O _

theorem isALCHOIQ_prepare {O : Ontology (Fin n) (Fin m)} (h : IsALCHOIQ O) : IsALCHOIQ (prepare O) := by
  unfold prepare prepareWith
  dsimp only
  split_ifs
  · exact isALCHOIQ_append_gci h [] []
  · exact isALCHOIQ_augmentFacts h _

theorem isC2a_prepare {O : Ontology (Fin n) (Fin m)} (h : IsC2a O) : IsC2a (prepare O) := by
  unfold prepare prepareWith
  dsimp only
  split_ifs
  · exact isC2a_append_bot h []
  · exact isC2a_augmentFacts h _

end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.models_prepareWith
#print axioms ContextCalculus.SRIQN.NominalFacts.consistent_prepare
#print axioms ContextCalculus.SRIQN.NominalFacts.loopFreeConsistent_prepare
#print axioms ContextCalculus.SRIQN.NominalFacts.noms_prepare
#print axioms ContextCalculus.SRIQN.NominalFacts.isC2a_prepare
