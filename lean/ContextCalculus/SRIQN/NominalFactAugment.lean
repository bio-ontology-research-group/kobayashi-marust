import ContextCalculus.SRIQN.NominalFactSemantics
import ContextCalculus.SRIQN.Rows

/-! Adding proved nominal facts preserves models and the checked C2a domain.
Positive GCIs are guarded by existing nominal membership; no grounding domain
is extended, and edge facts remain internal to the propagation procedure. -/
namespace ContextCalculus.SRIQN.NominalFacts
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat} {D : Type}

def addFact (O : Ontology (Fin n) (Fin m)) : Fact n m → Ontology (Fin n) (Fin m)
  | .pos a c => if a ∈ noms O then O ++ [.base (.gci [a] [c])] else O
  | .neg a c => O ++ [.base (.gci [a,c] [])]
  | .edge _ _ _ => O

def augmentFacts (O : Ontology (Fin n) (Fin m)) (facts : List (Fact n m)) :
    Ontology (Fin n) (Fin m) := facts.foldl addFact O

@[simp] theorem noms_addFact (O : Ontology (Fin n) (Fin m)) (f : Fact n m) :
    noms (addFact O f) = noms O := by
  cases f with
  | pos a c => simp only [addFact]; split_ifs <;> simp [noms_gci]
  | neg a c => exact noms_gci O [a,c] []
  | edge a b R => rfl

@[simp] theorem noms_augmentFacts (O : Ontology (Fin n) (Fin m)) (facts : List (Fact n m)) :
    noms (augmentFacts O facts) = noms O := by
  induction facts generalizing O with
  | nil => rfl
  | cons f fs ih => exact (ih (addFact O f)).trans (noms_addFact O f)

theorem models_addFact (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    (f : Fact n m) (hf : satFact I f) : models I (addFact O f) ↔ models I O := by
  cases f with
  | pos a c =>
    simp only [addFact]
    split_ifs
    · have hs := factGCI_sound (I := I) (f := .pos a c) rfl hf
      simp only [models,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
      exact and_iff_left hs
    · rfl
  | neg a c =>
    have hs := factGCI_sound (I := I) (f := .neg a c) rfl hf
    simp only [addFact,models,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
    exact and_iff_left hs
  | edge a b R => rfl

/-- All original models satisfying the supplied facts, and only those models,
are preserved by augmentation. Closure soundness supplies this premise. -/
theorem models_augmentFacts (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    (facts : List (Fact n m)) (hf : ∀ f ∈ facts, satFact I f) :
    models I (augmentFacts O facts) ↔ models I O := by
  induction facts generalizing O with
  | nil => rfl
  | cons f fs ih =>
    exact (ih (addFact O f) (fun g hg => hf g (List.mem_cons_of_mem _ hg))).trans
      (models_addFact O I f (hf f (by simp)))

theorem models_augmentFacts_of {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    {facts : List (Fact n m)} (hI : models I O) (hf : ∀ f ∈ facts, satFact I f) :
    models I (augmentFacts O facts) := (models_augmentFacts O I facts hf).2 hI

theorem models_of_addFact {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    {f : Fact n m} (h : models I (addFact O f)) : models I O := by
  cases f with
  | pos a c =>
    simp only [addFact] at h
    split_ifs at h
    · exact fun cl hc => h cl (List.mem_append_left _ hc)
    · exact h
  | neg a c => exact fun cl hc => h cl (List.mem_append_left _ hc)
  | edge a b R => exact h

/-- This direction needs no fact-validity premise. -/
theorem models_of_augmentFacts {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    {facts : List (Fact n m)} (h : models I (augmentFacts O facts)) : models I O := by
  induction facts generalizing O with
  | nil => exact h
  | cons f fs ih => exact models_of_addFact (ih h)

theorem nomOnly_append_nominal {O : Ontology (Fin n) (Fin m)} {a c X : Fin n}
    (ha : a ∈ noms O) (hX : NomOnly O X) :
    NomOnly (O ++ [.base (.gci [a] [c])]) X := by
  refine ⟨by rw [noms_gci]; exact hX.1,?_⟩
  intro cl hc
  rw [noms_gci]
  rw [basePart_gci,List.mem_append,List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact hX.2 cl hc
  · intro hh
    have he : X = c := by simpa using hh
    exact ⟨a,ha,rfl,by simp [he]⟩

theorem isC2a_append_nominal {O : Ontology (Fin n) (Fin m)} {a c : Fin n}
    (ha : a ∈ noms O) (h : IsC2a O) : IsC2a (O ++ [.base (.gci [a] [c])]) := by
  intro q hq hqn hqo q' hq' hle
  rw [basePart_gci,lowerL_append_gci] at hq
  rw [basePart_gci,upperL_append_gci] at hq'
  rw [noms_gci] at hqn
  rw [basePart_gci,roleLe_congr (fun _ _ => chain_mem_append_gci)] at hle
  exact h q hq hqn (fun ho => hqo (nomOnly_append_nominal ha ho)) q' hq' hle

theorem isALCHOIQ_addFact {O : Ontology (Fin n) (Fin m)} (h : IsALCHOIQ O) (f : Fact n m) :
    IsALCHOIQ (addFact O f) := by
  cases f with
  | pos a c => simp only [addFact]; split_ifs; exact isALCHOIQ_append_gci h [a] [c]; exact h
  | neg a c => exact isALCHOIQ_append_gci h [a,c] []
  | edge a b R => exact h

theorem isC2a_addFact {O : Ontology (Fin n) (Fin m)} (h : IsC2a O) (f : Fact n m) :
    IsC2a (addFact O f) := by
  cases f with
  | pos a c => simp only [addFact]; split_ifs with ha; exact isC2a_append_nominal ha h; exact h
  | neg a c => exact isC2a_append_bot h [a,c]
  | edge a b R => exact h

theorem isALCHOIQ_augmentFacts {O : Ontology (Fin n) (Fin m)} (h : IsALCHOIQ O)
    (facts : List (Fact n m)) : IsALCHOIQ (augmentFacts O facts) := by
  induction facts generalizing O with
  | nil => exact h
  | cons f fs ih => exact ih (isALCHOIQ_addFact h f)

theorem isC2a_augmentFacts {O : Ontology (Fin n) (Fin m)} (h : IsC2a O)
    (facts : List (Fact n m)) : IsC2a (augmentFacts O facts) := by
  induction facts generalizing O with
  | nil => exact h
  | cons f fs ih => exact ih (isC2a_addFact h f)

end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.models_augmentFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.models_of_augmentFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.noms_augmentFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.isC2a_augmentFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.isALCHOIQ_augmentFacts
