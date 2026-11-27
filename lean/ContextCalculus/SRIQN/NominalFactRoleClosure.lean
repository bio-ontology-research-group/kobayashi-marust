import ContextCalculus.SRIQN.NominalFactShared

/-! Propagate singleton role inclusions among existing nominal edges. Each
finite prefix adds only consequences; the complete search still decides. -/
namespace ContextCalculus.SRIQN.NominalFacts
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat} {D : Type}

def roleEnabled (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) : Fact n m → Bool
  | .edge a b R => (basePart O).any fun cl => match cl with
      | .chain [S] T => decide (T = R ∧ Fact.edge a b S ∈ st)
      | _ => false
  | _ => false

theorem roleEnabled_sound {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    {st : Finset (Fact n m)} (hI : models I O) (hs : FactsHold I st)
    (f : Fact n m) (hf : roleEnabled O st f = true) : satFact I f := by
  cases f with
  | pos a c => simp [roleEnabled] at hf
  | neg a c => simp [roleEnabled] at hf
  | edge a b R =>
      obtain ⟨cl,hcl,hc⟩ := List.any_eq_true.1 hf
      cases cl <;> try simp only [Bool.false_eq_true] at hc
      case chain Rs T =>
        cases Rs with
        | nil => simp at hc
        | cons S rest =>
            cases rest with
            | cons _ _ => simp at hc
            | nil =>
                obtain ⟨rfl,he⟩ := of_decide_eq_true hc
                exact edge_roleLe hI (SRIQ.roleLe_single hcl) (hs _ he)

def stepRoles (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) : Finset (Fact n m) :=
  stepCached O st ∪ (candidates O).toFinset.filter (fun f => roleEnabled O st f)

theorem stepRoles_sound {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    {st : Finset (Fact n m)} (hI : models I O) (hs : FactsHold I st) : FactsHold I (stepRoles O st) := by
  intro f hf
  rcases Finset.mem_union.1 hf with hf | hf
  · rw [stepCached_eq] at hf
    exact step_sound hI hs f hf
  · exact roleEnabled_sound hI hs f (Finset.mem_filter.1 hf).2

def iterateRoles (O : Ontology (Fin n) (Fin m)) : Nat → Finset (Fact n m) → Finset (Fact n m)
  | 0,st => st
  | k+1,st => let next := stepRoles O st
              if next = st then st else iterateRoles O k next

theorem iterateRoles_sound {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (hI : models I O) (rounds : Nat) (st : Finset (Fact n m))
    (hs : FactsHold I st) : FactsHold I (iterateRoles O rounds st) := by
  induction rounds generalizing st with
  | zero => exact hs
  | succ k ih =>
      simp only [iterateRoles]
      split_ifs
      · exact hs
      · exact ih _ (stepRoles_sound hI hs)

def closureRoles (O : Ontology (Fin n) (Fin m)) (rounds : Nat) : Finset (Fact n m) :=
  iterateRoles O rounds ∅

theorem closureRoles_sound {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (hI : models I O) (rounds : Nat) : FactsHold I (closureRoles O rounds) :=
  iterateRoles_sound hI rounds ∅ (by intro f hf; simp at hf)

def prepareRolesWith (O : Ontology (Fin n) (Fin m)) (rounds : Nat) : Ontology (Fin n) (Fin m) :=
  let facts := closureRoles O rounds
  if (noms O).any (fun a => decide (Fact.neg a a ∈ facts)) then
    O ++ [.base (.gci [] [])]
  else augmentFacts O ((candidates O).filter (fun f => decide (f ∈ facts)))

def prepareRoles (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  prepareRolesWith O (n + 1)

theorem models_prepareRolesWith (I : Interp D (Fin n) (Fin m)) (O : Ontology (Fin n) (Fin m))
    (rounds : Nat) : models I (prepareRolesWith O rounds) ↔ models I O := by
  unfold prepareRolesWith
  dsimp only
  split_ifs with hc
  · constructor
    · exact fun h cl hcl => h cl (List.mem_append_left _ hcl)
    · intro hI
      obtain ⟨a,ha,hf⟩ := List.any_eq_true.1 hc
      exact False.elim (no_negative_self hI ha (closureRoles_sound hI rounds _ (of_decide_eq_true hf)))
  · constructor
    · exact models_of_augmentFacts
    · intro hI
      exact (models_augmentFacts O I _ (fun f hf => closureRoles_sound hI rounds f
        (of_decide_eq_true (List.mem_filter.1 hf).2))).2 hI

@[simp] theorem models_prepareRoles (I : Interp D (Fin n) (Fin m)) (O : Ontology (Fin n) (Fin m)) :
    models I (prepareRoles O) ↔ models I O := models_prepareRolesWith I O _

theorem consistent_prepareRoles (O : Ontology (Fin n) (Fin m)) :
    ConsistentN (prepareRoles O) ↔ ConsistentN O := by
  simp only [ConsistentN,models_prepareRoles]

theorem loopFreeConsistent_prepareRoles (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    LoopFreeConsistentN (prepareRoles O) lam ↔ LoopFreeConsistentN O lam := by
  simp only [LoopFreeConsistentN,models_prepareRoles]

@[simp] theorem noms_prepareRoles (O : Ontology (Fin n) (Fin m)) : noms (prepareRoles O) = noms O := by
  unfold prepareRoles prepareRolesWith
  dsimp only
  split_ifs
  · exact noms_gci O [] []
  · exact noms_augmentFacts O _

theorem isALCHOIQ_prepareRoles {O : Ontology (Fin n) (Fin m)} (h : IsALCHOIQ O) : IsALCHOIQ (prepareRoles O) := by
  unfold prepareRoles prepareRolesWith
  dsimp only
  split_ifs
  · exact isALCHOIQ_append_gci h [] []
  · exact isALCHOIQ_augmentFacts h _

theorem isC2a_prepareRoles {O : Ontology (Fin n) (Fin m)} (h : IsC2a O) : IsC2a (prepareRoles O) := by
  unfold prepareRoles prepareRolesWith
  dsimp only
  split_ifs
  · exact isC2a_append_bot h []
  · exact isC2a_augmentFacts h _

end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.roleEnabled_sound
#print axioms ContextCalculus.SRIQN.NominalFacts.models_prepareRolesWith
#print axioms ContextCalculus.SRIQN.NominalFacts.loopFreeConsistent_prepareRoles
