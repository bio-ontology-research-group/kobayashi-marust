import ContextCalculus.SROIQ.FiniteEpsilonCompiler

/-! Computed reversal and inverse-letter relabelling of finite role automata.
No stack listing, language assumption, or external transition table is used. -/
namespace ContextCalculus.SROIQ.FiniteAutomaton
open SRI (RoleT)
open Proc (RT)
variable {m : Nat} {State : Type} [DecidableEq State]

def reverseLabels (labels : List (Option (RT m))) : List (Option (RT m)) :=
  (labels.map (Option.map RoleT.flip)).reverse

theorem reverseLabels_twice (labels : List (Option (RT m))) :
    reverseLabels (reverseLabels labels) = labels := by
  simp only [reverseLabels,List.map_reverse,List.reverse_reverse,List.map_map]
  have hf : (Option.map (RoleT.flip (Role := Fin m))) ∘ (Option.map RoleT.flip) = id := by
    funext a
    cases a <;> simp
  rw [hf,List.map_id]

theorem reduce_reverseLabels (labels : List (Option (RT m))) :
    (reverseLabels labels).reduceOption = flipW labels.reduceOption := by
  have hr (l : List (Option (RT m))) : l.reverse.reduceOption = l.reduceOption.reverse :=
    List.filterMap_reverse
  rw [reverseLabels,hr,List.reduceOption_map]
  rfl

def EpsilonFamily.reverseFlip (M : EpsilonFamily m State) : EpsilonFamily m State where
  states := M.states
  complete := M.complete
  start R := M.final R.flip
  final R := M.start R.flip
  step R s label := (M.states.filter fun t => s ∈ M.step R.flip t (label.map RoleT.flip)).toFinset

theorem EpsilonFamily.reverseFlip_step (M : EpsilonFamily m State) (R : RT m)
    (s t : State) (label : Option (RT m)) :
    t ∈ (M.reverseFlip.enfa R).step s label ↔
      s ∈ (M.enfa R.flip).step t (label.map RoleT.flip) := by
  simp [reverseFlip,enfa,M.complete]

private theorem path_reverse {M N : εNFA (RT m) State}
    (he : ∀ s t label, t ∈ M.step s label ↔ s ∈ N.step t (label.map RoleT.flip))
    {s t : State} {labels : List (Option (RT m))} (h : M.IsPath s t labels) :
    N.IsPath t s (reverseLabels labels) := by
  induction h with
  | nil s => exact .nil s
  | cons t s u label labels hs hp ih =>
    simp only [reverseLabels,List.map_cons,List.reverse_cons]
    exact (εNFA.isPath_append N).2 ⟨t,ih,εNFA.IsPath.singleton N ((he s t label).1 hs)⟩

theorem EpsilonFamily.reverseFlip_path (M : EpsilonFamily m State) (R : RT m)
    (s t : State) (labels : List (Option (RT m))) :
    (M.reverseFlip.enfa R).IsPath s t labels ↔
      (M.enfa R.flip).IsPath t s (reverseLabels labels) := by
  constructor
  · exact path_reverse (M.reverseFlip_step R)
  · intro h
    have he : ∀ s t label, t ∈ (M.enfa R.flip).step s label ↔
        s ∈ (M.reverseFlip.enfa R).step t (label.map RoleT.flip) := by
      intro s t label
      rw [M.reverseFlip_step]
      cases label <;> simp
    simpa [reverseLabels_twice] using path_reverse he h

/-- Exact reversal, including epsilon paths, empty words, and inverse letters. -/
theorem EpsilonFamily.reverseFlip_exact (M : EpsilonFamily m State) (R : RT m)
    (w : List (RT m)) :
    w ∈ (M.reverseFlip.enfa R).accepts ↔ flipW w ∈ (M.enfa R.flip).accepts := by
  rw [εNFA.mem_accepts_iff_exists_path,εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s,t,labels,hs,ht,hw,hp⟩
    exact ⟨t,s,reverseLabels labels,ht,hs,by rw [reduce_reverseLabels,hw],
      (M.reverseFlip_path R s t labels).1 hp⟩
  · rintro ⟨t,s,labels,ht,hs,hw,hp⟩
    refine ⟨s,t,reverseLabels labels,hs,ht,?_,?_⟩
    · rw [reduce_reverseLabels,hw,flipW_flipW]
    · exact (M.reverseFlip_path R s t _).2 (by simpa [reverseLabels_twice] using hp)

end ContextCalculus.SROIQ.FiniteAutomaton
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.reverseFlip_path
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.reverseFlip_exact
