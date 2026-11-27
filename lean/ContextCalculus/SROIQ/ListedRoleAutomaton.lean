import ContextCalculus.SROIQ.FiniteEpsilonCompiler
import ContextCalculus.SROIQ.AutomatonRankSynthesis

/-! A finite listed role machine as a computed epsilon-NFA and DFA.
This adapter is separate from the generic chain encoder: the encoder needs
only exact role languages, and accepts recognizers unrelated to stacks too. -/
namespace ContextCalculus.SROIQ.ListedRoleAutomaton
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology)
open Proc (RT)
open FiniteAutomaton
variable {n m : Nat}

abbrev Node (L : List (Stack (Fin m))) := {s : Stack (Fin m) // s ∈ L}

def nodes (L : List (Stack (Fin m))) : List (Node L) := L.attach

def family (O : Ontology (Fin n) (Fin m)) (L : List (Stack (Fin m)))
    (hinit : ∀ R : RT m, [(R,false)] ∈ L) : EpsilonFamily m (Node L) where
  states := nodes L
  complete s := List.mem_attach _ s
  start R := {⟨[(R,false)],hinit R⟩}
  step _ s label := ((nodes L).filter fun t => (Proc.succs O s.val).contains (label,t.val)).toFinset
  final _ := ((nodes L).filter fun s => s.val == []).toFinset

theorem step_iff (O : Ontology (Fin n) (Fin m)) (L : List (Stack (Fin m)))
    (hinit : ∀ R : RT m, [(R,false)] ∈ L) (R : RT m) (s t : Node L) (label : Option (RT m)) :
    t ∈ ((family O L hinit).enfa R).step s label ↔ Move O s.val label t.val := by
  simp only [family,EpsilonFamily.enfa,Finset.mem_coe,List.mem_toFinset,List.mem_filter,
    nodes,List.mem_attach,true_and,List.contains_iff_mem]
  exact Proc.mem_succs

theorem path_run (O : Ontology (Fin n) (Fin m)) (L : List (Stack (Fin m)))
    (hinit : ∀ R : RT m, [(R,false)] ∈ L) (R : RT m)
    {s t : Node L} {labels : List (Option (RT m))}
    (h : ((family O L hinit).enfa R).IsPath s t labels) :
    Run O s.val labels.reduceOption t.val := by
  induction h with
  | nil => exact .nil
  | cons t s u label labels he hp ih =>
    have hm := (step_iff O L hinit R s t label).1 he
    cases label with
    | none => exact .eps hm ih
    | some letter => exact .read hm ih

theorem run_path (O : Ontology (Fin n) (Fin m)) (L : List (Stack (Fin m)))
    (hinit : ∀ R : RT m, [(R,false)] ∈ L) (hclosed : Proc.closedB O L = true) (R : RT m)
    {s t : Stack (Fin m)} {w : List (RT m)} (h : Run O s w t) (hs : s ∈ L) :
    ∃ ht : t ∈ L, ∃ labels, labels.reduceOption = w ∧
      ((family O L hinit).enfa R).IsPath ⟨s,hs⟩ ⟨t,ht⟩ labels := by
  induction h with
  | nil => exact ⟨hs,[],rfl,.nil _⟩
  | @eps s mid t w hm hr ih =>
    have hmid := Proc.closedB_move hclosed hs hm
    obtain ⟨ht,labels,he,hp⟩ := ih hmid
    refine ⟨ht,none::labels,he,?_⟩
    exact .cons _ _ _ _ _ ((step_iff O L hinit R _ _ _).2 hm) hp
  | @read s mid t letter w hm hr ih =>
    have hmid := Proc.closedB_move hclosed hs hm
    obtain ⟨ht,labels,he,hp⟩ := ih hmid
    refine ⟨ht,some letter::labels,by simp [he],?_⟩
    exact .cons _ _ _ _ _ ((step_iff O L hinit R _ _ _).2 hm) hp

theorem family_exact (O : Ontology (Fin n) (Fin m)) (L : List (Stack (Fin m)))
    (hinit : ∀ R : RT m, [(R,false)] ∈ L) (hclosed : Proc.closedB O L = true)
    (R : RT m) (w : List (RT m)) :
    w ∈ ((family O L hinit).enfa R).accepts ↔ Gen O w R := by
  rw [εNFA.mem_accepts_iff_exists_path,← acc_iff_gen]
  constructor
  · rintro ⟨s,t,labels,hs,ht,he,hp⟩
    have hs' : s = ⟨[(R,false)],hinit R⟩ := by simpa [family,EpsilonFamily.enfa] using hs
    have ht' : t.val = [] := by simpa [family,EpsilonFamily.enfa,nodes] using ht
    have hr := path_run O L hinit R hp
    simpa [hs',ht',he,Acc] using hr
  · intro h
    obtain ⟨ht,labels,he,hp⟩ := run_path O L hinit hclosed R h (hinit R)
    refine ⟨⟨[(R,false)],hinit R⟩,⟨[],ht⟩,labels,?_,?_,he,hp⟩
    · simp [family,EpsilonFamily.enfa]
    · simp [family,EpsilonFamily.enfa,nodes]

/-- Automatic source-derived listing, shared by the finitely many role heads. -/
def synthesizedNodes (O : Ontology (Fin n) (Fin m)) : List (Stack (Fin m)) :=
  (Proc.allRT m).flatMap fun R => Ranked.listing (Ranked.synthesizedRank O) (Ranked.sourceWidth O) R

theorem synthesized_initial (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    [(R,false)] ∈ synthesizedNodes O :=
  List.mem_flatMap.2 ⟨R,Proc.mem_allRT R,Ranked.init_total _ _ _⟩

theorem synthesized_closed {O : Ontology (Fin n) (Fin m)} (h : Ranked.synthesisCheck O = true) :
    Proc.closedB O (synthesizedNodes O) = true := by
  apply List.all_eq_true.2
  intro s hs
  apply List.all_eq_true.2
  intro pair hp
  apply decide_eq_true_eq.mpr
  obtain ⟨R,_,hsR⟩ := List.mem_flatMap.1 hs
  have hout := Proc.closedB_move (Ranked.synthesized_listing h R).2 hsR (Proc.mem_succs.1 hp)
  exact List.mem_flatMap.2 ⟨R,Proc.mem_allRT R,hout⟩

def compiled (O : Ontology (Fin n) (Fin m)) : Family m (Finset (Node (synthesizedNodes O))) :=
  (family O (synthesizedNodes O) (synthesized_initial O)).compile

theorem compiled_exact {O : Ontology (Fin n) (Fin m)} (h : Ranked.synthesisCheck O = true)
    (R : RT m) (w : List (RT m)) : w ∈ ((compiled O).dfa R).accepts ↔ Gen O w R :=
  ((family O (synthesizedNodes O) (synthesized_initial O)).compile_exact R w).trans
    (family_exact O _ _ (synthesized_closed h) R w)

theorem compiled_certificate {O : Ontology (Fin n) (Fin m)}
    (h : Ranked.synthesisCheck O = true) : Exact O (compiled O) :=
  fun q _ w => compiled_exact h q.2.1 w
end ContextCalculus.SROIQ.ListedRoleAutomaton
#print axioms ContextCalculus.SROIQ.ListedRoleAutomaton.family_exact
#print axioms ContextCalculus.SROIQ.ListedRoleAutomaton.synthesized_closed
#print axioms ContextCalculus.SROIQ.ListedRoleAutomaton.compiled_exact
#print axioms ContextCalculus.SROIQ.ListedRoleAutomaton.compiled_certificate
