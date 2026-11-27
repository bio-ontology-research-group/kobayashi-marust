import ContextCalculus.OWL.Datatypes.FiniteDFAWeighted

/-! Syntax-bounded reachable states for descending machines. Construction lists
only reachable layers, not the powerset of all possible residual states. -/
namespace ContextCalculus.OWL.Datatypes.DescendingDFA
variable {C S : Type} [Fintype C] [DecidableEq C] [DecidableEq S]

structure Machine (C S : Type) where
  letters : List C
  letters_complete : ∀ c, c ∈ letters
  start : S
  step : S → C → S
  accept : S → Bool
  sink : S
  rank : S → Nat
  rank_zero : ∀ s, rank s = 0 → s = sink
  step_rank : ∀ s c, rank (step s c) ≤ rank s - 1
  step_sink : ∀ c, step sink c = sink

namespace Machine
variable (M : Machine C S)

def frontier : Nat → List S
  | 0 => [M.start]
  | n+1 => ((frontier n).flatMap fun s => M.letters.map (M.step s)).dedup

theorem frontier_rank (n : Nat) (s : S) (hs : s ∈ M.frontier n) :
    M.rank s ≤ M.rank M.start - n := by
  induction n generalizing s with
  | zero =>
    have he : s = M.start := by simpa [frontier] using hs
    subst s; omega
  | succ n ih =>
    obtain ⟨q,hq,hc⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hs)
    obtain ⟨c,_,rfl⟩ := List.mem_map.1 hc
    have hq' := ih q hq
    have hd := M.step_rank q c
    omega

def states : List S :=
  ((List.range (M.rank M.start + 1)).flatMap M.frontier).dedup

theorem mem_states (s : S) : s ∈ M.states ↔ ∃ n ≤ M.rank M.start, s ∈ M.frontier n := by
  simp [states, List.mem_flatMap, Nat.lt_succ_iff]

theorem start_mem : M.start ∈ M.states := by
  exact (M.mem_states _).2 ⟨0, Nat.zero_le _, by simp [frontier]⟩

theorem step_mem (s : S) (hs : s ∈ M.states) (c : C) : M.step s c ∈ M.states := by
  obtain ⟨n,hn,hsn⟩ := (M.mem_states s).1 hs
  by_cases hlt : n < M.rank M.start
  · apply (M.mem_states _).2
    refine ⟨n+1, by omega, ?_⟩
    exact List.mem_dedup.2 (List.mem_flatMap.2
      ⟨s,hsn,List.mem_map.2 ⟨c,M.letters_complete c,rfl⟩⟩)
  · have hr := M.frontier_rank n s hsn
    have hz : M.rank s = 0 := by omega
    have heq := M.rank_zero s hz
    rw [heq,M.step_sink]
    exact heq ▸ ((M.mem_states _).2 ⟨n,hn,hsn⟩ : s ∈ M.states)

def encode (s : S) : Fin (M.states.length + 1) :=
  ⟨M.states.idxOf s, Nat.lt_succ_of_le List.idxOf_le_length⟩

def decode (i : Fin (M.states.length + 1)) : S := M.states[i.val]?.getD M.sink

theorem decode_encode (s : S) (hs : s ∈ M.states) : M.decode (M.encode s) = s := by
  simp [decode,encode,List.getElem?_idxOf hs]

def numericStep (i : Fin (M.states.length + 1)) (c : C) := M.encode (M.step (M.decode i) c)
def numericAccept (i : Fin (M.states.length + 1)) : Bool := M.accept (M.decode i)

def dfa : DFA C (Fin (M.states.length + 1)) where
  start := M.encode M.start
  step := M.numericStep
  accept := {i | M.numericAccept i = true}

instance : DecidablePred (fun i => i ∈ M.dfa.accept) :=
  fun _ => inferInstanceAs (Decidable (M.numericAccept _ = true))

theorem evalFrom_correct (w : List C) (s : S) (hs : s ∈ M.states) :
    M.decode (M.dfa.evalFrom (M.encode s) w) = w.foldl M.step s := by
  induction w generalizing s with
  | nil => exact M.decode_encode s hs
  | cons c w ih =>
    rw [DFA.evalFrom_cons]
    change M.decode (M.dfa.evalFrom (M.encode (M.step (M.decode (M.encode s)) c)) w) = _
    rw [M.decode_encode s hs, ih _ (M.step_mem s hs c)]
    rfl

theorem accepts_correct (w : List C) :
    w ∈ M.dfa.accepts ↔ M.accept (w.foldl M.step M.start) = true := by
  change M.accept (M.decode (M.dfa.evalFrom (M.encode M.start) w)) = true ↔ _
  rw [M.evalFrom_correct w M.start M.start_mem]

end Machine
end ContextCalculus.OWL.Datatypes.DescendingDFA
#print axioms ContextCalculus.OWL.Datatypes.DescendingDFA.Machine.step_mem
#print axioms ContextCalculus.OWL.Datatypes.DescendingDFA.Machine.accepts_correct
