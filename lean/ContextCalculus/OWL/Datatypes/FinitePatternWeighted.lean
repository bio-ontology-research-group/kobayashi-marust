import ContextCalculus.OWL.Datatypes.PatternCharacterPartition
import ContextCalculus.OWL.Datatypes.DescendingDFA
import ContextCalculus.OWL.Datatypes.FiniteTransitionTable
import ContextCalculus.OWL.Datatypes.WeightedCountWindow
import ContextCalculus.OWL.Datatypes.FinitePatternCardinality

/-! Executable weighted cardinality for the finite pattern fragment. Unicode
classes and reachable residual states are both computed from the syntax. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern
open StringRefinement.Length

abbrev Residual := Finset Branch

def marked (bs : Residual) : Finset Char :=
  {'\n','\r'} ∪ bs.biUnion (fun p => p.toFinset.biUnion CharClass.points)

def supported (bs : Residual) : Bool :=
  decide (∀ p ∈ bs, p.all CharClass.simple = true)

def Good (marks : Finset Char) (bs : Residual) : Prop :=
  ∀ p ∈ bs, ∀ a ∈ p, a.simple = true ∧ a.points ⊆ marks

theorem good_marked (bs : Residual) (h : supported bs = true) : Good (marked bs) bs := by
  intro p hp a ha
  refine ⟨List.all_eq_true.1 ((of_decide_eq_true h) p hp) a ha, ?_⟩
  intro c hc
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨p,hp,Finset.mem_biUnion.2 ⟨a,List.mem_toFinset.2 ha,hc⟩⟩)

def bucketResidual (marks : Finset Char) (bs : Residual) (b : Bucket marks) : Residual :=
  bs.biUnion fun p => match p with
    | [] => ∅
    | a :: tail => if a.bucketTest marks b then {tail} else ∅

theorem mem_bucketResidual (marks : Finset Char) (bs : Residual) (b : Bucket marks) (p : Branch) :
    p ∈ bucketResidual marks bs b ↔ ∃ a, a :: p ∈ bs ∧ a.bucketTest marks b = true := by
  simp only [bucketResidual, Finset.mem_biUnion]
  constructor
  · rintro ⟨q,hq,hp⟩
    cases q with
    | nil => simp at hp
    | cons a tail =>
      dsimp only at hp
      split_ifs at hp with ha
      · simp only [Finset.mem_singleton] at hp
        subst p; exact ⟨a,hq,ha⟩
      · simp at hp
  · rintro ⟨a,ha,ht⟩
    exact ⟨a::p,ha,by simp [ht]⟩

theorem bucketResidual_good (marks : Finset Char) (bs : Residual)
    (h : Good marks bs) (b : Bucket marks) : Good marks (bucketResidual marks bs b) := by
  intro p hp a ha
  obtain ⟨head,hh,_⟩ := (mem_bucketResidual marks bs b p).1 hp
  exact h _ hh a (List.mem_cons_of_mem _ ha)

theorem bucketResidual_correct (marks : Finset Char) (bs : Residual)
    (h : Good marks bs) (hn : '\n' ∈ marks) (hr : '\r' ∈ marks) (c : Char) :
    bucketResidual marks bs (classify marks c) = residual c bs := by
  ext p
  rw [mem_bucketResidual,mem_residual]
  apply exists_congr; intro a
  apply and_congr_right; intro ha
  have hh := h (a::p) ha a (by simp)
  rw [a.bucketTest_correct marks hh.1 hh.2 hn hr]

def residualRank (bs : Residual) : Nat := bs.sup fun p => p.length + 1

theorem residualRank_zero (bs : Residual) (h : residualRank bs = 0) : bs = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  have hh : p.length + 1 ≤ residualRank bs := Finset.le_sup (f := fun p : Branch => p.length + 1) hp
  omega

theorem bucketResidual_rank (marks : Finset Char) (bs : Residual) (b : Bucket marks) :
    residualRank (bucketResidual marks bs b) ≤ residualRank bs - 1 := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨a,ha,_⟩ := (mem_bucketResidual marks bs b p).1 hp
  have hh : (a::p).length + 1 ≤ residualRank bs := Finset.le_sup (f := fun p : Branch => p.length + 1) ha
  simp only [List.length_cons] at hh
  omega

def machine (marks : Finset Char) (bs : Residual) : DescendingDFA.Machine (Bucket marks) Residual where
  letters := letters marks
  letters_complete := letters_complete marks
  start := bs
  step := bucketResidual marks
  accept q := decide ([] ∈ q)
  sink := ∅
  rank := residualRank
  rank_zero := residualRank_zero
  step_rank := bucketResidual_rank marks
  step_sink _ := by simp [bucketResidual]

theorem raw_run_correct (w : List Char) (bs : Residual) :
    [] ∈ w.foldl (fun q c => residual c q) bs ↔ ∃ p ∈ bs, branchMatches p w := by
  induction w generalizing bs with
  | nil => simp
  | cons c w ih =>
    simp only [List.foldl_cons,ih,mem_residual,branchMatches_cons]
    constructor
    · rintro ⟨p,⟨a,ha,ht⟩,hp⟩
      exact ⟨a::p,ha,a,p,rfl,ht,hp⟩
    · rintro ⟨p,hp,a,tail,rfl,ht,hw⟩
      exact ⟨tail,⟨a,hp,ht⟩,hw⟩

theorem bucket_run_correct (marks : Finset Char) (bs : Residual) (h : Good marks bs)
    (hn : '\n' ∈ marks) (hr : '\r' ∈ marks) (w : List Char) :
    (w.map (classify marks)).foldl (bucketResidual marks) bs =
      w.foldl (fun q c => residual c q) bs := by
  induction w generalizing bs with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih _ (bucketResidual_good marks bs h _)]
    rw [bucketResidual_correct marks bs h hn hr c]

def wordString (w : List Unicode) : String := String.ofList (w.map Char.ofOrdinal)
def stringWord (s : String) : List Unicode := s.toList.map Char.ordinal

@[simp] theorem wordString_stringWord (s : String) : wordString (stringWord s) = s := by
  simp [wordString,stringWord,List.map_map]
@[simp] theorem stringWord_wordString (w : List Unicode) : stringWord (wordString w) = w := by
  simp [wordString,stringWord,List.map_map]

theorem wordString_injective : Function.Injective wordString := by
  intro a b h
  simpa using congrArg stringWord h

def unicodeDFA (bs : Residual) :=
  let M := machine (marked bs) bs
  FiniteDFA.classifiedDFA (fun u : Unicode => classify (marked bs) (Char.ofOrdinal u))
    M.numericStep M.numericAccept (M.encode M.start)

instance (bs : Residual) : DecidablePred (fun q => q ∈ (unicodeDFA bs).accept) :=
  fun q => inferInstanceAs (Decidable ((machine (marked bs) bs).numericAccept q = true))

theorem unicode_accepts (bs : Residual) (h : supported bs = true) (w : List Unicode) :
    w ∈ (unicodeDFA bs).accepts ↔ wordString w ∈ stringLanguage bs := by
  let M := machine (marked bs) bs
  let chars := w.map Char.ofOrdinal
  have he := M.accepts_correct (chars.map (classify (marked bs)))
  have hf : (unicodeDFA bs).eval w = M.dfa.eval (chars.map (classify (marked bs))) := by
    simp [unicodeDFA,FiniteDFA.classifiedDFA,DFA.eval,DFA.evalFrom,
      DescendingDFA.Machine.dfa,chars,List.foldl_map,M]
  change (unicodeDFA bs).eval w ∈ (unicodeDFA bs).accept ↔ _
  rw [hf]
  change chars.map (classify (marked bs)) ∈ M.dfa.accepts ↔ _
  rw [he]
  change decide ([] ∈ (chars.map (classify (marked bs))).foldl (bucketResidual (marked bs)) bs) = true ↔ _
  rw [decide_eq_true_eq,bucket_run_correct (marked bs) bs (good_marked bs h)
    (by simp [marked]) (by simp [marked]),raw_run_correct]
  simp [wordString,stringLanguage,chars]

/-- Exact computable size with finite excluded strings; no Unicode enumeration. -/
def sizeWithout (bs : Residual) (excluded : List String) : Option Nat :=
  let marks := marked bs
  let M := machine marks bs
  let states := M.states
  let code (q : Residual) : Fin (states.length + 1) :=
    ⟨states.idxOf q, Nat.lt_succ_of_le List.idxOf_le_length⟩
  let decode (i : Fin (states.length + 1)) : Residual := states[i.val]?.getD ∅
  let step (i : Fin (states.length + 1)) (b : Bucket marks) := code (bucketResidual marks (decode i) b)
  let accept (i : Fin (states.length + 1)) := decide ([] ∈ decode i)
  let alphabet := letters marks
  let table := FiniteTransitionTable.tabulate alphabet step
  let accepting := Array.ofFn accept
  FiniteDFA.weightedSizeWithoutWindow (fun u : Unicode => classify marks (Char.ofOrdinal u))
    (fun i c => FiniteTransitionTable.lookup alphabet table (code bs) i c)
    (fun i => FiniteTransitionTable.accept accepting i)
    (code bs) (weights marks) (excluded.map stringWord)

theorem sizeWithout_eq_weighted (bs : Residual) (excluded : List String) :
    sizeWithout bs excluded =
      FiniteDFA.weightedSizeWithout (fun u : Unicode => classify (marked bs) (Char.ofOrdinal u))
        (machine (marked bs) bs).numericStep (machine (marked bs) bs).numericAccept
        ((machine (marked bs) bs).encode bs) (weights (marked bs)) (excluded.map stringWord) := by
  simp only [sizeWithout,FiniteDFA.weightedSizeWithoutWindow_eq,FiniteTransitionTable.lookup_tabulate _ (letters_complete _),
    FiniteTransitionTable.accept_tabulate]
  rfl

theorem sizeWithout_correct (bs : Residual) (h : supported bs = true) (excluded : List String) :
    (stringLanguage bs \ {s | s ∈ excluded}).encard =
      (sizeWithout bs excluded).elim ⊤ (fun n => (n : ENat)) := by
  have himage : stringLanguage bs \ {s | s ∈ excluded} =
      wordString '' ((unicodeDFA bs).accepts \ {w | w ∈ excluded.map stringWord}) := by
    ext s
    constructor
    · rintro ⟨hs,hn⟩
      refine ⟨stringWord s,⟨(unicode_accepts bs h _).2 (by simpa using hs),?_⟩,by simp⟩
      intro hw
      obtain ⟨t,ht,he⟩ := List.mem_map.1 hw
      have he' : t = s := by simpa using congrArg wordString he
      exact hn (he' ▸ ht)
    · rintro ⟨w,⟨hw,hn⟩,rfl⟩
      refine ⟨(unicode_accepts bs h w).1 hw,?_⟩
      intro hm
      exact hn (List.mem_map.2 ⟨wordString w,hm,by simp⟩)
  rw [himage,wordString_injective.encard_image,sizeWithout_eq_weighted]
  exact FiniteDFA.weightedSizeWithout_correct _ _ _ _ _ (weights_correct (marked bs)) _

/-- Executable result is exactly the previously proved reference result. -/
theorem sizeWithout_eq_reference (bs : Residual) (h : supported bs = true) (excluded : List String) :
    sizeWithout bs excluded = referenceSizeWithout bs excluded := by
  have he := (sizeWithout_correct bs h excluded).symm.trans (referenceSizeWithout_correct bs excluded)
  cases hl : sizeWithout bs excluded <;> cases hr : referenceSizeWithout bs excluded <;>
    simp_all

end ContextCalculus.OWL.Datatypes.XSDPattern
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.unicode_accepts
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.sizeWithout_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.sizeWithout_eq_reference
