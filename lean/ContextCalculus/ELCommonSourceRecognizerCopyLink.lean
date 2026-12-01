import ContextCalculus.ELCommonSourceRecognizer
import ContextCalculus.ELCommonSourceRecognizerCopy

/-!
# The recogniser copy against the original (main project, Lean 4.30)

`ELCommonSourceRecognizerCopy` is a copy of `ELCommonSourceRecognizer` with a
small import closure, compiled by both this project and the Rust-refinement
project `lean-aeneas/` (Lean 4.36).  This file joins the two:

* the source semantics of the copy are the originals, by `rfl`
  (`entails_eq`, `unsatisfiable_eq`);
* the helper functions over shared types (natural numbers, clause lists,
  `ELCompletion.Clause`) are the originals, by `rfl` where the kernel unfolds
  both (`*_eq` below);
* the copy's exactness theorems, restated with the original semantics
  (`copy_recognizeEL_entails_iff`, `copy_recognizeEL_unsat_iff`).

The copy's recogniser works on its own (isomorphic) types `ParsedItem` and
`RecognizedEL`, so `recognizeEL` itself is not equal to the original as a
term; what any Rust-level result needs from it is its exactness theorem,
which is proved again in the copy and stated over shared types here.
-/

namespace ContextCalculus.ELCommonSourceRecognizerCopyLink

open ContextCalculus
open ContextCalculus.CheckerTerm

namespace O
export ContextCalculus.ELCommonSourceRecognizer (literalConcepts sourceConcepts maxNatList
  halfLe mergeHalvesFuel mergeHalves mergePairs mergeAllRuns sortHalves validSortedHalves
  zipSortedHalves buildNF3Clauses lookupHalf compileConjChain extractConceptVarLits
  conceptVarLits)
end O

namespace C
export ContextCalculus.ELCommonSourceRecognizerCopy (literalConcepts sourceConcepts maxNatList
  halfLe mergeHalvesFuel mergeHalves mergePairs mergeAllRuns sortHalves validSortedHalves
  zipSortedHalves buildNF3Clauses lookupHalf compileConjChain extractConceptVarLits
  conceptVarLits)
end C

theorem entails_eq :
    @ELCommonSourceRecognizerCopy.Source.Entails = @KMCommonRoutingSource.Entails := rfl

theorem unsatisfiable_eq :
    @ELCommonSourceRecognizerCopy.Source.Unsatisfiable =
      @KMCommonRoutingSource.Unsatisfiable := rfl

theorem literalConcepts_eq : @C.literalConcepts = @O.literalConcepts := rfl
theorem sourceConcepts_eq : @C.sourceConcepts = @O.sourceConcepts := rfl
theorem maxNatList_eq : @C.maxNatList = @O.maxNatList := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [ELCommonSourceRecognizerCopy.maxNatList, ELCommonSourceRecognizer.maxNatList, ih]

theorem halfLe_eq : @C.halfLe = @O.halfLe := rfl

theorem mergeHalvesFuel_eq : @C.mergeHalvesFuel = @O.mergeHalvesFuel := by
  funext fuel xs ys
  induction fuel generalizing xs ys with
  | zero =>
      cases xs <;> cases ys <;>
        simp [ELCommonSourceRecognizerCopy.mergeHalvesFuel,
          ELCommonSourceRecognizer.mergeHalvesFuel]
  | succ fuel ih =>
      cases xs with
      | nil => simp [ELCommonSourceRecognizerCopy.mergeHalvesFuel,
          ELCommonSourceRecognizer.mergeHalvesFuel]
      | cons x xs =>
          cases ys with
          | nil => simp [ELCommonSourceRecognizerCopy.mergeHalvesFuel,
              ELCommonSourceRecognizer.mergeHalvesFuel]
          | cons y ys =>
              simp only [ELCommonSourceRecognizerCopy.mergeHalvesFuel,
                ELCommonSourceRecognizer.mergeHalvesFuel, ih, halfLe_eq]

theorem mergeHalves_eq : @C.mergeHalves = @O.mergeHalves := by
  funext xs ys
  simp only [ELCommonSourceRecognizerCopy.mergeHalves, ELCommonSourceRecognizer.mergeHalves,
    mergeHalvesFuel_eq]

theorem mergePairs_eq : @C.mergePairs = @O.mergePairs := by
  funext runs
  induction runs using ELCommonSourceRecognizer.mergePairs.induct with
  | case1 => rfl
  | case2 xs => rfl
  | case3 xs ys rest ih =>
      simp only [ELCommonSourceRecognizerCopy.mergePairs, ELCommonSourceRecognizer.mergePairs,
        ih, mergeHalves_eq]

theorem mergeAllRuns_eq : @C.mergeAllRuns = @O.mergeAllRuns := by
  funext fuel runs
  induction fuel generalizing runs with
  | zero =>
      rcases runs with _ | ⟨xs, _ | ⟨ys, rest⟩⟩ <;>
        simp [ELCommonSourceRecognizerCopy.mergeAllRuns, ELCommonSourceRecognizer.mergeAllRuns]
  | succ fuel ih =>
      rcases runs with _ | ⟨xs, _ | ⟨ys, rest⟩⟩
      · rfl
      · rfl
      · simp only [ELCommonSourceRecognizerCopy.mergeAllRuns,
          ELCommonSourceRecognizer.mergeAllRuns, ih, mergePairs_eq]

theorem sortHalves_eq : @C.sortHalves = @O.sortHalves := by
  funext xs
  simp only [ELCommonSourceRecognizerCopy.sortHalves, ELCommonSourceRecognizer.sortHalves,
    mergeAllRuns_eq]

theorem validSortedHalves_eq : @C.validSortedHalves = @O.validSortedHalves := by
  funext prev rs fs
  induction rs generalizing prev fs with
  | nil => cases fs <;> rfl
  | cons r rs ih =>
      cases fs with
      | nil => rfl
      | cons f fs =>
          obtain ⟨f1, a1, b1⟩ := r
          obtain ⟨f2, a2, b2⟩ := f
          simp only [ELCommonSourceRecognizerCopy.validSortedHalves,
            ELCommonSourceRecognizer.validSortedHalves, ih]

theorem zipSortedHalves_eq : @C.zipSortedHalves = @O.zipSortedHalves := by
  funext rs fs
  induction rs generalizing fs with
  | nil => cases fs <;> rfl
  | cons r rs ih =>
      cases fs with
      | nil => rfl
      | cons f fs =>
          obtain ⟨f1, a1, b1⟩ := r
          obtain ⟨f2, a2, b2⟩ := f
          simp only [ELCommonSourceRecognizerCopy.zipSortedHalves,
            ELCommonSourceRecognizer.zipSortedHalves, ih]

theorem buildNF3Clauses_eq : @C.buildNF3Clauses = @O.buildNF3Clauses := by
  funext roles fillers
  simp only [ELCommonSourceRecognizerCopy.buildNF3Clauses,
    ELCommonSourceRecognizer.buildNF3Clauses, sortHalves_eq, validSortedHalves_eq,
    zipSortedHalves_eq]

theorem lookupHalf_eq : @C.lookupHalf = @O.lookupHalf := by
  funext f xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨f', a, y⟩ := x
      simp only [ELCommonSourceRecognizerCopy.lookupHalf, ELCommonSourceRecognizer.lookupHalf, ih]

theorem compileConjChain_eq : @C.compileConjChain = @O.compileConjChain := by
  funext acc middle rest target nextAux
  induction rest generalizing acc middle nextAux with
  | nil => rfl
  | cons x rest ih =>
      simp only [ELCommonSourceRecognizerCopy.compileConjChain,
        ELCommonSourceRecognizer.compileConjChain, ih]

theorem conceptVarLits_eq : @C.conceptVarLits = @O.conceptVarLits := rfl

/-- The copy's exactness theorem, with the original source semantics. -/
theorem copy_recognizeEL_entails_iff (named : List Nat) (source : List FCL)
    (recognized : ELCommonSourceRecognizerCopy.RecognizedEL)
    (hrecognized : ELCommonSourceRecognizerCopy.recognizeEL named source = some recognized)
    {sub sup : Nat} (hsub : sub ∈ named) (hsup : sup ∈ named) :
    KMCommonRoutingSource.Entails source sub sup ↔
      ELCompletion.EntailsSub (top := recognized.top) (bottom := recognized.bottom)
        recognized.ontology sub sup :=
  ELCommonSourceRecognizerCopy.recognizeEL_entails_iff named source recognized hrecognized
    hsub hsup

/-- The copy's inconsistency theorem, with the original source semantics. -/
theorem copy_recognizeEL_unsat_iff (named : List Nat) (source : List FCL)
    (recognized : ELCommonSourceRecognizerCopy.RecognizedEL)
    (hrecognized : ELCommonSourceRecognizerCopy.recognizeEL named source = some recognized) :
    (∀ (Domain : Type) [Nonempty Domain] (model : TModel Domain),
        (∀ clause ∈ source, valid model clause) → False) ↔
      ELCompletion.Unsatisfiable (top := recognized.top)
        (bottom := recognized.bottom) recognized.ontology :=
  ELCommonSourceRecognizerCopy.recognizeEL_unsat_iff named source recognized hrecognized

#print axioms entails_eq
#print axioms buildNF3Clauses_eq
#print axioms copy_recognizeEL_entails_iff
#print axioms copy_recognizeEL_unsat_iff

end ContextCalculus.ELCommonSourceRecognizerCopyLink
