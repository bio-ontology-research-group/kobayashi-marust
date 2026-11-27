import ContextCalculus.OWL.Datatypes.FiniteDFAStringValues
import ContextCalculus.OWL.Datatypes.FinitePatternCountAPI

/-! Exact Boolean pattern/length cells of untagged XML strings. This is a
compiler foundation, not an interpretation of the arbitrary `pat` parameter in
Map. Only the existing successfully parsed finite pattern fragment is covered. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern
open StringRefinement.Length

namespace CellCompiler
open FiniteDFA

def allChars {C : Type} (p : C → Bool) : Machine C where
  count := 2
  start := 1
  step q c := if p c then q else 0
  accept q := q == 1

theorem allChars_fold {C : Type} (p : C → Bool) (w : List C) (q : Fin 2) :
    ((w.foldl (allChars p).step q) == (1 : Fin 2)) = ((q == 1) && w.all p) := by
  induction w generalizing q with
  | nil => simp only [List.foldl_nil,List.all_nil,Bool.and_true]; rfl
  | cons c w ih =>
    rw [List.foldl_cons,ih]
    cases hp : p c <;> simp [allChars,hp]

@[simp] theorem test_allChars {C : Type} (p : C → Bool) (w : List C) :
    (allChars p).test w = w.all p := by
  change ((w.foldl (allChars p).step (1 : Fin 2)) == (1 : Fin 2)) = _
  rw [allChars_fold]
  simp

def bucketXML (marks : Finset Char) : Bucket marks → Bool
  | none => false
  | some none => true
  | some (some p) => isXMLChar p.val

theorem bucketXML_correct (marks : Finset Char) (c : Char) :
    bucketXML marks (classify marks c) = isXMLChar c := by
  unfold classify
  split_ifs <;> simp_all [bucketXML]

def pattern (marks : Finset Char) (bs : Residual) : Machine (Bucket marks) where
  count := (machine marks bs).states.length+1
  start := (machine marks bs).encode bs
  step := (machine marks bs).numericStep
  accept := (machine marks bs).numericAccept

theorem pattern_correct (marks : Finset Char) (bs : Residual) (h : Good marks bs)
    (hn : '\n' ∈ marks) (hr : '\r' ∈ marks) (s : String) :
    (pattern marks bs).stringTest (classify marks) s = true ↔ s ∈ stringLanguage bs := by
  have he := (machine marks bs).accepts_correct (s.toList.map (classify marks))
  change (pattern marks bs).stringTest (classify marks) s = true ↔ _
  change ((s.toList.map (classify marks)) ∈ (machine marks bs).dfa.accepts) ↔ _
  rw [he]
  change decide ([] ∈ (s.toList.map (classify marks)).foldl (bucketResidual marks) bs) = true ↔ _
  rw [decide_eq_true_eq,bucket_run_correct marks bs h hn hr,raw_run_correct]
  rfl

def signed {C : Type} (positive : Bool) (M : Machine C) : Machine C :=
  if positive then M else M.negate

theorem signed_correct {C : Type} (positive : Bool) (M : Machine C) (w : List C) :
    (signed positive M).test w = true ↔ (M.test w = true ↔ positive = true) := by
  cases positive <;> simp [signed]

def compile (bs : Residual) (positive : Bool) (bound : Nat)
    (allowed : Fin (bound+2) → Bool) : Machine (Bucket (marked bs)) :=
  Machine.combine (· && ·) (allChars (bucketXML (marked bs)))
    (Machine.combine (· && ·) (signed positive (pattern (marked bs) bs))
      (Machine.lengths bound allowed))

theorem compile_correct (bs : Residual) (h : supported bs = true) (positive : Bool)
    (bound : Nat) (allowed : Fin (bound+2) → Bool) (s : String) :
    (compile bs positive bound allowed).stringTest (classify (marked bs)) s = true ↔
      xmlString s = true ∧ (s ∈ stringLanguage bs ↔ positive = true) ∧
      allowed (Machine.lengthState bound s.length) = true := by
  simp only [compile,Machine.stringTest,Machine.test_combine,Bool.and_eq_true,
    test_allChars,signed_correct,Machine.test_lengths,List.length_map]
  have hx : (s.toList.map (classify (marked bs))).all (bucketXML (marked bs)) = xmlString s := by
    simp [List.all_map,Function.comp_def,bucketXML_correct,xmlString]
  rw [hx]
  have hp := pattern_correct (marked bs) bs (good_marked bs h)
    (by simp [marked]) (by simp [marked]) s
  change _ ∧ (_ ↔ _) ∧ _ ↔ _
  rw [show (pattern (marked bs) bs).test (s.toList.map (classify (marked bs))) = true ↔
    s ∈ stringLanguage bs from hp]
  rfl

def size (bs : Residual) (positive : Bool) (bound : Nat)
    (allowed : Fin (bound+2) → Bool) (points : List (ValOf ℚ)) : Option Nat :=
  (compile bs positive bound allowed).valueSize (letters (marked bs)) (classify (marked bs)) (weights (marked bs)) points

theorem size_correct (bs : Residual) (h : supported bs = true) (positive : Bool)
    (bound : Nat) (allowed : Fin (bound+2) → Bool) (points : List (ValOf ℚ)) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
      (s ∈ stringLanguage bs ↔ positive = true) ∧
      allowed (Machine.lengthState bound s.length) = true ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (size bs positive bound allowed points).elim ⊤ (fun n => (n : ENat)) := by
  have he : {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
      (s ∈ stringLanguage bs ↔ positive = true) ∧
      allowed (Machine.lengthState bound s.length) = true ∧
      ¬ ∃ point ∈ points, toVal point = v} =
      (compile bs positive bound allowed).valueCell (classify (marked bs)) points := by
    ext v
    simp only [Machine.valueCell,Set.mem_setOf_eq,compile_correct bs h positive bound allowed]
    simp only [and_assoc]
  rw [he]
  exact Machine.valueSize_correct _ _ (letters_complete _) _ _ (weights_correct (marked bs)) points

end CellCompiler
end ContextCalculus.OWL.Datatypes.XSDPattern
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.pattern_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.compile_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.size_correct
