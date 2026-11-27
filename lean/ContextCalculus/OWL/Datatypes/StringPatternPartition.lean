import ContextCalculus.OWL.Datatypes.StringCharacterPartition
import ContextCalculus.OWL.Datatypes.FiniteDFABoolean

/-! Split the finite pattern literal points from the common ten-class Unicode
alphabet. The residual class weights subtract only actual matching points. -/
namespace ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
open Length Length.UnicodeCounts

abbrev Letter (marks : Finset Char) := Sum (Fin 10) ↥marks

def letters (marks : Finset Char) : List (Letter marks) :=
  (List.finRange 10).map Sum.inl ++ ((Finset.univ : Finset ↥marks).sort (· ≤ ·)).map Sum.inr

theorem letters_complete (marks : Finset Char) (q : Letter marks) : q ∈ letters marks := by
  cases q <;> simp [letters]

def classifyLetter (marks : Finset Char) (c : Char) : Letter marks :=
  if h : c ∈ marks then .inr ⟨c,h⟩ else .inl (classify c)

def letterWeights (marks : Finset Char) : Letter marks → Nat
  | .inl q => weights q - (marks.filter fun c => classify c == q).card
  | .inr _ => 1

@[simp] theorem classifyLetter_base (marks : Finset Char) (c : Char) (q : Fin 10) :
    classifyLetter marks c = .inl q ↔ classify c = q ∧ c ∉ marks := by
  unfold classifyLetter
  split_ifs <;> simp_all

@[simp] theorem classifyLetter_point (marks : Finset Char) (c : Char) (p : ↥marks) :
    classifyLetter marks c = .inr p ↔ c = p.val := by
  unfold classifyLetter
  split_ifs with h
  · simp [Subtype.ext_iff]
  · simp only [false_iff]
    intro he; exact h (he ▸ p.property)

theorem letterWeights_correct (marks : Finset Char) :
    letterWeights marks = weight (fun u : Unicode => classifyLetter marks (Char.ofOrdinal u)) := by
  funext q
  rw [weight_unicode]
  simp only [Bool.beq_eq_decide_eq]
  cases q with
  | inr p =>
    have he : (fun c => decide (classifyLetter marks c = Sum.inr p)) = (fun c => c == p.val) := by
      funext c; apply Bool.eq_iff_iff.2; simp
    change letterWeights marks (Sum.inr p) = alphabetCount (fun c => decide (classifyLetter marks c = Sum.inr p))
    rw [he,alphabet_singleton]
    rfl
  | inl q =>
    have he : (fun c => decide (classifyLetter marks c = Sum.inl q)) =
        (fun c => (classify c == q) && decide (c ∉ marks)) := by
      funext c; apply Bool.eq_iff_iff.2; simp
    change letterWeights marks (Sum.inl q) = alphabetCount (fun c => decide (classifyLetter marks c = Sum.inl q))
    rw [he,XSDPattern.alphabet_excluding]
    have hw := congrFun weights_correct q
    rw [weight_unicode] at hw
    exact congrArg (fun n => n - (marks.filter fun c => classify c == q).card) hw

/-- Project every refined letter to the common string-kind class. -/
def coarse (marks : Finset Char) : Letter marks → Fin 10
  | .inl q => q
  | .inr p => classify p.val

@[simp] theorem coarse_correct (marks : Finset Char) (c : Char) :
    coarse marks (classifyLetter marks c) = classify c := by
  unfold classifyLetter
  split_ifs <;> rfl

/-- Project to the old finite-pattern alphabet without losing literal identity. -/
def patternLetter (marks : Finset Char) : Letter marks → XSDPattern.Bucket marks
  | .inr p => some (some p)
  | .inl q => if xml q then some none else none

theorem patternLetter_correct (marks : Finset Char) (c : Char) :
    patternLetter marks (classifyLetter marks c) = XSDPattern.classify marks c := by
  unfold classifyLetter XSDPattern.classify
  split_ifs with hm hx
  · rfl
  · simp [patternLetter,(classify_correct c).1,hx]
  · simp [patternLetter,(classify_correct c).1,hx]

end ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.letterWeights_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.patternLetter_correct
