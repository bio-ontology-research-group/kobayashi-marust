import ContextCalculus.OWL.Datatypes.FinitePatternSyntax
import ContextCalculus.OWL.Datatypes.StringUnicodeCounts
import ContextCalculus.OWL.Datatypes.FiniteDFAWeighted
import Mathlib.Data.Char
import Mathlib.Data.Finset.Sort

/-! Computed finite classes for literal/wildcard patterns over all Unicode
scalars. Only the finitely mentioned characters are enumerated. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern
open StringRefinement.Length StringRefinement.Length.UnicodeCounts

abbrev Bucket (marks : Finset Char) := Option (Option ↥marks)

def letters (marks : Finset Char) : List (Bucket marks) :=
  none :: some none :: ((Finset.univ : Finset ↥marks).sort (· ≤ ·)).map (fun c => some (some c))

theorem letters_complete (marks : Finset Char) (b : Bucket marks) : b ∈ letters marks := by
  cases b with
  | none => simp [letters]
  | some b => cases b <;> simp [letters]

def classify (marks : Finset Char) (c : Char) : Bucket marks :=
  if h : c ∈ marks then some (some ⟨c,h⟩)
  else if isXMLChar c then some none else none

def weights (marks : Finset Char) : Bucket marks → Nat
  | some (some _) => 1
  | some none => 1112033 - (marks.filter fun c => isXMLChar c).card
  | none => 31 - (marks.filter fun c => !isXMLChar c).card

@[simp] theorem classify_point (marks : Finset Char) (c : Char) (p : ↥marks) :
    classify marks c = some (some p) ↔ c = p.val := by
  unfold classify
  split_ifs with hm hx
  · simp [Subtype.ext_iff]
  · simp only [Option.some.injEq, reduceCtorEq, false_iff]
    intro h; exact hm (h ▸ p.property)
  · simp only [reduceCtorEq, false_iff]
    intro h; exact hm (h ▸ p.property)

@[simp] theorem classify_other (marks : Finset Char) (c : Char) :
    classify marks c = some none ↔ c ∉ marks ∧ isXMLChar c = true := by
  unfold classify
  split_ifs <;> simp_all

@[simp] theorem classify_invalid (marks : Finset Char) (c : Char) :
    classify marks c = none ↔ c ∉ marks ∧ isXMLChar c = false := by
  unfold classify
  split_ifs <;> simp_all

/-- Exact finite point subtraction, including invalid XML characters. -/
theorem alphabet_excluding (pred : Char → Bool) (marks : Finset Char) :
    alphabetCount (fun c => pred c && decide (c ∉ marks)) =
      alphabetCount pred - (marks.filter fun c => pred c).card := by
  let points := (marks.filter fun c => pred c).image Char.ordinal
  have he : (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u) &&
      decide (Char.ofOrdinal u ∉ marks)) =
      (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)) \ points := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_sdiff, points, Finset.mem_image]
    constructor
    · rintro ⟨hp,hn⟩
      refine ⟨hp, ?_⟩
      rintro ⟨c,⟨hc,_⟩,he⟩
      have hh : c = Char.ofOrdinal u := by simpa using congrArg Char.ofOrdinal he
      exact hn (hh ▸ hc)
    · rintro ⟨hp,hn⟩
      refine ⟨hp, fun hm => hn ?_⟩
      exact ⟨Char.ofOrdinal u,⟨hm,hp⟩,Char.ordinal_ofOrdinal⟩
  have hs : points ⊆ Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u) := by
    intro u hu
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.1 hu
    simpa using (Finset.mem_filter.1 hc).2
  unfold alphabetCount
  rw [he, Finset.card_sdiff_of_subset hs]
  congr 1
  exact Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg Char.ofOrdinal h)

/-- Every class weight is its actual Unicode scalar fiber cardinality. -/
theorem weights_correct (marks : Finset Char) :
    weights marks = weight (fun u : Unicode => classify marks (Char.ofOrdinal u)) := by
  funext b
  rw [weight_unicode]
  simp only [Bool.beq_eq_decide_eq]
  cases b with
  | none =>
    have he : (fun c => decide (classify marks c = none)) =
        (fun c => !isXMLChar c && decide (c ∉ marks)) := by
      funext c; apply Bool.eq_iff_iff.2; simp [and_comm]
    rw [he, alphabet_excluding, alphabetCount_not, xml_count]
    rfl
  | some b =>
    cases b with
    | none =>
      have he : (fun c => decide (classify marks c = some none)) =
          (fun c => isXMLChar c && decide (c ∉ marks)) := by
        funext c; apply Bool.eq_iff_iff.2; simp [and_comm]
      rw [he, alphabet_excluding, xml_count]
      rfl
    | some p =>
      have he : (fun c => decide (classify marks c = some (some p))) = (fun c => c == p.val) := by
        funext c; apply Bool.eq_iff_iff.2; simp
      rw [he, alphabet_singleton]
      rfl

def CharClass.simple : CharClass → Bool
  | .literal _ | .wildcard => true
  | .range _ _ => false
  | .union a b | .subtract a b => a.simple && b.simple

def CharClass.points : CharClass → Finset Char
  | .literal c => {c}
  | .wildcard | .range _ _ => ∅
  | .union a b | .subtract a b => a.points ∪ b.points

def CharClass.bucketTest (a : CharClass) (marks : Finset Char) : Bucket marks → Bool
  | some (some p) => a.test p.val
  | none => false
  | some none => match a with
    | .wildcard => true
    | .union a b => a.bucketTest marks (some none) || b.bucketTest marks (some none)
    | .subtract a b => a.bucketTest marks (some none) && !b.bucketTest marks (some none)
    | _ => false

theorem CharClass.test_invalid (a : CharClass) (c : Char) (h : isXMLChar c = false) :
    a.test c = false := by
  induction a <;> simp_all [CharClass.test]

/-- Literal/dot tests factor through the finite partition exactly. -/
theorem CharClass.bucketTest_correct (a : CharClass) (marks : Finset Char)
    (ha : a.simple = true) (hp : a.points ⊆ marks)
    (hn : '\n' ∈ marks) (hr : '\r' ∈ marks) (c : Char) :
    a.bucketTest marks (classify marks c) = a.test c := by
  by_cases hm : c ∈ marks
  · simp [classify,hm,CharClass.bucketTest]
  · by_cases hx : isXMLChar c = true
    · simp only [classify, hm, dite_false, hx, Bool.true_eq, if_true]
      induction a with
      | literal d =>
        have hd : c ≠ d := fun he => hm (he ▸ hp (by simp [points]))
        simp [bucketTest,CharClass.test,hd]
      | wildcard =>
        have hcn : c ≠ '\n' := fun he => hm (he ▸ hn)
        have hcr : c ≠ '\r' := fun he => hm (he ▸ hr)
        simp [bucketTest,CharClass.test,hx,hcn,hcr]
      | range l h => simp [simple] at ha
      | union a b ia ib =>
        simp only [simple,Bool.and_eq_true] at ha
        have hp' := Finset.union_subset_iff.1 hp
        simp [bucketTest,CharClass.test,ia ha.1 hp'.1,ib ha.2 hp'.2]
      | subtract a b ia ib =>
        simp only [simple,Bool.and_eq_true] at ha
        have hp' := Finset.union_subset_iff.1 hp
        simp [bucketTest,CharClass.test,ia ha.1 hp'.1,ib ha.2 hp'.2]
    · have hx' : isXMLChar c = false := Bool.eq_false_iff.2 hx
      simp [classify,hm,hx',bucketTest,a.test_invalid c hx']

end ContextCalculus.OWL.Datatypes.XSDPattern
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.weights_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CharClass.bucketTest_correct
