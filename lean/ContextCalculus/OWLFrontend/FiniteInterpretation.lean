import ContextCalculus.OWLFrontend.FiniteCoverCompleteness
import Mathlib.Data.List.FinRange

/-!
# Executable finite interpretations of object-only OWL ontologies

The checker evaluates the source OWL syntax directly on a finite object
interpretation. It supports all object constructs of the Rust finite-cover
route, including inverse roles, arbitrary chains, qualified cardinalities,
nominals, self restrictions and negative assertions. Data restrictions and
keys are refused. No nominal cover is required for checking a supplied model;
a cover is needed to justify complete enumeration of possible models.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover

open ContextCalculus.OWL

/-- Boolean finite object interpretation; individual names need not be distinct. -/
structure FiniteInterpretation (n : Nat) where
  cls : IRI → Fin n → Bool
  role : IRI → Fin n → Fin n → Bool
  ind : Individual → Fin n

/-- The full direct-semantics interpretation of the Boolean object tables.
Unused data extensions are empty, at any fixed datatype map. -/
def FiniteInterpretation.meaning {n : Nat} (I : FiniteInterpretation n)
    (DM : DatatypeMap) : Interp DM (Fin n) where
  cls a x := I.cls a x = true
  role r x y := I.role r x y = true
  ind := I.ind
  dprop _ _ _ := False
  dtype _ _ := False

/-- The complete object-expression fragment, with no data restrictions. -/
def supportedClass : ClassExpr → Bool
  | .cls _ | .thing | .nothing | .oneOf _ | .hasValue .. | .hasSelf _ => true
  | .and cs | .or cs => cs.attach.all fun ⟨c, _⟩ => supportedClass c
  | .not c | .some _ c | .all _ c | .min _ _ c | .max _ _ c | .exact _ _ c => supportedClass c
  | .dataSome .. | .dataAll .. | .dataHasValue .. | .dataMin .. | .dataMax .. | .dataExact .. => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

/-- Every finite element is tested exactly once. -/
def allFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).all p

def anyFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).any p

def countFin {n : Nat} (p : Fin n → Bool) : Nat := (List.finRange n).countP p

@[simp] theorem allFin_eq_true {n : Nat} (p : Fin n → Bool) :
    allFin p = true ↔ ∀ x, p x = true := by simp [allFin]

@[simp] theorem anyFin_eq_true {n : Nat} (p : Fin n → Bool) :
    anyFin p = true ↔ ∃ x, p x = true := by simp [anyFin]

/-- Boolean pairwise testing preserves the position-based OWL semantics;
duplicate list entries are not silently removed. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (r x) && pairwiseB r xs

@[simp] theorem pairwiseB_eq_true {α : Type} (r : α → α → Bool) (xs : List α) :
    pairwiseB r xs = true ↔ xs.Pairwise (fun x y => r x y = true) := by
  induction xs with
  | nil => simp [pairwiseB]
  | cons x xs ih => simp [pairwiseB, ih, List.pairwise_cons]

/-- Counting domain elements agrees with the list-of-distinct-witnesses
semantics of lower cardinality restrictions. -/
theorem atLeast_countFin {n : Nat} (k : Nat) (p : Fin n → Bool) :
    AtLeast k (fun x => p x = true) ↔ k ≤ countFin p := by
  unfold countFin
  rw [List.countP_eq_length_filter]
  constructor
  · rintro ⟨l, hnd, hlen, hp⟩
    rw [← hlen]
    exact (hnd.subperm (fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, hp x hx⟩)).length_le
  · intro hk
    refine ⟨((List.finRange n).filter p).take k,
      ((List.nodup_finRange n).filter p).take, ?_, ?_⟩
    · rw [List.length_take, Nat.min_eq_left hk]
    · intro x hx
      exact (List.mem_filter.1 (List.mem_of_mem_take hx)).2

/-- Upper cardinalities count domain objects, not individual names. -/
theorem atMost_countFin {n : Nat} (k : Nat) (p : Fin n → Bool) :
    AtMost k (fun x => p x = true) ↔ countFin p ≤ k := by
  unfold countFin
  rw [List.countP_eq_length_filter]
  constructor
  · intro h
    exact h _ ((List.nodup_finRange n).filter p) (fun _ hx => (List.mem_filter.1 hx).2)
  · intro h l hnd hp
    exact ((hnd.subperm (fun x hx =>
      List.mem_filter.2 ⟨List.mem_finRange x, hp x hx⟩)).length_le).trans h

namespace FiniteInterpretation

variable {n : Nat} (I : FiniteInterpretation n)

def evalRole : ObjProp → Fin n → Fin n → Bool
  | .named r => I.role r
  | .inv r => fun x y => I.role r y x
  | .top => fun _ _ => true
  | .bot => fun _ _ => false

@[simp] theorem evalRole_exact (DM : DatatypeMap) (r : ObjProp) (x y : Fin n) :
    I.evalRole r x y = true ↔ (I.meaning DM).prop r x y := by
  cases r <;> simp [evalRole, Interp.prop, meaning]

def evalClass : ClassExpr → Fin n → Bool
  | .cls a, x => I.cls a x
  | .thing, _ => true
  | .nothing, _ => false
  | .and cs, x => cs.attach.all fun ⟨c, _⟩ => evalClass c x
  | .or cs, x => cs.attach.any fun ⟨c, _⟩ => evalClass c x
  | .not c, x => !(evalClass c x)
  | .some r c, x => anyFin fun y => I.evalRole r x y && evalClass c y
  | .all r c, x => allFin fun y => !(I.evalRole r x y) || evalClass c y
  | .oneOf inds, x => inds.any fun a => x == I.ind a
  | .hasValue r a, x => I.evalRole r x (I.ind a)
  | .hasSelf r, x => I.evalRole r x x
  | .min k r c, x => decide (k ≤ countFin fun y => I.evalRole r x y && evalClass c y)
  | .max k r c, x => decide ((countFin fun y => I.evalRole r x y && evalClass c y) ≤ k)
  | .exact k r c, x => decide ((countFin fun y => I.evalRole r x y && evalClass c y) = k)
  | .dataSome .., _ | .dataAll .., _ | .dataHasValue .., _
  | .dataMin .., _ | .dataMax .., _ | .dataExact .., _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

@[simp] theorem bool_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

@[simp] theorem bool_not (a : Bool) : (!a) = true ↔ ¬ a = true := by
  cases a <;> decide

/-- Evaluation agrees with every supported OWL class expression. -/
theorem evalClass_exact (DM : DatatypeMap) : ∀ c, supportedClass c = true → ∀ x,
    I.evalClass c x = true ↔ (I.meaning DM).ext c x
  | .cls a, _, x => by simp [evalClass, Interp.ext, meaning]
  | .thing, _, x => by simp [evalClass, Interp.ext]
  | .nothing, _, x => by simp [evalClass, Interp.ext]
  | .and cs, hc, x => by
      simp only [supportedClass, List.all_eq_true, List.mem_attach, forall_const] at hc
      simp only [evalClass, List.all_eq_true, List.mem_attach, forall_const, Interp.ext]
      constructor
      · intro h c hm
        exact (evalClass_exact DM c (hc ⟨c, hm⟩) x).1 (h ⟨c, hm⟩)
      · intro h c
        exact (evalClass_exact DM c.val (hc c) x).2 (h c.val c.property)
  | .or cs, hc, x => by
      simp only [supportedClass, List.all_eq_true, List.mem_attach, forall_const] at hc
      simp only [evalClass, List.any_eq_true, List.mem_attach, true_and, Interp.ext]
      constructor
      · rintro ⟨c, h⟩
        exact ⟨c.val, c.property, (evalClass_exact DM c.val (hc c) x).1 h⟩
      · rintro ⟨c, hm, h⟩
        exact ⟨⟨c, hm⟩, (evalClass_exact DM c (hc ⟨c, hm⟩) x).2 h⟩
  | .not c, hc, x => by
      simp only [supportedClass] at hc
      rw [evalClass, Interp.ext, bool_not]
      exact not_congr (evalClass_exact DM c hc x)
  | .some r c, hc, x => by
      simp only [supportedClass] at hc
      simp only [evalClass, anyFin_eq_true, Bool.and_eq_true, evalRole_exact I DM,
        evalClass_exact DM c hc, Interp.ext]
  | .all r c, hc, x => by
      simp only [supportedClass] at hc
      simp only [evalClass, allFin_eq_true, bool_imp, evalRole_exact I DM,
        evalClass_exact DM c hc, Interp.ext]
  | .oneOf inds, _, x => by simp [evalClass, Interp.ext, meaning]
  | .hasValue r a, _, x => by
      simp only [evalClass, Interp.ext]
      exact I.evalRole_exact DM r x (I.ind a)
  | .hasSelf r, _, x => by simp only [evalClass, evalRole_exact I DM, Interp.ext]
  | .min k r c, hc, x => by
      simp only [supportedClass] at hc
      have hp : ∀ y, (I.evalRole r x y && I.evalClass c y) = true ↔
          (I.meaning DM).prop r x y ∧ (I.meaning DM).ext c y := by
        intro y
        simp only [Bool.and_eq_true, evalRole_exact I DM, evalClass_exact DM c hc]
      simp only [evalClass, decide_eq_true_eq, Interp.ext, ← atLeast_countFin, hp]
  | .max k r c, hc, x => by
      simp only [supportedClass] at hc
      have hp : ∀ y, (I.evalRole r x y && I.evalClass c y) = true ↔
          (I.meaning DM).prop r x y ∧ (I.meaning DM).ext c y := by
        intro y
        simp only [Bool.and_eq_true, evalRole_exact I DM, evalClass_exact DM c hc]
      simp only [evalClass, decide_eq_true_eq, Interp.ext, ← atMost_countFin, hp]
  | .exact k r c, hc, x => by
      simp only [supportedClass] at hc
      have hp : ∀ y, (I.evalRole r x y && I.evalClass c y) = true ↔
          (I.meaning DM).prop r x y ∧ (I.meaning DM).ext c y := by
        intro y
        simp only [Bool.and_eq_true, evalRole_exact I DM, evalClass_exact DM c hc]
      simp only [evalClass, decide_eq_true_eq, Interp.ext]
      have heq : ∀ z : Nat, z = k ↔ k ≤ z ∧ z ≤ k := fun z =>
        ⟨fun h => by simp [h], fun h => Nat.le_antisymm h.2 h.1⟩
      rw [heq]
      simp only [← atLeast_countFin, ← atMost_countFin, hp]
  | .dataSome .., hc, _ | .dataAll .., hc, _ | .dataHasValue .., hc, _
  | .dataMin .., hc, _ | .dataMax .., hc, _ | .dataExact .., hc, _ => by
      simp [supportedClass] at hc
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | (have := List.sizeOf_lt_of_mem c.property; omega)
    | omega

end FiniteInterpretation
end ContextCalculus.OWLFrontend.FiniteCover
