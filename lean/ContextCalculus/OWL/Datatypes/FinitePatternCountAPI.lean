import ContextCalculus.OWL.Datatypes.FinitePatternWeighted

/-! A computed cardinality API for every successfully parsed finite pattern.
Unsupported syntax remains a refusal; no arbitrary predicate oracle is used. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern

def SimpleBranches (ps : List Branch) : Prop := ∀ p ∈ ps, ∀ a ∈ p, a.simple = true

theorem simple_prepend (a : CharClass) (ha : a.simple = true) (ps : List Branch)
    (h : SimpleBranches ps) : SimpleBranches (prepend a ps) := by
  cases ps with
  | nil => simp [SimpleBranches,prepend,ha]
  | cons p ps =>
    intro q hq b hb
    simp only [prepend,List.mem_cons] at hq
    rcases hq with rfl | hq
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact h p (by simp) b hb
    · exact h q (List.mem_cons_of_mem _ hq) b hb

theorem atomClass_simple {c : Char} {a : CharClass} (h : atomClass c = some a) :
    a.simple = true := by
  unfold atomClass at h
  split_ifs at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  all_goals cases h; rfl

theorem parses_simple {source : List Char} {ps : List Branch} (h : Parses source ps) :
    SimpleBranches ps := by
  induction h with
  | empty => simp [SimpleBranches]
  | alt _ ih =>
    intro p hp a ha
    rcases List.mem_cons.1 hp with rfl | hp
    · simp at ha
    · exact ih p hp a ha
  | escaped _ _ ih => exact simple_prepend _ rfl _ ih
  | atom _ _ ha _ ih => exact simple_prepend _ (atomClass_simple ha) _ ih

/-- Successful parsing automatically establishes the concrete counter domain. -/
theorem parse_supported {source : String} {e : Expr} (h : parse source = some e) :
    supported e.branches = true := by
  cases hp : parseBranches source.toList with
  | none => simp [parse,hp] at h
  | some ps =>
    simp [parse,hp] at h
    subst e
    have hs := parses_simple (parseBranches_sound hp)
    unfold supported
    apply decide_eq_true
    intro p hm
    rw [branchesExpr_branches] at hm
    exact List.all_eq_true.2 (hs p (List.mem_toFinset.1 hm))

def parseSizeWithout (source : String) (excluded : List String) : Option (Option Nat) :=
  (parse source).map fun e => sizeWithout e.branches excluded

/-- The outer option is exactly parser admission, including a finite empty language. -/
theorem parseSizeWithout_isSome (source : String) (excluded : List String) :
    (parseSizeWithout source excluded).isSome = (parse source).isSome := by
  simp [parseSizeWithout]

theorem parseSizeWithout_correct {source : String} {e : Expr}
    (h : parse source = some e) (excluded : List String) :
    parseSizeWithout source excluded = some (referenceSizeWithout e.branches excluded) := by
  simp [parseSizeWithout,h,sizeWithout_eq_reference _ (parse_supported h)]

theorem parseSizeWithout_finite {source : String} {e : Expr}
    (h : parse source = some e) (excluded : List String) :
    ∃ n, parseSizeWithout source excluded = some (some n) := by
  rw [parseSizeWithout_correct h]
  have hs := referenceSizeWithout_isSome e.branches excluded
  cases he : referenceSizeWithout e.branches excluded with
  | none => simp [he] at hs
  | some n => exact ⟨n,rfl⟩

end ContextCalculus.OWL.Datatypes.XSDPattern
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parse_supported
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parseSizeWithout_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parseSizeWithout_finite
