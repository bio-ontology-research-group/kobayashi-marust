import ContextCalculus.OWL.Datatypes.FinitePatternCells

/-! A Boolean membership cell records positive or negative membership in each
finite pattern, together with XML-string and length restrictions. All automata
share one proved Unicode character partition; their weights are not multiplied.
-/
namespace ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler
open FiniteDFA StringRefinement.Length

abbrev Requirements := List (Residual × Bool)

def commonMarks (rs : Requirements) : Finset Char :=
  {'\n','\r'} ∪ rs.toFinset.biUnion (fun r => marked r.1)

def allPatterns (marks : Finset Char) : Requirements → Machine (Bucket marks)
  | [] => ⟨1,0,(fun _ _ => 0),(fun _ => true)⟩
  | (bs,positive)::rs => Machine.combine (· && ·)
      (signed positive (pattern marks bs)) (allPatterns marks rs)

theorem allPatterns_correct (marks : Finset Char) (rs : Requirements)
    (hg : ∀ r ∈ rs, Good marks r.1) (hn : '\n' ∈ marks) (hr : '\r' ∈ marks) (s : String) :
    (allPatterns marks rs).stringTest (classify marks) s = true ↔
      ∀ r ∈ rs, (s ∈ stringLanguage r.1 ↔ r.2 = true) := by
  induction rs with
  | nil => simp [allPatterns,Machine.stringTest,Machine.test]
  | cons r rs ih =>
    rcases r with ⟨bs,positive⟩
    have hp := pattern_correct marks bs (hg (bs,positive) (by simp)) hn hr s
    have hi := ih (fun r hm => hg r (by simp [hm]))
    simp only [allPatterns,Machine.stringTest,Machine.test_combine,Bool.and_eq_true,signed_correct]
    change ((_ ↔ _) ∧ _) ↔ _
    rw [show (pattern marks bs).test (s.toList.map (classify marks)) = true ↔
      s ∈ stringLanguage bs from hp]
    rw [show (allPatterns marks rs).test (s.toList.map (classify marks)) = true ↔
      (∀ r ∈ rs, (s ∈ stringLanguage r.1 ↔ r.2 = true)) from hi]
    simp

theorem commonMarks_good (rs : Requirements) (hs : ∀ r ∈ rs, supported r.1 = true) :
    ∀ r ∈ rs, Good (commonMarks rs) r.1 := by
  intro r hr p hp a ha
  obtain ⟨hSimple,hPoints⟩ := good_marked r.1 (hs r hr) p hp a ha
  refine ⟨hSimple,fun c hc => ?_⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨r,List.mem_toFinset.2 hr,hPoints hc⟩)

def membershipCell (rs : Requirements) (bound : Nat)
    (allowed : Fin (bound+2) → Bool) : Machine (Bucket (commonMarks rs)) :=
  Machine.combine (· && ·) (allChars (bucketXML (commonMarks rs)))
    (Machine.combine (· && ·) (allPatterns (commonMarks rs) rs) (Machine.lengths bound allowed))

theorem membershipCell_correct (rs : Requirements) (hs : ∀ r ∈ rs, supported r.1 = true)
    (bound : Nat) (allowed : Fin (bound+2) → Bool) (s : String) :
    (membershipCell rs bound allowed).stringTest (classify (commonMarks rs)) s = true ↔
      xmlString s = true ∧ (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ∧
      allowed (Machine.lengthState bound s.length) = true := by
  simp only [membershipCell,Machine.stringTest,Machine.test_combine,Bool.and_eq_true,
    test_allChars,Machine.test_lengths,List.length_map]
  have hx : (s.toList.map (classify (commonMarks rs))).all (bucketXML (commonMarks rs)) = xmlString s := by
    simp [List.all_map,Function.comp_def,bucketXML_correct,xmlString]
  rw [hx]
  have hp := allPatterns_correct (commonMarks rs) rs (commonMarks_good rs hs)
    (by simp [commonMarks]) (by simp [commonMarks]) s
  change _ ∧ _ ∧ _ ↔ _
  rw [show (allPatterns (commonMarks rs) rs).test (s.toList.map (classify (commonMarks rs))) = true ↔
    (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) from hp]
  rfl

def membershipSize (rs : Requirements) (bound : Nat)
    (allowed : Fin (bound+2) → Bool) (points : List (ValOf ℚ)) : Option Nat :=
  (membershipCell rs bound allowed).valueSize (letters (commonMarks rs))
    (classify (commonMarks rs)) (weights (commonMarks rs)) points

theorem membershipSize_correct (rs : Requirements) (hs : ∀ r ∈ rs, supported r.1 = true)
    (bound : Nat) (allowed : Fin (bound+2) → Bool) (points : List (ValOf ℚ)) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
      (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ∧
      allowed (Machine.lengthState bound s.length) = true ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (membershipSize rs bound allowed points).elim ⊤ (fun n => (n : ENat)) := by
  have he : {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
      (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ∧
      allowed (Machine.lengthState bound s.length) = true ∧
      ¬ ∃ point ∈ points, toVal point = v} =
      (membershipCell rs bound allowed).valueCell (classify (commonMarks rs)) points := by
    ext v
    simp only [Machine.valueCell,Set.mem_setOf_eq,membershipCell_correct rs hs bound allowed,and_assoc]
  rw [he]
  exact Machine.valueSize_correct _ _ (letters_complete _) _ _ (weights_correct (commonMarks rs)) points

/-- Parser admission is checked for every pattern; negative polarity cannot hide
unsupported syntax. -/
def parseRequirements : List (String × Bool) → Option Requirements
  | [] => some []
  | (source,positive)::rest => do
    let e ← parse source
    let rs ← parseRequirements rest
    pure ((e.branches,positive)::rs)

theorem parseRequirements_supported {sources : List (String × Bool)} {rs : Requirements}
    (h : parseRequirements sources = some rs) : ∀ r ∈ rs, supported r.1 = true := by
  induction sources generalizing rs with
  | nil =>
    simp only [parseRequirements,Option.some.injEq] at h
    subst rs
    simp
  | cons p rest ih =>
    rcases p with ⟨source,positive⟩
    cases hp : parse source with
    | none => simp [parseRequirements,hp] at h
    | some e =>
      cases hr : parseRequirements rest with
      | none => simp [parseRequirements,hp,hr] at h
      | some tail =>
        simp [parseRequirements,hp,hr] at h
        subst rs
        intro r hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact parse_supported hp
        · exact ih hr r hm


/-- The monitor boundary is derived from all length facets, including zero. -/
def lengthBound (bounds : List (Fin 3 × Nat)) : Nat :=
  bounds.foldr (fun b n => max b.2 n) 0

theorem le_lengthBound {bounds : List (Fin 3 × Nat)} {b : Fin 3 × Nat} (h : b ∈ bounds) :
    b.2 ≤ lengthBound bounds := by
  induction bounds with
  | nil => simp at h
  | cons c cs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def lengthTest (bounds : List (Fin 3 × Nat)) (n : Nat) : Bool :=
  bounds.all fun b => if b.1 = 0 then n == b.2 else if b.1 = 1 then decide (b.2 ≤ n) else decide (n ≤ b.2)

theorem lengthTest_correct (bounds : List (Fin 3 × Nat)) (n : Nat) :
    lengthTest bounds n = true ↔ ∀ b ∈ bounds, lengthRel b.1 n b.2 := by
  simp only [lengthTest,List.all_eq_true]
  apply forall_congr'; intro b
  apply forall_congr'; intro _
  simp only [lengthRel]
  split_ifs <;> simp

theorem saturated_lengths (bounds : List (Fin 3 × Nat)) (n : Nat) :
    lengthTest bounds (Machine.lengthState (lengthBound bounds) n).val = true ↔
      ∀ b ∈ bounds, lengthRel b.1 n b.2 := by
  rw [lengthTest_correct]
  apply forall_congr'; intro b
  apply forall_congr'; intro hb
  have hi := le_lengthBound hb
  simp only [Machine.lengthState,lengthRel]
  split_ifs <;> omega

def parsedSize (sources : List (String × Bool)) (bounds : List (Fin 3 × Nat))
    (points : List (ValOf ℚ)) : Option (Option Nat) :=
  (parseRequirements sources).map fun rs =>
    membershipSize rs (lengthBound bounds) (fun q => lengthTest bounds q.val) points

theorem parsedSize_correct {sources : List (String × Bool)} {rs : Requirements}
    (h : parseRequirements sources = some rs) (bounds : List (Fin 3 × Nat))
    (points : List (ValOf ℚ)) :
    ∃ answer, parsedSize sources bounds points = some answer ∧
      {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
        (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ∧
        (∀ b ∈ bounds, lengthRel b.1 s.length b.2) ∧
        ¬ ∃ point ∈ points, toVal point = v}.encard =
        answer.elim ⊤ (fun n => (n : ENat)) := by
  refine ⟨membershipSize rs (lengthBound bounds) (fun q => lengthTest bounds q.val) points,by simp [parsedSize,h],?_⟩
  have he := membershipSize_correct rs (parseRequirements_supported h) (lengthBound bounds)
    (fun q => lengthTest bounds q.val) points
  simpa only [saturated_lengths] using he

end ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.membershipCell_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.membershipSize_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.parseRequirements_supported
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.saturated_lengths
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.parsedSize_correct
