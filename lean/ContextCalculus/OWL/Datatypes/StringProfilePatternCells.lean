import ContextCalculus.OWL.Datatypes.StringPatternPartition
import ContextCalculus.OWL.Datatypes.StringKindAutomata
import ContextCalculus.OWL.Datatypes.FinitePatternLengthBound
import ContextCalculus.OWL.Datatypes.FiniteDFABoundedValues

/-! Refine the existing seven string profiles by finite-pattern membership and
length facets, with exact interpreted-value exclusions. No production datatype
map or oracle is changed by this compiler foundation. -/
namespace ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
open Length FiniteDFA XSDPattern.CellCompiler

def relabel {A C : Type} (M : Machine C) (f : A → C) : Machine A :=
  { M with step := fun q a => M.step q (f a) }

theorem relabel_test {A C : Type} (M : Machine C) (f : A → C) (w : List A) :
    (relabel M f).test w = M.test (w.map f) := by
  simp [relabel,Machine.test,Machine.run,List.foldl_map]

def compileProfile (rs : Requirements) (level : Fin 7) (bounds : List (Fin 3 × Nat)) :
    Machine (Letter (commonMarks rs)) :=
  Machine.combine (· && ·)
    (relabel (profileMachine level) (coarse (commonMarks rs)))
    (Machine.combine (· && ·)
      (relabel (allPatterns (commonMarks rs) rs) (patternLetter (commonMarks rs)))
      (Machine.lengths (lengthBound bounds) (fun q => lengthTest bounds q.val)))

theorem compileProfile_correct (rs : Requirements) (hs : ∀ r ∈ rs, XSDPattern.supported r.1 = true)
    (level : Fin 7) (bounds : List (Fin 3 × Nat)) (s : String) :
    (compileProfile rs level bounds).stringTest (classifyLetter (commonMarks rs)) s = true ↔
      xmlString s = true ∧ profile s.toList = level ∧
      (∀ r ∈ rs, s ∈ XSDPattern.stringLanguage r.1 ↔ r.2 = true) ∧
      (∀ b ∈ bounds, lengthRel b.1 s.length b.2) := by
  simp only [compileProfile,Machine.stringTest,Machine.test_combine,Bool.and_eq_true,
    relabel_test,Machine.test_lengths,List.length_map,List.map_map,Function.comp_def]
  simp_rw [coarse_correct,patternLetter_correct]
  have hp := profileMachine_correct level s
  have hr := allPatterns_correct (commonMarks rs) rs (commonMarks_good rs hs)
    (by simp [commonMarks]) (by simp [commonMarks]) s
  change (_ = true) ∧ (_ = true) ∧ _ ↔ _
  rw [show (profileMachine level).test (s.toList.map classify) =
      (xmlString s && decide (profile s.toList = level)) from hp]
  rw [show (allPatterns (commonMarks rs) rs).test (s.toList.map (XSDPattern.classify (commonMarks rs))) = true ↔
    (∀ r ∈ rs, s ∈ XSDPattern.stringLanguage r.1 ↔ r.2 = true) from hr]
  simp only [Bool.and_eq_true,decide_eq_true_eq,saturated_lengths,and_assoc,String.length_toList]

def profileSize (rs : Requirements) (level : Fin 7) (bounds : List (Fin 3 × Nat))
    (points : List (ValOf ℚ)) : Option Nat :=
  let M := compileProfile rs level bounds
  match finiteBound rs bounds with
  | some n => some (M.boundedValueSize (letters (commonMarks rs))
      (classifyLetter (commonMarks rs)) (letterWeights (commonMarks rs)) n points)
  | none => M.valueSize (letters (commonMarks rs))
      (classifyLetter (commonMarks rs)) (letterWeights (commonMarks rs)) points

theorem profileSize_eq (rs : Requirements) (hs : ∀ r ∈ rs, XSDPattern.supported r.1 = true)
    (level : Fin 7) (bounds : List (Fin 3 × Nat)) (points : List (ValOf ℚ)) :
    profileSize rs level bounds points =
      (compileProfile rs level bounds).valueSize (letters (commonMarks rs))
        (classifyLetter (commonMarks rs)) (letterWeights (commonMarks rs)) points := by
  unfold profileSize
  cases hb : finiteBound rs bounds with
  | none => rfl
  | some n =>
    apply Machine.boundedValueSize_eq _ _ (letters_complete _) _ _ (letterWeights_correct _)
    intro s h
    obtain ⟨_,_,hr,hl⟩ := (compileProfile_correct rs hs level bounds s).1 h
    exact finiteBound_correct rs bounds hb s hr hl

theorem profileSize_correct (rs : Requirements) (hs : ∀ r ∈ rs, XSDPattern.supported r.1 = true)
    (level : Fin 7) (bounds : List (Fin 3 × Nat)) (points : List (ValOf ℚ)) :
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      (∀ r ∈ rs, s ∈ XSDPattern.stringLanguage r.1 ↔ r.2 = true) ∧
      (∀ b ∈ bounds, lengthRel b.1 s.length b.2) ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (profileSize rs level bounds points).elim ⊤ (fun n => (n : ENat)) := by
  have he : {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      (∀ r ∈ rs, s ∈ XSDPattern.stringLanguage r.1 ↔ r.2 = true) ∧
      (∀ b ∈ bounds, lengthRel b.1 s.length b.2) ∧
      ¬ ∃ point ∈ points, toVal point = v} =
      (compileProfile rs level bounds).valueCell (classifyLetter (commonMarks rs)) points := by
    ext v
    simp only [Machine.valueCell,Set.mem_setOf_eq,compileProfile_correct rs hs level bounds,and_assoc]
  rw [he,profileSize_eq rs hs]
  exact Machine.valueSize_correct _ _ (letters_complete _) _ _ (letterWeights_correct _) points

/-- With no patterns, exact-length cells agree with the existing production
string-profile count, including interpreted literal removal. -/
theorem profileSize_fixed (level : Fin 7) (n : Nat) (points : List (ValOf ℚ)) :
    profileSize [] level [(0,n)] points = some (fixedSize points level n) := by
  have hp := profileSize_correct [] (by simp) level [(0,n)] points
  simp only [List.not_mem_nil,IsEmpty.forall_iff,forall_const,true_and,List.mem_singleton,
    forall_eq,lengthRel,Fin.isValue,ite_true] at hp
  have he := fixed_encard points level n
  have hc := hp.symm.trans he
  cases ha : profileSize [] level [(0,n)] points <;> simp_all

def parsedProfileSize (sources : List (String × Bool)) (level : Fin 7)
    (bounds : List (Fin 3 × Nat)) (points : List (ValOf ℚ)) : Option (Option Nat) :=
  (parseRequirements sources).map fun rs => profileSize rs level bounds points

theorem parsedProfileSize_correct {sources : List (String × Bool)} {rs : Requirements}
    (h : parseRequirements sources = some rs) (level : Fin 7) (bounds : List (Fin 3 × Nat))
    (points : List (ValOf ℚ)) :
    parsedProfileSize sources level bounds points = some (profileSize rs level bounds points) ∧
    {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
      (∀ r ∈ rs, s ∈ XSDPattern.stringLanguage r.1 ↔ r.2 = true) ∧
      (∀ b ∈ bounds, lengthRel b.1 s.length b.2) ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (profileSize rs level bounds points).elim ⊤ (fun n => (n : ENat)) := by
  exact ⟨by simp [parsedProfileSize,h],profileSize_correct rs (parseRequirements_supported h) level bounds points⟩

end ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.compileProfile_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_fixed
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.parsedProfileSize_correct

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_eq
