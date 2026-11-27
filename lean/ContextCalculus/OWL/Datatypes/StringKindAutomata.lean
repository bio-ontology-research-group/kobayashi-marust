import ContextCalculus.OWL.Datatypes.StringCharacterPartition
import ContextCalculus.OWL.Datatypes.FinitePatternCells
import ContextCalculus.OWL.Datatypes.StringSimpleLengthCounters

/-! Small automata for all seven actual untagged string kinds and their existing
seven profiles. A profile needs only two adjacent cumulative scanners. -/
namespace ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
open Length FiniteDFA
open XSDPattern.CellCompiler (allChars test_allChars)

def headTail {C : Type} (head rest : C → Bool) : Machine C where
  count := 3
  start := 0
  step q c := if q == 0 then (if head c then 1 else 2)
    else if q == 1 && rest c then 1 else 2
  accept q := q == 1

def headTailMeaning {C : Type} (head rest : C → Bool) (q : Fin 3) (w : List C) : Bool :=
  if q == 0 then match w with | [] => false | c::cs => head c && cs.all rest
  else if q == 1 then w.all rest else false

theorem headTail_fold {C : Type} (head rest : C → Bool) (w : List C) (q : Fin 3) :
    ((headTail head rest).accept (w.foldl (headTail head rest).step q)) = headTailMeaning head rest q w := by
  induction w generalizing q with
  | nil => fin_cases q <;> rfl
  | cons c w ih =>
    rw [List.foldl_cons,ih]
    fin_cases q <;> cases hh : head c <;> cases hr : rest c <;>
      simp [headTail,headTailMeaning,hh,hr]

theorem headTail_test {C : Type} (head rest : C → Bool) (w : List C) :
    (headTail head rest).test w = match w with | [] => false | c::cs => head c && cs.all rest := by
  change _ = headTailMeaning head rest 0 w
  exact headTail_fold head rest w 0

def tokenLetter (q : Fin 10) : Fin 3 :=
  if !normalized q then 0 else if space q then 1 else 2

theorem tokenLetter_correct (c : Char) : tokenLetter (classify c) = Token.xmlClassify c := by
  rw [tokenLetter,(classify_correct c).2.1,(classify_correct c).2.2.2.2.2.2.1]
  by_cases hx : isXMLChar c = true <;> by_cases hn : Token.normalizedChar c = true <;>
    simp [Token.xmlClassify,Token.classify,UnicodeCounts.normalizedXML,Token.normalizedChar] at * <;>
    simp_all

def languageLetter (q : Fin 10) : Fin 4 :=
  if alpha q then 0 else if digit q then 1 else if dash q then 2 else 3

theorem languageLetter_correct (c : Char) : languageLetter (classify c) = Language.classify c := by
  simp [languageLetter,(classify_correct c).2.2.2.2.1,
    (classify_correct c).2.2.2.2.2.1,(classify_correct c).2.2.2.2.2.2.2.1,Language.classify]

def xmlMachine : Machine (Fin 10) := allChars xml
def normalizedMachine : Machine (Fin 10) := allChars normalized
def tokenMachine : Machine (Fin 10) := ⟨4,0,(fun q c => Token.step q (tokenLetter c)),Token.accept⟩
def nmtokenMachine : Machine (Fin 10) := headTail nameChar nameChar
def nameMachine : Machine (Fin 10) := headTail nameStart nameChar
def ncnameMachine : Machine (Fin 10) := headTail (fun q => nameStart q && !colon q) (fun q => nameChar q && !colon q)
def languageMachine : Machine (Fin 10) := ⟨19,0,(fun q c => Language.step q (languageLetter c)),Language.accept⟩

theorem xmlMachine_correct (s : String) : xmlMachine.stringTest classify s = xmlString s := by
  simp [xmlMachine,Machine.stringTest,test_allChars,List.all_map,Function.comp_def,(classify_correct _).1,xmlString]

theorem normalizedMachine_correct (s : String) :
    normalizedMachine.stringTest classify s = (xmlString s && isNormalizedX s.toList) := by
  simp only [normalizedMachine,Machine.stringTest,test_allChars,List.all_map,Function.comp_def]
  simp_rw [(classify_correct _).2.1]
  apply Bool.eq_iff_iff.2
  simp [UnicodeCounts.normalizedXML,xmlString,isNormalizedX,List.all_eq_true,forall_and]

theorem tokenMachine_correct (s : String) :
    tokenMachine.stringTest classify s = (xmlString s && isTokenX s.toList) := by
  simp only [tokenMachine,Machine.stringTest,Machine.test,Machine.run,List.foldl_map]
  simp_rw [tokenLetter_correct]
  exact Token.xml_token_correct s.toList

theorem languageMachine_correct (s : String) :
    languageMachine.stringTest classify s = (xmlString s && Parse.isLanguageTag s.toList) := by
  simp only [languageMachine,Machine.stringTest,Machine.test,Machine.run,List.foldl_map]
  simp_rw [languageLetter_correct]
  rw [Language.language_correct]
  exact (xml_conj_redundant language_xml s).symm

theorem nmtokenMachine_correct (s : String) :
    nmtokenMachine.stringTest classify s = (xmlString s && isNmtokenX s.toList) := by
  rw [xml_conj_redundant nmtoken_xml]
  simp only [nmtokenMachine,Machine.stringTest,headTail_test]
  cases hs : s.toList with
  | nil => rfl
  | cons c cs => simp [List.all_map,Function.comp_def,(classify_correct _).2.2.1,isNmtokenX]

theorem nameMachine_correct (s : String) :
    nameMachine.stringTest classify s = (xmlString s && isNameX s.toList) := by
  rw [xml_conj_redundant name_xml_list]
  simp only [nameMachine,Machine.stringTest,headTail_test]
  cases hs : s.toList with
  | nil => rfl
  | cons c cs => simp [List.all_map,Function.comp_def,(classify_correct _).2.2.1,
      (classify_correct _).2.2.2.1,isNameX]

theorem ncnameMachine_correct (s : String) :
    ncnameMachine.stringTest classify s = (xmlString s && isNCNameX s.toList) := by
  rw [xml_conj_redundant ncname_xml_list,ncname_headTail]
  simp only [ncnameMachine,Machine.stringTest,headTail_test]
  cases hs : s.toList with
  | nil => rfl
  | cons c cs => simp [List.all_map,Function.comp_def,(classify_correct _).2.2.1,
      (classify_correct _).2.2.2.1,(classify_correct _).2.2.2.2.2.2.2.2,Length.headTail,bne_eq]

/-- Cumulative kind zero is xsd:string; kind seven is empty. -/
def cumulativeMachine (level : Fin 8) : Machine (Fin 10) :=
  match level.val with
  | 0 => xmlMachine
  | 1 => normalizedMachine
  | 2 => tokenMachine
  | 3 => nmtokenMachine
  | 4 => nameMachine
  | 5 => ncnameMachine
  | 6 => languageMachine
  | _ => ⟨1,0,(fun _ _ => 0),(fun _ => false)⟩

theorem cumulativeMachine_correct (level : Fin 8) (s : String) :
    (cumulativeMachine level).stringTest classify s =
      (xmlString s && decide (level.val ≤ (profile s.toList).val)) := by
  have h0 := congrFun (signature_profile s.toList) (0 : Fin 6)
  have h1 := congrFun (signature_profile s.toList) (1 : Fin 6)
  have h2 := congrFun (signature_profile s.toList) (2 : Fin 6)
  have h3 := congrFun (signature_profile s.toList) (3 : Fin 6)
  have h4 := congrFun (signature_profile s.toList) (4 : Fin 6)
  have h5 := congrFun (signature_profile s.toList) (5 : Fin 6)
  simp only [signature,mask] at h0 h1 h2 h3 h4 h5
  have hp := (profile s.toList).isLt
  fin_cases level <;>
    simp only [cumulativeMachine] <;>
    (try simp only [xmlMachine_correct,normalizedMachine_correct,tokenMachine_correct,
      nmtokenMachine_correct,nameMachine_correct,ncnameMachine_correct,languageMachine_correct,
      h0,h1,h2,h3,h4,h5]) <;>
    simp [Nat.succ_le_iff,Machine.stringTest,Machine.test,show ¬7 ≤ (profile s.toList).val by omega] <;> rfl

/-- The cumulative scanners recognize the existing six refined map kinds. -/
theorem cumulativeMachine_kindSem (i : Fin 6) (s : String) :
    (cumulativeMachine ⟨i.val+1,by omega⟩).stringTest classify s = true ↔
      kindSem (kindAt i) (.str s none) := by
  rw [cumulativeMachine_correct,signature_kindSem]
  have hi := congrFun (signature_profile s.toList) i
  rw [hi]
  simp [mask]

theorem xmlMachine_kindSem (s : String) :
    xmlMachine.stringTest classify s = true ↔ kindSem .string (.str s none) := by
  simp [xmlMachine_correct,kindSem,strSem]

def profileMachine (level : Fin 7) : Machine (Fin 10) :=
  Machine.combine (· && ·) (cumulativeMachine ⟨level.val,by omega⟩)
    (cumulativeMachine ⟨level.val+1,by omega⟩).negate

theorem profileMachine_correct (level : Fin 7) (s : String) :
    (profileMachine level).stringTest classify s =
      (xmlString s && decide (profile s.toList = level)) := by
  change Machine.test _ (s.toList.map classify) = _
  simp only [profileMachine,Machine.test_combine,Machine.test_negate]
  change ((cumulativeMachine _).stringTest classify s && !(cumulativeMachine _).stringTest classify s) = _
  rw [cumulativeMachine_correct,cumulativeMachine_correct]
  by_cases hx : xmlString s = true
  · apply Bool.eq_iff_iff.2
    simp [hx,Fin.ext_iff]
    omega
  · have hf : xmlString s = false := Bool.eq_false_iff.mpr hx
    simp [hf]

end ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.cumulativeMachine_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.profileMachine_correct

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.cumulativeMachine_kindSem
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.xmlMachine_kindSem
