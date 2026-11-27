import ContextCalculus.OWL.Datatypes.FinitePatternSyntax

/-! A source-level semantics for the supported flat XSD fragment. The grammar
uses independent atom, branch and alternation productions. Unsupported source
expressions retain an arbitrary fallback reading and are never admitted here.
See XSD 1.1 Part 2, productions 64,65,72,73,74,84 and WildcardEsc. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading

/-- XML characters other than the metacharacters of XSD production 73. -/
def Normal (c : Char) : Prop := isXMLChar c = true ∧
  c ∉ ['.', '\\', '?', '*', '+', '{', '}', '(', ')', '|', '[', ']']

/-- XSD production 84, with its three control-character translations. -/
def SingleEscape (c a : Char) : Prop :=
  (c = 'n' ∧ a = '\n') ∨ (c = 'r' ∧ a = '\r') ∨ (c = 't' ∧ a = '\t') ∨
  (c ∈ ['\\', '|', '.', '?', '*', '+', '(', ')', '{', '}', '-', '[', ']', '^'] ∧ a = c)

inductive Atom : List Char → CharClass → Prop where
  | literal {c} : Normal c → Atom [c] (.literal c)
  | wildcard : Atom ['.'] .wildcard
  | escaped {c a} : SingleEscape c a → Atom ['\\',c] (.literal a)

inductive BranchSyntax : List Char → Branch → Prop where
  | empty : BranchSyntax [] []
  | cons {token source a p} : Atom token a → BranchSyntax source p →
      BranchSyntax (token ++ source) (a :: p)

inductive PatternSyntax : List Char → List Branch → Prop where
  | branch {source p} : BranchSyntax source p → PatternSyntax source [p]
  | alt {left right p ps} : BranchSyntax left p → PatternSyntax right ps →
      PatternSyntax (left ++ '|' :: right) (p :: ps)

theorem normal_iff (c : Char) : normal c = true ↔ Normal c := by
  simp [normal,isMeta,Normal]

theorem escape_iff (c a : Char) : escapeChar c = some a ↔ SingleEscape c a := by
  by_cases hn : c = 'n'
  · subst c; simp only [escapeChar,SingleEscape]; simp; exact eq_comm
  by_cases hr : c = 'r'
  · subst c; simp only [escapeChar,SingleEscape]; simp; exact eq_comm
  by_cases ht : c = 't'
  · subst c; simp only [escapeChar,SingleEscape]; simp; exact eq_comm
  simp [escapeChar,SingleEscape,hn,hr,ht]
  intro _; exact eq_comm

theorem atomClass_iff (c : Char) (a : CharClass) :
    atomClass c = some a ↔ (c = '.' ∧ a = .wildcard) ∨ (Normal c ∧ a = .literal c) := by
  by_cases hd : c = '.'
  · subst c; simp [atomClass,Normal]; exact eq_comm
  simp [atomClass,hd,normal_iff]
  intro _; exact eq_comm

theorem Atom.prepend_parse {token a} (ha : Atom token a)
    {rest : List Char} {p : Branch} {ps : List Branch}
    (hp : parseBranches rest = some (p :: ps)) :
    parseBranches (token ++ rest) = some ((a :: p) :: ps) := by
  cases ha with
  | @literal c h =>
    have hbar : c ≠ '|' := by intro he; subst he; simp [Normal] at h
    have hslash : c ≠ '\\' := by intro he; subst he; simp [Normal] at h
    have ha := (atomClass_iff c (.literal c)).2 (Or.inr ⟨h,rfl⟩)
    simp [parseBranches,hslash,ha,hp,prepend]
  | wildcard => simp [parseBranches,atomClass,hp,prepend]
  | escaped h => simp [parseBranches,(escape_iff _ _).2 h,hp,prepend]

theorem BranchSyntax.prepend_parse {source p} (h : BranchSyntax source p)
    {rest : List Char} {q : Branch} {qs : List Branch}
    (hr : parseBranches rest = some (q :: qs)) :
    parseBranches (source ++ rest) = some ((p ++ q) :: qs) := by
  induction h with
  | empty => simpa using hr
  | cons ha hb ih =>
    simpa only [List.append_assoc,List.cons_append] using ha.prepend_parse ih

theorem PatternSyntax.parse {source ps} (h : PatternSyntax source ps) :
    parseBranches source = some ps := by
  induction h with
  | branch hb => simpa only [List.append_nil] using hb.prepend_parse (rest := []) (q := []) (qs := []) (by rfl)
  | @alt left right p ps hb hp ih =>
    simpa only [List.append_nil] using hb.prepend_parse (rest := '|' :: right) (q := []) (qs := ps) (by simp [parseBranches,ih])

theorem PatternSyntax.prepend {source ps} (h : PatternSyntax source ps)
    {token a} (ha : Atom token a) : PatternSyntax (token ++ source) (prepend a ps) := by
  cases h with
  | branch hb => exact .branch (.cons ha hb)
  | alt hb hp => simpa only [List.append_assoc,prepend] using PatternSyntax.alt (.cons ha hb) hp

theorem parses_grammar {source ps} (h : Parses source ps) : PatternSyntax source ps := by
  induction h with
  | empty => exact .branch .empty
  | alt h ih => exact .alt .empty ih
  | escaped ha h ih => exact ih.prepend (.escaped ((escape_iff _ _).1 ha))
  | atom hbar hslash ha h ih =>
    rcases (atomClass_iff _ _).1 ha with ⟨rfl,rfl⟩ | ⟨hn,rfl⟩
    · exact ih.prepend .wildcard
    · exact ih.prepend (.literal hn)

theorem parseBranches_iff {source ps} :
    parseBranches source = some ps ↔ PatternSyntax source ps :=
  ⟨fun h => parses_grammar (parseBranches_sound h),PatternSyntax.parse⟩

/-- Denotation is defined from grammar derivations, not from parser output. -/
def Matches (source value : String) : Prop :=
  ∃ ps, PatternSyntax source.toList ps ∧ ∃ p ∈ ps, branchMatches p value.toList

def admitted (source : String) : Bool := (parse source).isSome

theorem admitted_iff (source : String) :
    admitted source = true ↔ ∃ ps, PatternSyntax source.toList ps := by
  cases hp : parseBranches source.toList <;>
    simp [admitted,parse,hp,← parseBranches_iff]

theorem Matches_of_parse {source : String} {e : Expr} (h : parse source = some e) (value : String) :
    Matches source value ↔ e.denote value.toList := by
  cases hp : parseBranches source.toList with
  | none => simp [parse,hp] at h
  | some ps =>
    simp [parse,hp] at h
    subst e
    rw [← Expr.branches_correct,branchesExpr_branches]
    simp [Matches,← parseBranches_iff,hp]

/-- Exact supported specialization; the meaning outside the admitted grammar is
left to the fallback, not replaced by false or exposed as an accepted answer. -/
def reading (fallback : String → String → Prop) (source value : String) : Prop :=
  if admitted source then Matches source value else fallback source value

theorem reading_of_parse (fallback : String → String → Prop) {source : String} {e : Expr}
    (h : parse source = some e) (value : String) :
    reading fallback source value ↔ e.denote value.toList := by
  simp only [reading,admitted,h,Option.isSome_some,ite_true]
  exact Matches_of_parse h value

theorem reading_unsupported (fallback : String → String → Prop) {source : String}
    (h : parse source = none) (value : String) :
    reading fallback source value ↔ fallback source value := by
  simp [reading,admitted,h]

/-- Existing interfaces are preserved; this is an explicitly named specialization. -/
noncomputable def datatypeMap (fallback : String → String → Prop) : OWL.DatatypeMap :=
  owl2MapP (reading fallback)

end ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.parseBranches_iff
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.admitted_iff
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.Matches_of_parse
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.reading_of_parse
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.reading_unsupported
