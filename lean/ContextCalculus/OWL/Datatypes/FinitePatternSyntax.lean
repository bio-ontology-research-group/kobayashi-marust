import ContextCalculus.OWL.Datatypes.FinitePatternAutomaton

/-! Compositional finite-pattern expressions and a checked parser for literals,
wildcard, single-character escapes, concatenation and alternation. Quantifiers,
groups, bracket classes and category escapes are deliberately not parsed here. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern

inductive Expr where
  | zero : Expr
  | epsilon : Expr
  | atom : CharClass → Expr
  | alt : Expr → Expr → Expr
  | seq : Expr → Expr → Expr
  deriving DecidableEq, Repr

def Expr.denote : Expr → List Char → Prop
  | .zero, _ => False
  | .epsilon, w => w = []
  | .atom a, w => ∃ c, w = [c] ∧ a.test c = true
  | .alt a b, w => a.denote w ∨ b.denote w
  | .seq a b, w => ∃ u v, w = u ++ v ∧ a.denote u ∧ b.denote v

def Expr.branches : Expr → Finset Branch
  | .zero => ∅
  | .epsilon => {[]}
  | .atom a => {[a]}
  | .alt a b => a.branches ∪ b.branches
  | .seq a b => a.branches.biUnion fun p => b.branches.image (p ++ ·)

theorem branchMatches_append (p q : Branch) (w : List Char) :
    branchMatches (p ++ q) w ↔
      ∃ u v, w = u ++ v ∧ branchMatches p u ∧ branchMatches q v := by
  induction p generalizing w with
  | nil => simp [branchMatches]
  | cons a p ih =>
    constructor
    · rintro ⟨c, rest, rfl, hc, hr⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := (ih rest).1 hr
      exact ⟨c :: u, v, rfl, ⟨c, u, rfl, hc, hu⟩, hv⟩
    · rintro ⟨u, v, rfl, ⟨c, rest, rfl, hc, hr⟩, hv⟩
      exact ⟨c, rest ++ v, rfl, hc, (ih _).2 ⟨rest, v, rfl, hr, hv⟩⟩

theorem Expr.branches_correct (e : Expr) (w : List Char) :
    (∃ p ∈ e.branches, branchMatches p w) ↔ e.denote w := by
  induction e generalizing w with
  | zero => simp [branches, denote]
  | epsilon => simp [branches, denote, branchMatches]
  | atom a => simp [branches, denote, branchMatches]
  | alt a b ia ib => simpa [branches, denote, or_and_right, exists_or] using or_congr (ia w) (ib w)
  | seq a b ia ib =>
    simp only [branches, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, hw⟩
      obtain ⟨u, v, he, hu, hv⟩ := (branchMatches_append p q w).1 hw
      exact ⟨u, v, he, (ia u).1 ⟨p, hp, hu⟩, (ib v).1 ⟨q, hq, hv⟩⟩
    · rintro ⟨u, v, he, hu, hv⟩
      obtain ⟨p, hp, hpu⟩ := (ia u).2 hu
      obtain ⟨q, hq, hqv⟩ := (ib v).2 hv
      exact ⟨p ++ q, ⟨p, hp, q, hq, rfl⟩,
        (branchMatches_append p q w).2 ⟨u, v, he, hpu, hqv⟩⟩

theorem Expr.compile_correct (e : Expr) (w : List Char) :
    w ∈ (compile e.branches).accepts ↔ e.denote w :=
  (XSDPattern.compile_correct e.branches w).trans (e.branches_correct w)

/-- XML Schema metacharacters, unlike Perl, do not include caret or dollar. -/
def isMeta (c : Char) : Bool :=
  ['.', '\\', '?', '*', '+', '{', '}', '(', ')', '|', '[', ']'].contains c

def normal (c : Char) : Bool := isXMLChar c && !isMeta c

def atomClass (c : Char) : Option CharClass :=
  if c == '.' then some .wildcard else if normal c then some (.literal c) else none

def escapeChar (c : Char) : Option Char :=
  if c == 'n' then some '\n' else
  if c == 'r' then some '\r' else
  if c == 't' then some '\t' else
  if ['\\', '|', '.', '?', '*', '+', '(', ')', '{', '}', '-', '[', ']', '^'].contains c
    then some c else none

def prepend (a : CharClass) : List Branch → List Branch
  | [] => [[a]]
  | p :: ps => (a :: p) :: ps

def parseBranches : List Char → Option (List Branch)
  | [] => some [[]]
  | '|' :: rest => (List.cons []) <$> parseBranches rest
  | '\\' :: [] => none
  | '\\' :: c :: rest => do
    let a ← escapeChar c
    let ps ← parseBranches rest
    pure (prepend (.literal a) ps)
  | c :: rest => do
    let a ← atomClass c
    let ps ← parseBranches rest
    pure (prepend a ps)

/-- Inductive grammar for exactly the supported flat syntax. -/
inductive Parses : List Char → List Branch → Prop where
  | empty : Parses [] [[]]
  | alt {s ps} : Parses s ps → Parses ('|' :: s) ([] :: ps)
  | escaped {c a s ps} : escapeChar c = some a → Parses s ps →
      Parses ('\\' :: c :: s) (prepend (.literal a) ps)
  | atom {c a s ps} : c ≠ '|' → c ≠ '\\' → atomClass c = some a → Parses s ps →
      Parses (c :: s) (prepend a ps)

theorem parseBranches_sound {s : List Char} {ps : List Branch}
    (h : parseBranches s = some ps) : Parses s ps := by
  induction s using parseBranches.induct generalizing ps with
  | case1 =>
    simp only [parseBranches, Option.some.injEq] at h
    subst ps
    exact .empty
  | case2 rest ih =>
    cases hq : parseBranches rest with
    | none => simp [parseBranches, hq] at h
    | some qs =>
      simp [parseBranches, hq] at h
      subst ps
      exact .alt (ih hq)
  | case3 => simp [parseBranches] at h
  | case4 c rest ih =>
    cases ha : escapeChar c with
    | none => simp [parseBranches, ha] at h
    | some a =>
      cases hq : parseBranches rest with
      | none => simp [parseBranches, ha, hq] at h
      | some qs =>
        simp [parseBranches, ha, hq] at h
        subst ps
        exact .escaped ha (ih hq)
  | case5 c rest hbar hslashNil hslashCons ih =>
    have hslash : c ≠ '\\' := by
      intro hc
      cases rest with
      | nil => exact hslashNil hc rfl
      | cons d tail => exact hslashCons d tail hc rfl
    cases ha : atomClass c with
    | none => simp [parseBranches, hbar, hslash, ha] at h
    | some a =>
      cases hq : parseBranches rest with
      | none => simp [parseBranches, hbar, hslash, ha, hq] at h
      | some qs =>
        simp [parseBranches, hbar, hslash, ha, hq] at h
        subst ps
        exact .atom hbar hslash ha (ih hq)

theorem parseBranches_complete {s : List Char} {ps : List Branch}
    (h : Parses s ps) : parseBranches s = some ps := by
  induction h with
  | empty => rfl
  | alt h ih => simp [parseBranches, ih]
  | escaped ha h ih => simp [parseBranches, ha, ih]
  | atom hbar hslash ha h ih => simp [parseBranches, hbar, hslash, ha, ih]

def branchExpr : Branch → Expr
  | [] => .epsilon
  | a :: p => .seq (.atom a) (branchExpr p)

def branchesExpr : List Branch → Expr
  | [] => .zero
  | p :: ps => .alt (branchExpr p) (branchesExpr ps)

@[simp] theorem branchExpr_branches (p : Branch) : (branchExpr p).branches = {p} := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [branchExpr, Expr.branches, ih]

@[simp] theorem branchesExpr_branches (ps : List Branch) :
    (branchesExpr ps).branches = ps.toFinset := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [branchesExpr, Expr.branches, ih]

def parse (source : String) : Option Expr := branchesExpr <$> parseBranches source.toList

theorem parse_compile_correct {source : String} {e : Expr} (h : parse source = some e) :
    ∃ ps, Parses source.toList ps ∧
      ∀ w, w ∈ (compile e.branches).accepts ↔ ∃ p ∈ ps, branchMatches p w := by
  cases hp : parseBranches source.toList with
  | none => simp [parse, hp] at h
  | some ps =>
    simp [parse, hp] at h
    subst e
    refine ⟨ps, parseBranches_sound hp, ?_⟩
    intro w
    simp [XSDPattern.compile_correct]

def matchB (e : Expr) (value : String) : Bool :=
  decide ((compile e.branches).eval value.toList ∈ (compile e.branches).accept)

theorem matchB_correct (e : Expr) (value : String) :
    matchB e value = true ↔ e.denote value.toList := by
  simp only [matchB, decide_eq_true_eq]
  exact e.compile_correct value.toList

def parseMatch (source value : String) : Option Bool :=
  (parse source).map (matchB · value)

theorem parseMatch_iff (source value : String) :
    parseMatch source value = some true ↔
      ∃ e, parse source = some e ∧ e.denote value.toList := by
  simp only [parseMatch, Option.map_eq_some_iff, matchB_correct]

end ContextCalculus.OWL.Datatypes.XSDPattern

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.Expr.compile_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parseBranches_sound
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parseBranches_complete

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parse_compile_correct

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.parseMatch_iff
