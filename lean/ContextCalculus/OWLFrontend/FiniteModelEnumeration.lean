import ContextCalculus.OWLFrontend.FiniteModelVocabulary

/-!
Exhaustive, short-circuit enumeration of finite object interpretations.
The recursion holds one assignment at a time; it never constructs the list
of all tables. Its bound is the exact finite table size, with no search fuel.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.OWL

/-- Visit every function on `Fin k`, branching over its possible values.
Only the branch choices, not the exponentially many functions, are listed. -/
def anyFunction {α : Type} (values : List α) :
    (k : Nat) → ((Fin k → α) → Bool) → Bool
  | 0, p => p Fin.elim0
  | k + 1, p => values.any fun a => anyFunction values k fun f => p (Fin.cases a f)

theorem anyFunction_exact {α : Type} (values : List α) (hall : ∀ a, a ∈ values)
    (k : Nat) (p : (Fin k → α) → Bool) :
    anyFunction values k p = true ↔ ∃ f, p f = true := by
  induction k with
  | zero =>
      constructor
      · exact fun h => ⟨Fin.elim0, h⟩
      · rintro ⟨f, hf⟩
        have he : f = Fin.elim0 := by funext i; exact Fin.elim0 i
        simpa only [anyFunction, ← he] using hf
  | succ k ih =>
      simp only [anyFunction, List.any_eq_true, ih]
      constructor
      · rintro ⟨a, _, f, hf⟩
        exact ⟨Fin.cases a f, hf⟩
      · rintro ⟨f, hf⟩
        refine ⟨f 0, hall _, fun i => f i.succ, ?_⟩
        have he : Fin.cases (f 0) (fun i => f i.succ) = f := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        simpa only [he] using hf

/-- A finite keyed table, extended to all keys by a specified default. -/
def table {α β : Type} [DecidableEq α] :
    (keys : List α) → (Fin keys.length → β) → β → α → β
  | [], _, d, _ => d
  | a :: keys, f, d, x => if x = a then f 0 else table keys (fun i => f i.succ) d x

/-- Sampling a total function and looking it up preserves all listed keys.
This does not require distinct keys: repeated samples have the same value. -/
theorem table_sample {α β : Type} [DecidableEq α] (keys : List α)
    (f : α → β) (d : β) :
    ∀ x ∈ keys, table keys (fun i => f (keys.get i)) d x = f x := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
      intro x hx
      by_cases he : x = a
      · subst x; simp [table]
      · have hx' : x ∈ keys := (List.mem_cons.mp hx).resolve_left he
        simpa only [table, he, ↓reduceIte, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ] using ih x hx'

def Vocabulary.classCells (V : Vocabulary) (n : Nat) : List (IRI × Fin n) :=
  V.classes.flatMap fun a => (List.finRange n).map fun x => (a, x)

def Vocabulary.roleCells (V : Vocabulary) (n : Nat) : List (IRI × (Fin n × Fin n)) :=
  V.roles.flatMap fun r => (List.finRange n).flatMap fun x =>
    (List.finRange n).map fun y => (r, (x, y))

theorem Vocabulary.mem_classCells {V : Vocabulary} {n : Nat} {a : IRI}
    (ha : a ∈ V.classes) (x : Fin n) : (a, x) ∈ V.classCells n := by
  simp only [classCells, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, x, List.mem_finRange x, rfl⟩

theorem Vocabulary.mem_roleCells {V : Vocabulary} {n : Nat} {r : IRI}
    (hr : r ∈ V.roles) (x y : Fin n) : (r, (x, y)) ∈ V.roleCells n := by
  simp only [roleCells, List.mem_flatMap, List.mem_map]
  exact ⟨r, hr, x, List.mem_finRange x, y, List.mem_finRange y, rfl⟩

/-- Three finite vectors determine a total interpretation of a nonempty domain.
Defaults apply only to symbols outside the vocabulary. -/
def fromTables (V : Vocabulary) (n : Nat)
    (c : Fin (V.classCells (n + 1)).length → Bool)
    (r : Fin (V.roleCells (n + 1)).length → Bool)
    (i : Fin V.individuals.length → Fin (n + 1)) : FiniteInterpretation (n + 1) where
  cls a x := table (V.classCells (n + 1)) c false (a, x)
  role a x y := table (V.roleCells (n + 1)) r false (a, (x, y))
  ind a := table V.individuals i 0 a

def sampleClasses (V : Vocabulary) {n : Nat} (I : FiniteInterpretation (n + 1))
    (i : Fin (V.classCells (n + 1)).length) : Bool :=
  let cell := (V.classCells (n + 1)).get i
  I.cls cell.1 cell.2

def sampleRoles (V : Vocabulary) {n : Nat} (I : FiniteInterpretation (n + 1))
    (i : Fin (V.roleCells (n + 1)).length) : Bool :=
  let cell := (V.roleCells (n + 1)).get i
  I.role cell.1 cell.2.1 cell.2.2

def sampleIndividuals (V : Vocabulary) {n : Nat} (I : FiniteInterpretation (n + 1))
    (i : Fin V.individuals.length) : Fin (n + 1) := I.ind (V.individuals.get i)

theorem fromTables_sample_agrees (V : Vocabulary) {n : Nat}
    (I : FiniteInterpretation (n + 1)) :
    V.Agrees (fromTables V n (sampleClasses V I) (sampleRoles V I) (sampleIndividuals V I)) I := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    funext x
    exact table_sample (V.classCells (n + 1)) (fun p => I.cls p.1 p.2) false
      (a, x) (V.mem_classCells ha x)
  · intro r hr
    funext x y
    exact table_sample (V.roleCells (n + 1)) (fun p => I.role p.1 p.2.1 p.2.2) false
      (r, (x, y)) (V.mem_roleCells hr x y)
  · intro a ha
    exact table_sample V.individuals I.ind 0 a ha

/-- Exhaust all finite tables at a fixed positive domain size. -/
def anyInterpretation (V : Vocabulary) (n : Nat)
    (p : FiniteInterpretation (n + 1) → Bool) : Bool :=
  anyFunction [false, true] (V.classCells (n + 1)).length fun c =>
  anyFunction [false, true] (V.roleCells (n + 1)).length fun r =>
  anyFunction (List.finRange (n + 1)) V.individuals.length fun i =>
    p (fromTables V n c r i)

/-- Finite-table enumeration loses no interpretation for a predicate depending
only on the selected vocabulary. Arbitrary names outside it need not be enumerated. -/
theorem anyInterpretation_exact (V : Vocabulary) (n : Nat)
    (p : FiniteInterpretation (n + 1) → Bool)
    (hp : ∀ I J, V.Agrees I J → p I = p J) :
    anyInterpretation V n p = true ↔ ∃ I, p I = true := by
  have hb : ∀ b : Bool, b ∈ [false, true] := by intro b; cases b <;> simp
  simp only [anyInterpretation, anyFunction_exact _ hb,
    anyFunction_exact _ List.mem_finRange]
  constructor
  · rintro ⟨c, r, i, h⟩
    exact ⟨fromTables V n c r i, h⟩
  · rintro ⟨I, hI⟩
    refine ⟨sampleClasses V I, sampleRoles V I, sampleIndividuals V I, ?_⟩
    rw [hp _ I (fromTables_sample_agrees V I)]
    exact hI

#print axioms anyFunction_exact
#print axioms table_sample
#print axioms fromTables_sample_agrees
#print axioms anyInterpretation_exact

end ContextCalculus.OWLFrontend.FiniteCover
