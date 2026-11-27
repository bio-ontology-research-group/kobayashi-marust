import ContextCalculus.SROIQ.FiniteAutomatonEncoding
import ContextCalculus.SRIQN.NormalForm

/-! Sparse numeric names for the generic finite-automaton encoding.
Old names retain the initial Fin n segment. Only state predicates used by
source universal clauses are numbered. One unused last index makes the map
total even for names not occurring in the encoding or empty signatures. -/
namespace ContextCalculus.SROIQ.FiniteAutomaton.Numeric
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology satClause models)
open Proc (RT)
variable {n m : Nat} {State D : Type} [DecidableEq State]

def pairs (O : Ontology (Fin n) (Fin m)) (M : Family m State) : List (Query n m × State) :=
  (universals O).flatMap fun q => M.states.map (q,·)

def extra (O : Ontology (Fin n) (Fin m)) (M : Family m State) : Nat := (pairs O M).length + 1

def code (O : Ontology (Fin n) (Fin m)) (M : Family m State) :
    Name n m State → Fin (n + extra O M)
  | .inl a => Fin.castAdd _ a
  | .inr p => Fin.natAdd n ⟨(pairs O M).idxOf p, Nat.lt_succ_of_le (List.idxOf_le_length)⟩

def Supported (O : Ontology (Fin n) (Fin m)) (M : Family m State) : Name n m State → Prop
  | .inl _ => True
  | .inr p => p ∈ pairs O M

def clauseNames {C R : Type} : Clause C R → List C
  | .gci body head => body ++ head
  | .exRight a _ b | .allRight a _ b | .atLeast a _ _ b | .atMost a _ _ b => [a,b]
  | .chain _ _ => []

theorem fresh_supported {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    {q : Query n m} (hq : q ∈ universals O) (s : State) : Supported O M (.inr (q,s)) :=
  List.mem_flatMap.2 ⟨q,hq,List.mem_map.2 ⟨s,M.complete s,rfl⟩⟩

theorem encoded_supported (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    {cl : Clause (Name n m State) (Fin m)} (hcl : cl ∈ FiniteAutomaton.encode O M) :
    ∀ X ∈ clauseNames cl, Supported O M X := by
  rcases List.mem_append.1 hcl with hcl | hcl
  · obtain ⟨old,_,he⟩ := List.mem_filterMap.1 hcl
    cases old <;> simp only [lift,Option.some.injEq] at he
    all_goals first
      | (subst he; simp [clauseNames,Supported])
      | (split_ifs at he; simp only [Option.some.injEq] at he; subst he; simp [clauseNames])
  · obtain ⟨q,hq,hcl⟩ := List.mem_flatMap.1 hcl
    simp only [queryClauses,List.mem_cons,List.mem_flatMap] at hcl
    rcases hcl with rfl | ⟨s,_,hcl⟩
    · intro X hX
      simp only [clauseNames,List.mem_append,List.mem_singleton] at hX
      rcases hX with rfl | rfl
      · trivial
      · exact fresh_supported hq _
    · simp only [stateClauses,List.mem_append,List.mem_map] at hcl
      rcases hcl with hcl | ⟨R,_,rfl⟩
      · split_ifs at hcl
        swap
        · simp at hcl
        simp only [List.mem_singleton] at hcl
        subst hcl
        intro X hX
        simp only [clauseNames,List.mem_append,List.mem_singleton] at hX
        rcases hX with rfl | rfl
        · exact fresh_supported hq _
        · trivial
      · intro X hX
        simp only [clauseNames,List.mem_cons,List.not_mem_nil,or_false] at hX
        rcases hX with rfl | rfl <;> exact fresh_supported hq _

def upNames (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Name n m State) (Fin m)) : Interp D (Fin (n + extra O M)) (Fin m) where
  c := Fin.addCases (fun a => I.c (.inl a)) (fun j =>
    if h : j.val < (pairs O M).length then I.c (.inr ((pairs O M)[j.val])) else fun _ => False)
  r := I.r

def downNames (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (J : Interp D (Fin (n + extra O M)) (Fin m)) : Interp D (Name n m State) (Fin m) :=
  SRIQN.pull J (code O M)

theorem upNames_rt (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Name n m State) (Fin m)) (R : RT m) : (upNames O M I).rt R = I.rt R := by
  cases R <;> rfl

theorem upNames_path (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Name n m State) (Fin m)) :
    ∀ w x y, (upNames O M I).path w x y ↔ I.path w x y
  | [],_,_ => Iff.rfl
  | R::w,x,y => by simp only [Interp.path,upNames_rt,upNames_path O M I w]

theorem upNames_code (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Name n m State) (Fin m)) {X : Name n m State} (h : Supported O M X) (x : D) :
    (upNames O M I).c (code O M X) x ↔ I.c X x := by
  cases X with
  | inl a => simp [upNames,code]
  | inr p =>
    have hp : (pairs O M).idxOf p < (pairs O M).length := List.idxOf_lt_length_of_mem h
    simp only [upNames,code]
    rw [Fin.addCases_right]
    simp [hp,List.getElem_idxOf]

private theorem sat_upNames (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Name n m State) (Fin m)) (cl : Clause (Name n m State) (Fin m))
    (hc : ∀ X ∈ clauseNames cl, Supported O M X) :
    satClause (upNames O M I) (SRIQN.mapC (code O M) cl) ↔ satClause I cl := by
  cases cl with
  | gci body head =>
    constructor
    · intro hs x hx
      obtain ⟨Y,hY,hYx⟩ := hs x (fun Y hY => by
        obtain ⟨X,hX,rfl⟩ := List.mem_map.1 hY
        exact (upNames_code O M I (hc X (List.mem_append_left _ hX)) x).2 (hx X hX))
      obtain ⟨X,hX,rfl⟩ := List.mem_map.1 hY
      exact ⟨X,hX,(upNames_code O M I (hc X (List.mem_append_right _ hX)) x).1 hYx⟩
    · intro hs x hx
      obtain ⟨X,hX,hXx⟩ := hs x (fun X hX =>
        (upNames_code O M I (hc X (List.mem_append_left _ hX)) x).1
          (hx _ (List.mem_map_of_mem hX)))
      exact ⟨_,List.mem_map_of_mem hX,(upNames_code O M I (hc X (List.mem_append_right _ hX)) x).2 hXx⟩
  | exRight a R b =>
    simp only [satClause,SRIQN.mapC,upNames_rt,
      upNames_code O M I (hc a (by simp [clauseNames])),
      upNames_code O M I (hc b (by simp [clauseNames]))]
  | allRight a R b =>
    simp only [satClause,SRIQN.mapC,upNames_rt,
      upNames_code O M I (hc a (by simp [clauseNames])),
      upNames_code O M I (hc b (by simp [clauseNames]))]
  | atLeast a k R b =>
    exact ((SRIQ.Proc.satClause_count_congr (I := upNames O M I) (J := I)
      (fun x y => by rw [upNames_rt])
      (upNames_code O M I (hc a (by simp [clauseNames])))
      (upNames_code O M I (hc b (by simp [clauseNames]))) k).1)
  | atMost a k R b =>
    exact ((SRIQ.Proc.satClause_count_congr (I := upNames O M I) (J := I)
      (fun x y => by rw [upNames_rt])
      (upNames_code O M I (hc a (by simp [clauseNames])))
      (upNames_code O M I (hc b (by simp [clauseNames]))) k).2)
  | chain body R => simp only [SRIQN.mapC,satClause,upNames_path,upNames_rt]

def encode (O : Ontology (Fin n) (Fin m)) (M : Family m State) :
    Ontology (Fin (n + extra O M)) (Fin m) :=
  (FiniteAutomaton.encode O M).map (SRIQN.mapC (code O M))

theorem models_upNames {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    {I : Interp D (Name n m State) (Fin m)} (hI : models I (FiniteAutomaton.encode O M)) :
    models (upNames O M I) (encode O M) := by
  intro cl hcl
  obtain ⟨old,hold,rfl⟩ := List.mem_map.1 hcl
  exact (sat_upNames O M I old (encoded_supported O M hold)).2 (hI old hold)

theorem models_downNames {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    {J : Interp D (Fin (n + extra O M)) (Fin m)} (hJ : models J (encode O M)) :
    models (downNames O M J) (FiniteAutomaton.encode O M) := by
  intro cl hcl
  exact (SRIQN.satClause_mapC J (code O M) cl).1 (hJ _ (List.mem_map_of_mem hcl))

def up (O : Ontology (Fin n) (Fin m)) (M : Family m State) (I : Interp D (Fin n) (Fin m)) :=
  upNames O M (FiniteAutomaton.up M I)

def down (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (J : Interp D (Fin (n + extra O M)) (Fin m)) :=
  FiniteAutomaton.down O (downNames O M J)

theorem up_old (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Fin n) (Fin m)) (a : Fin n) (x : D) :
    (up O M I).c (Fin.castAdd _ a) x ↔ I.c a x := by
  simp [up,upNames,FiniteAutomaton.up]

theorem down_old (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (J : Interp D (Fin (n + extra O M)) (Fin m)) (a : Fin n) (x : D) :
    (down O M J).c a x ↔ J.c (Fin.castAdd _ a) x := Iff.rfl

theorem models_up {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    (hExact : Exact O M) {I : Interp D (Fin n) (Fin m)} (hI : models I O) :
    models (up O M I) (encode O M) := models_upNames (FiniteAutomaton.models_up hExact hI)

theorem models_down {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    (hExact : Exact O M) (hCount : SimpleCounts O)
    {J : Interp D (Fin (n + extra O M)) (Fin m)} (hJ : models J (encode O M)) :
    models (down O M J) O := FiniteAutomaton.models_down hExact hCount (models_downNames hJ)

theorem up_rt (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (I : Interp D (Fin n) (Fin m)) (R : RT m) : (up O M I).rt R = I.rt R :=
  (upNames_rt O M _ R).trans (FiniteAutomaton.up_rt M I R)

theorem down_rt (O : Ontology (Fin n) (Fin m)) (M : Family m State)
    (J : Interp D (Fin (n + extra O M)) (Fin m)) (R : RT m) (x y : D) :
    (down O M J).rt R x y ↔ ∃ w, Gen O w R ∧ J.path w x y := by
  unfold down
  rw [FiniteAutomaton.down_rt]
  simp only [downNames,SRIQN.pull_path]

theorem down_rt_simple {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    {J : Interp D (Fin (n + extra O M)) (Fin m)} (hJ : models J (encode O M))
    {R : RT m} (hs : SimpleC O R) (x y : D) :
    (down O M J).rt R x y ↔ J.rt R x y := by
  simpa only [down,downNames,SRIQN.pull_rt] using
    FiniteAutomaton.down_rt_simple (models_downNames hJ) hs x y

theorem encode_shape (O : Ontology (Fin n) (Fin m)) (M : Family m State) :
    SRIQ.IsALCHIQ (encode O M) := by
  intro body R h
  obtain ⟨cl,hcl,he⟩ := List.mem_map.1 h
  cases cl <;> simp only [SRIQN.mapC,reduceCtorEq] at he
  cases he
  exact FiniteAutomaton.encode_isALCHIQ O M _ _ hcl

theorem encode_correct {O : Ontology (Fin n) (Fin m)} {M : Family m State}
    (hExact : Exact O M) (hCount : SimpleCounts O) (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔
      SRIQ.EntailsSub (encode O M) (Fin.castAdd _ a) (Fin.castAdd _ b) := by
  constructor
  · intro h D _ J hJ x hx
    exact h D (down O M J) (models_down hExact hCount hJ) x hx
  · intro h D _ I hI x hx
    exact (up_old O M I b x).1
      (h D (up O M I) (models_up hExact hI) x ((up_old O M I a x).2 hx))
end ContextCalculus.SROIQ.FiniteAutomaton.Numeric
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.models_upNames
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.models_downNames
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.models_up
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.models_down
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.encode_shape
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.Numeric.encode_correct
