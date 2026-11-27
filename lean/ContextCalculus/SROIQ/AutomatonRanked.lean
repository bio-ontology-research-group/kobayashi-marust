import ContextCalculus.SROIQ.AutomatonFin

/-!
# Finite continuation trees for ranked role automata

`StackRank` is a sufficient condition on the children actually pushed by
`Move`. It does not replace `Regular`. Continuation trees keep the owner
item beneath a bounded list of smaller-rank children. Their flattenings
are closed under the existing raw-stack transitions.
-/

namespace ContextCalculus.SROIQ.Ranked

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology RoleLe)

variable {CName Role : Type} [DecidableEq Role]

/-- Each newly pushed child has smaller rank than its continuation owner.
The body bound concerns one push, not the depth or duration of a run. -/
structure StackRank (O : Ontology CName Role) (rank : RoleT Role → Nat) (bound : Nat) : Prop where
  positive : 0 < bound
  call : ∀ {R S body}, (R, body) ∈ rules O → RoleLe O R S → ¬ RoleLe O S R →
    rank R < rank S
  ordinary : ∀ {T S body}, (T, body) ∈ rules O → shapeOf T body = .ord → Eqv O T S →
    body.length ≤ bound ∧ ∀ R ∈ body, rank R < rank S
  right : ∀ {T S body}, (T, body) ∈ rules O → shapeOf T body = .right → Eqv O T S →
    body.dropLast.length ≤ bound ∧ ∀ R ∈ body.dropLast, rank R < rank S
  left : ∀ {T S body}, (T, body) ∈ rules O → shapeOf T body = .left → Eqv O T S →
    body.tail.length ≤ bound ∧ ∀ R ∈ body.tail, rank R < rank S

/-- A finite pending computation. Empty children represent completed calls.
An owner is retained while one of its lower-rank children is processed. -/
inductive Tree (rank : RoleT Role → Nat) (bound : Nat) : Nat → Stack Role → Prop
  | empty (k) : Tree rank bound k []
  | node {k} (owner : Item Role) (children : List (Stack Role))
      (owner_rank : rank owner.1 < k) (width : children.length ≤ bound)
      (children_ok : ∀ child ∈ children, Tree rank bound (rank owner.1) child) :
      Tree rank bound k (children.flatten ++ [owner])

variable {rank : RoleT Role → Nat} {bound k : Nat} {O : Ontology CName Role}

theorem Tree.leaf (owner : Item Role) (hr : rank owner.1 < k) :
    Tree rank bound k [owner] :=
  .node owner [] hr (Nat.zero_le _) (by simp)

private def childrenOf (body : List (RoleT Role)) : List (Stack Role) :=
  body.map fun R => [(R, false)]

private theorem flatten_childrenOf (body : List (RoleT Role)) :
    (childrenOf body).flatten = ini body := by
  induction body with
  | nil => rfl
  | cons R body ih => simpa [childrenOf, ini] using congrArg ((R, false) :: ·) ih

theorem Tree.push {S : RoleT Role} (flag : Bool) (body : List (RoleT Role))
    (hr : rank S < k) (hw : body.length ≤ bound)
    (hc : ∀ R ∈ body, rank R < rank S) :
    Tree rank bound k (ini body ++ [(S, flag)]) := by
  rw [← flatten_childrenOf]
  refine .node (S, flag) (childrenOf body) hr (by simpa [childrenOf] using hw) ?_
  intro child hchild
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hchild
  exact Tree.leaf _ (hc R hR)

/-- A move changes only the nonempty leading stack, preserving its suffix. -/
theorem move_split {a b out : Stack Role} {label : Option (RoleT Role)} (hne : a ≠ [])
    (hm : Move O (a ++ b) label out) :
    ∃ a', Move O a label a' ∧ out = a' ++ b := by
  cases a with
  | nil => exact (hne rfl).elim
  | cons item rest =>
    rcases item with ⟨S, flag⟩
    cases hm with
    | letter h => exact ⟨_, .letter h, rfl⟩
    | call hr hl hn => exact ⟨_, .call hr hl hn, rfl⟩
    | refl hr hs hl => exact ⟨_, .refl hr hs hl, rfl⟩
    | ord hr hs he => exact ⟨_, .ord hr hs he, by simp [List.append_assoc]⟩
    | right hr hs he => exact ⟨_, .right hr hs he, by simp [List.append_assoc]⟩
    | left hr hs he => exact ⟨_, .left hr hs he, by simp [List.append_assoc]⟩
    | trans hr hs he => exact ⟨_, .trans hr hs he, rfl⟩
    | pop => exact ⟨_, .pop, rfl⟩

private theorem forest_step {P : Stack Role → Prop} {children : List (Stack Role)}
    (hP : ∀ child ∈ children, P child)
    (hstep : ∀ child ∈ children, ∀ {label out}, Move O child label out → P out)
    {suffix out : Stack Role} {label : Option (RoleT Role)}
    (hne : children.flatten ≠ []) (hm : Move O (children.flatten ++ suffix) label out) :
    ∃ children' : List (Stack Role), children'.length = children.length ∧
      (∀ child ∈ children', P child) ∧ out = children'.flatten ++ suffix := by
  induction children with
  | nil => exact (hne rfl).elim
  | cons child rest ih =>
    by_cases hc : child = []
    · subst child
      obtain ⟨rest', hlen, hp, hout⟩ := ih
        (fun ch hch => hP ch (List.mem_cons_of_mem _ hch))
        (fun ch hch => hstep ch (List.mem_cons_of_mem _ hch))
        (by simpa using hne) (by simpa using hm)
      refine ⟨[] :: rest', by simp [hlen], ?_, by simpa using hout⟩
      intro ch hch
      rcases List.mem_cons.1 hch with rfl | hch
      · exact hP [] List.mem_cons_self
      · exact hp ch hch
    · have hm' : Move O (child ++ (rest.flatten ++ suffix)) label out := by
        simpa [List.append_assoc] using hm
      obtain ⟨child', hmove, hout⟩ := move_split hc hm'
      refine ⟨child' :: rest, rfl, ?_, by simpa [List.append_assoc] using hout⟩
      intro ch hch
      rcases List.mem_cons.1 hch with rfl | hch
      · exact hstep child List.mem_cons_self hmove
      · exact hP ch (List.mem_cons_of_mem _ hch)

theorem leaf_step (hrank : StackRank O rank bound) {owner : Item Role}
    (hr : rank owner.1 < k) {label out} (hm : Move O [owner] label out) :
    Tree rank bound k out := by
  rcases owner with ⟨S, flag⟩
  cases hm with
  | letter _ => exact Tree.leaf _ hr
  | call h hle hnot =>
      exact Tree.push true [_] hr (by simpa using hrank.positive)
        (by intro R hR; simpa using List.mem_singleton.1 hR ▸ hrank.call h hle hnot)
  | refl _ _ _ => exact Tree.leaf _ hr
  | ord h hs he => exact Tree.push true _ hr (hrank.ordinary h hs he).1 (hrank.ordinary h hs he).2
  | right h hs he => exact Tree.push false _ hr (hrank.right h hs he).1 (hrank.right h hs he).2
  | left h hs he => exact Tree.push true _ hr (hrank.left h hs he).1 (hrank.left h hs he).2
  | trans _ _ _ => exact Tree.leaf _ hr
  | pop => exact .empty _

/-- Flattened continuation trees are closed under the raw stack machine. -/
theorem Tree.step (hrank : StackRank O rank bound) {st : Stack Role}
    (ht : Tree rank bound k st) {label out} (hm : Move O st label out) :
    Tree rank bound k out := by
  induction ht generalizing label out with
  | empty k => cases hm
  | node owner children hr hw hc ih =>
      by_cases he : children.flatten = []
      · apply leaf_step hrank hr
        simpa [he] using hm
      · obtain ⟨children', hlen, hc', hout⟩ := forest_step hc
          (fun child hchild => ih child hchild) he hm
        rw [hout]
        exact .node owner children' hr (by omega) hc'

/-! ## An executable finite listing of the invariant -/

/-- All words over a finite alphabet with length at most `width`. -/
def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: alphabet.flatMap (fun a => (words alphabet k).map (a :: ·))

theorem mem_words {α : Type} (alphabet : List α) (width : Nat) (word : List α) :
    word ∈ words alphabet width ↔ word.length ≤ width ∧ ∀ a ∈ word, a ∈ alphabet := by
  induction width generalizing word with
  | zero => cases word <;> simp [words]
  | succ width ih =>
      cases word with
      | nil => simp [words]
      | cons a rest =>
          simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
            List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
          constructor
          · rintro ⟨a', ha', rest', hr', hhead, htail⟩
            subst a'; subst rest'
            obtain ⟨hlen, hall⟩ := (ih rest).1 hr'
            refine ⟨hlen, ?_⟩
            intro x hx
            rcases hx with rfl | hx
            · exact ha'
            · exact hall x hx
          · rintro ⟨hlen, hall⟩
            exact ⟨a, hall a (Or.inl rfl), rest,
              (ih rest).2 ⟨hlen, fun x hx => hall x (Or.inr hx)⟩, rfl, rfl⟩

section Finite

variable {n m : Nat}

/-- Enumerate all continuation-tree flattenings below a rank, with no
search fuel or cardinality cap. Recursion decreases the owner rank. -/
def states (ranking : RoleT (Fin m) → Nat) (width : Nat) (k : Nat) : List (Stack (Fin m)) :=
  [] :: (Proc.allRT m).flatMap fun S =>
    if h : ranking S < k then
      (words (states ranking width (ranking S)) width).flatMap fun children =>
        [children.flatten ++ [(S, false)], children.flatten ++ [(S, true)]]
    else []
termination_by k

theorem states_spec (ranking : RoleT (Fin m) → Nat) (width k : Nat) (st : Stack (Fin m)) :
    st ∈ states ranking width k ↔ Tree ranking width k st := by
  induction k using Nat.strong_induction_on generalizing st with
  | h k ih =>
      rw [states]
      simp only [List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨S, -, hS⟩)
        · exact .empty _
        · split_ifs at hS with hr
          · obtain ⟨children, hc, hs⟩ := List.mem_flatMap.1 hS
            obtain ⟨hw, hall⟩ := (mem_words _ _ _).1 hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            all_goals
              exact .node _ children hr hw
                (fun child hchild => (ih (ranking S) hr child).1 (hall child hchild))
          · simp at hS
      · intro hst
        cases hst with
        | empty => exact Or.inl rfl
        | node owner children hr hw hc =>
            refine Or.inr ⟨owner.1, Proc.mem_allRT _, ?_⟩
            rw [dif_pos hr]
            refine List.mem_flatMap.2 ⟨children, (mem_words _ _ _).2 ⟨hw, ?_⟩, ?_⟩
            · exact fun child hchild => (ih _ hr child).2 (hc child hchild)
            · rcases owner with ⟨S, flag⟩
              cases flag <;> simp

/-- The initial item is in the total listing for its rank. -/
theorem init_total (ranking : RoleT (Fin m) → Nat) (width : Nat) (S : RoleT (Fin m)) :
    [(S, false)] ∈ states ranking width (ranking S + 1) :=
  (states_spec _ _ _ _).2 (Tree.leaf _ (Nat.lt_succ_self _))

/-- Every listed move remains in the total listing. -/
theorem closed_total {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat}
    (hrank : StackRank O ranking width) (k : Nat) :
    Proc.closedB O (states ranking width k) = true := by
  rw [Proc.closedB, List.all_eq_true]
  intro st hst
  rw [List.all_eq_true]
  intro p hp
  exact decide_eq_true ((states_spec _ _ _ _).2
    (((states_spec _ _ _ _).1 hst).step hrank (Proc.mem_succs.1 hp)))

end Finite

end ContextCalculus.SROIQ.Ranked

#print axioms ContextCalculus.SROIQ.Ranked.Tree.step
#print axioms ContextCalculus.SROIQ.Ranked.states_spec
#print axioms ContextCalculus.SROIQ.Ranked.init_total
#print axioms ContextCalculus.SROIQ.Ranked.closed_total
