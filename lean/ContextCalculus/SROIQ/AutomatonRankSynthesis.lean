import ContextCalculus.SROIQ.ChainRanked

/-! # Automatic ranks for the explicit stack-ranked domain

Compute the finite graph of children actually pushed below each owner, close
it transitively, and rank an owner by the number of roles strictly below it.
The synthesis succeeds exactly when some `StackRank` exists. This neither
changes `Regular` nor claims that every admitted role language is regular.
-/

namespace ContextCalculus.SROIQ.Ranked

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology RoleLe Clause)

section Graph

variable {α : Type} [DecidableEq α] [Fintype α]

def dependencyBelow (children : α → Finset α) (owner : α) : Finset α :=
  Proc.closeF children (children owner)

theorem mem_dependencyBelow {children : α → Finset α} {owner child : α} :
    child ∈ dependencyBelow children owner ↔
      Relation.TransGen (fun a b => b ∈ children a) owner child := by
  rw [dependencyBelow, Proc.mem_closeF]
  constructor
  · rintro ⟨first, hf, hpath⟩
    exact Relation.TransGen.head'_iff.2 ⟨first, hf, hpath⟩
  · intro h
    exact Relation.TransGen.head'_iff.1 h

def dependencyRank (children : α → Finset α) (owner : α) : Nat :=
  (dependencyBelow children owner).card

theorem dependencyRank_lt {children : α → Finset α}
    (hacyclic : ∀ x, x ∉ dependencyBelow children x) {owner child : α}
    (h : child ∈ children owner) : dependencyRank children child < dependencyRank children owner := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  have hsub : dependencyBelow children child ⊆ dependencyBelow children owner := by
    intro x hx
    exact mem_dependencyBelow.2 ((Relation.TransGen.single h).trans (mem_dependencyBelow.1 hx))
  refine ⟨hsub, ?_⟩
  intro heq
  have hc : child ∈ dependencyBelow children owner := mem_dependencyBelow.2 (.single h)
  rw [← heq] at hc
  exact hacyclic child hc

theorem dependency_acyclic_of_rank {children : α → Finset α} {ranking : α → Nat}
    (hdec : ∀ owner child, child ∈ children owner → ranking child < ranking owner) :
    ∀ x, x ∉ dependencyBelow children x := by
  have hpath : ∀ {x y}, Relation.TransGen (fun a b => b ∈ children a) x y →
      ranking y < ranking x := by
    intro x y h
    induction h with
    | single h => exact hdec _ _ h
    | tail _ h ih => exact (hdec _ _ h).trans ih
  intro x hx
  exact Nat.lt_irrefl _ (hpath (mem_dependencyBelow.1 hx))

end Graph

variable {n m : Nat}

/-- The nonrecursive body pushed by a same-level rule. -/
def pushedBody (T : RoleT (Fin m)) (body : List (RoleT (Fin m))) : List (RoleT (Fin m)) :=
  match shapeOf T body with
  | .ord => body
  | .right => body.dropLast
  | .left => body.tail
  | _ => []

/-- Includes strict hierarchy calls and all children below equivalent heads. -/
def pushDependencies (O : Ontology (Fin n) (Fin m)) (S : RoleT (Fin m)) : Finset (RoleT (Fin m)) :=
  ((rules O).flatMap fun entry =>
    (if Proc.leB O entry.1 S && !Proc.leB O S entry.1 then [entry.1] else []) ++
    (if Proc.eqvB O entry.1 S then pushedBody entry.1 entry.2 else [])).toFinset

/-- The largest actual push width, with one slot reserved for hierarchy calls.
This bound comes from source bodies and is not a search budget. -/
def sourceWidth (O : Ontology (Fin n) (Fin m)) : Nat :=
  ((rules O).map fun entry => (pushedBody entry.1 entry.2).length).foldr max 1

private theorem sourceWidth_positive (O : Ontology (Fin n) (Fin m)) : 0 < sourceWidth O := by
  have lower : ∀ L : List Nat, 1 ≤ L.foldr max 1 := by
    intro L
    induction L with
    | nil => exact Nat.le_refl _
    | cons k L ih => exact ih.trans (le_max_right _ _)
  have := lower ((rules O).map fun entry => (pushedBody entry.1 entry.2).length)
  unfold sourceWidth
  omega

private theorem pushed_le_width {O : Ontology (Fin n) (Fin m)}
    {T : RoleT (Fin m)} {body : List (RoleT (Fin m))} (h : (T, body) ∈ rules O) :
    (pushedBody T body).length ≤ sourceWidth O := by
  have hn : (pushedBody T body).length ∈
      (rules O).map (fun entry => (pushedBody entry.1 entry.2).length) := List.mem_map_of_mem h
  have le_maximum : ∀ (L : List Nat) (k : Nat), k ∈ L → k ≤ L.foldr max 1 := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact le_max_left _ _
      · exact (ih k hk).trans (le_max_right _ _)
  exact le_maximum _ _ hn

private theorem call_mem_dependencies {O : Ontology (Fin n) (Fin m)}
    {R S : RoleT (Fin m)} {body : List (RoleT (Fin m))}
    (hr : (R, body) ∈ rules O) (hle : RoleLe O R S) (hn : ¬ RoleLe O S R) :
    R ∈ pushDependencies O S := by
  have hlb := Proc.leB_iff.2 hle
  have hnb : Proc.leB O S R = false := by
    cases hb : Proc.leB O S R
    · rfl
    · exact (hn (Proc.leB_iff.1 hb)).elim
  simp only [pushDependencies, List.mem_toFinset, List.mem_flatMap]
  exact ⟨(R, body), hr, by simp [hlb, hnb]⟩

private theorem pushed_mem_dependencies {O : Ontology (Fin n) (Fin m)}
    {R S T : RoleT (Fin m)} {body : List (RoleT (Fin m))}
    (hr : (T, body) ∈ rules O) (heq : Eqv O T S) (hR : R ∈ pushedBody T body) :
    R ∈ pushDependencies O S := by
  simp only [pushDependencies, List.mem_toFinset, List.mem_flatMap]
  refine ⟨(T, body), hr, List.mem_append_right _ ?_⟩
  simpa [Proc.eqvB_iff.2 heq] using hR

theorem rank_descends_dependencies {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat} (hrank : StackRank O ranking width)
    (S R : RoleT (Fin m)) (h : R ∈ pushDependencies O S) : ranking R < ranking S := by
  simp only [pushDependencies, List.mem_toFinset, List.mem_flatMap, List.mem_append] at h
  obtain ⟨⟨T, body⟩, ht, h | h⟩ := h
  · split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      simp only [List.mem_singleton] at h
      subst R
      exact hrank.call ht (Proc.leB_iff.1 hc.1) (fun hrev => by
        have := Proc.leB_iff.2 hrev
        simp_all)
    · simp at h
  · split_ifs at h with he
    · have heq := Proc.eqvB_iff.1 he
      unfold pushedBody at h
      cases hs : shapeOf T body with
      | refl => simp [hs] at h
      | trans => simp [hs] at h
      | ord => exact (hrank.ordinary ht hs heq).2 R (by simpa [hs] using h)
      | right => exact (hrank.right ht hs heq).2 R (by simpa [hs] using h)
      | left => exact (hrank.left ht hs heq).2 R (by simpa [hs] using h)
    · simp at h

theorem stackRank_of_dependencies {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat}
    (hdec : ∀ S R, R ∈ pushDependencies O S → ranking R < ranking S) :
    StackRank O ranking (sourceWidth O) := by
  refine ⟨sourceWidth_positive O, ?_, ?_, ?_, ?_⟩
  · intro R S body hr hle hn
    exact hdec S R (call_mem_dependencies hr hle hn)
  · intro T S body hr hs he
    refine ⟨by simpa [pushedBody, hs] using pushed_le_width hr,
      fun R hR => hdec S R (pushed_mem_dependencies hr he ?_)⟩
    simpa [pushedBody, hs] using hR
  · intro T S body hr hs he
    refine ⟨?_, fun R hR => hdec S R (pushed_mem_dependencies hr he ?_)⟩
    · simpa [pushedBody, hs] using pushed_le_width hr
    · simpa [pushedBody, hs] using hR
  · intro T S body hr hs he
    refine ⟨?_, fun R hR => hdec S R (pushed_mem_dependencies hr he ?_)⟩
    · simpa [pushedBody, hs] using pushed_le_width hr
    · simpa [pushedBody, hs] using hR

def synthesizedRank (O : Ontology (Fin n) (Fin m)) : RoleT (Fin m) → Nat :=
  dependencyRank (pushDependencies O)

def synthesisCheck (O : Ontology (Fin n) (Fin m)) : Bool :=
  rankCheck O (synthesizedRank O) (sourceWidth O)

/-- Every existing rank witness implies acceptance of the computed ranks. -/
theorem synthesis_complete {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat} (hrank : StackRank O ranking width) :
    synthesisCheck O = true := by
  apply rankCheck_iff.2
  apply stackRank_of_dependencies
  intro S R hR
  exact dependencyRank_lt (dependency_acyclic_of_rank (rank_descends_dependencies hrank)) hR

/-- No externally supplied annotations are needed, and the admitted ranked
domain is exactly the previous existential one. -/
theorem synthesisCheck_iff {O : Ontology (Fin n) (Fin m)} :
    synthesisCheck O = true ↔ ∃ ranking width, StackRank O ranking width := by
  constructor
  · intro h
    exact ⟨synthesizedRank O, sourceWidth O, rankCheck_iff.1 h⟩
  · rintro ⟨ranking, width, hrank⟩
    exact synthesis_complete hrank

theorem synthesized_listing {O : Ontology (Fin n) (Fin m)}
    (h : synthesisCheck O = true) (S : RoleT (Fin m)) :
    [(S, false)] ∈ listing (synthesizedRank O) (sourceWidth O) S ∧
      Proc.closedB O (listing (synthesizedRank O) (sourceWidth O) S) = true :=
  checked_listing h S

theorem synthesized_encode_correct {O : Ontology (Fin n) (Fin m)}
    (h : synthesisCheck O = true)
    (hSimple : ∀ a k R b,
      (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R)
    (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔ SRIQ.EntailsSub
      (encode O (synthesizedRank O) (sourceWidth O)) (Fin.castAdd _ a) (Fin.castAdd _ b) :=
  encode_correct h hSimple a b

end ContextCalculus.SROIQ.Ranked

#print axioms ContextCalculus.SROIQ.Ranked.synthesis_complete
#print axioms ContextCalculus.SROIQ.Ranked.synthesisCheck_iff
#print axioms ContextCalculus.SROIQ.Ranked.synthesized_listing
#print axioms ContextCalculus.SROIQ.Ranked.synthesized_encode_correct
