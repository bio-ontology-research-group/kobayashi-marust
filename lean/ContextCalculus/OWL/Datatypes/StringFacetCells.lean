import ContextCalculus.OWL.Datatypes.Cells

/-! Length-cell bounds and executable comparisons for the production partition. -/

namespace ContextCalculus.OWL.Datatypes

theorem lengthRelB_correct (b : Fin 3) (n m : Nat) :
    lengthRel b n m ↔ lengthRelB b n m = true := by
  simp only [lengthRel, lengthRelB]
  split_ifs <;> simp

theorem length_bound_lt {as : List BAtom} {k : Kind} {bs : List (Fin 3 × Nat)}
    (ha : BAtom.strL k bs ∈ as) {b : Fin 3 × Nat} (hb : b ∈ bs) :
    b.2 < lengthLimit as := by
  have hm : b.2 + 1 ∈ (as.flatMap BAtom.lengths).map Nat.succ := by
    exact List.mem_map.2 ⟨b.2, List.mem_flatMap.2 ⟨_, ha,
      List.mem_map.2 ⟨b, hb, rfl⟩⟩, rfl⟩
  unfold lengthLimit
  generalize (as.flatMap BAtom.lengths).map Nat.succ = ns at hm ⊢
  induction ns with
  | nil => simp at hm
  | cons n ns ih =>
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with h | h
    · omega
    · have hh := ih h
      omega

@[simp] theorem lengthCell_mem (as : List BAtom) (n : Nat) :
    lengthCell as n ∈ lengthCells as := by
  unfold lengthCell
  split_ifs <;> simp_all [lengthCells]

@[simp] theorem strR_mem_restCells (as : List BAtom) (level : Fin 7) (len : Option Nat) :
    Cell.strR level len ∈ restCells as ↔ len ∈ lengthCells as := by
  simp [restCells]

@[simp] theorem lengthCell_some {as : List BAtom} {n m : Nat} :
    lengthCell as n = some m ↔ n = m ∧ m < lengthLimit as := by
  unfold lengthCell
  split_ifs <;> simp_all <;> omega

@[simp] theorem lengthCell_none {as : List BAtom} {n : Nat} :
    lengthCell as n = none ↔ lengthLimit as ≤ n := by
  simp [lengthCell]

theorem lengthCellEval_correct {as : List BAtom} {k : Kind} {bs : List (Fin 3 × Nat)}
    (ha : BAtom.strL k bs ∈ as) (n : Nat) :
    (∀ b ∈ bs, lengthRel b.1 n b.2) ↔ lengthCellEval bs (lengthCell as n) = true := by
  unfold lengthCell
  split_ifs with hn
  · simp [lengthCellEval, List.all_eq_true, lengthRelB_correct]
  · simp only [lengthCellEval, List.all_eq_true, beq_iff_eq]
    apply forall₂_congr
    intro b hb
    have h := length_bound_lt ha hb
    rcases b with ⟨b, m⟩
    fin_cases b <;> simp [lengthRel] <;> simp only at h <;> omega

theorem stringLengthKind_shape {k : Kind} (hk : stringLengthKind k = true) {v : Val}
    (hv : kindSem k v) : ∃ s, v = .str s none ∧ xmlString s = true := by
  cases k <;> simp [stringLengthKind] at hk <;>
    rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp [kindSem, strSem] at hv
  all_goals exact ⟨_, rfl, by tauto⟩

theorem restCell_strR_iff (as : List BAtom) (v : Val) (level : Fin 7) (len : Option Nat) :
    restCell as v = .strR level len ↔ ∃ s, v = .str s none ∧ xmlString s = true ∧
      StringRefinement.profile s.toList = level ∧ lengthCell as s.length = len := by
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp only [restCell] <;> (try split_ifs) <;> simp_all

theorem string_allPts_iff (as : List BAtom) (s : String) :
    (∃ w ∈ allPts as, toVal w = .str s none) ↔
      ∃ w ∈ otherPts as, toVal w = .str s none := by
  simp [allPts, List.mem_append, List.mem_map, toVal, ValOf.map, or_and_right,
    exists_or, exists_and_left]

end ContextCalculus.OWL.Datatypes
