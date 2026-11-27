import ContextCalculus.SRIQN.PrunedTypes

namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQ (Closed)
variable {n m : Nat}

def forcePositiveB (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) (a : Fin n) : Bool :=
  !decide (a ∈ lo) && B.any fun cl => match cl with
    | .gci body head => body.all (fun x => decide (x ∈ lo)) &&
        (head.filter (fun x => decide (x ∈ hi))).eraseDups == [a]
    | _ => false

theorem forcePositiveB_sound {B : SRIQ.Ontology (Fin n) (Fin m)}
    {lo hi t : Finset (Fin n)} {a : Fin n} (h : forcePositiveB B lo hi a = true)
    (ht : Closed B t) (hl : lo ⊆ t) (hh : t ⊆ hi) : a ∈ t := by
  simp only [forcePositiveB,Bool.and_eq_true] at h
  obtain ⟨_,h⟩ := h
  obtain ⟨cl,hcl,h⟩ := List.any_eq_true.1 h
  cases cl <;> simp only [Bool.false_eq_true] at h
  case gci body head =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb,he⟩ := h
    have he : (head.filter (fun x => decide (x ∈ hi))).eraseDups = [a] := beq_iff_eq.1 he
    obtain ⟨x,hx,hxt⟩ := SRIQ.closed_iff.1 ht body head hcl
      (fun x hx => hl (of_decide_eq_true (List.all_eq_true.1 hb x hx)))
    have hm : x ∈ head.filter (fun x => decide (x ∈ hi)) :=
      List.mem_filter.2 ⟨hx,decide_eq_true (hh hxt)⟩
    have hm := List.mem_eraseDups.2 hm
    rw [he,List.mem_singleton] at hm
    simpa [hm] using hxt

/-- A GCI with no possible head and only one unknown body atom forces it false.
Duplicates in the body do not alter this logical singleton condition. -/
def forceNegativeB (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) (a : Fin n) : Bool :=
  !decide (a ∈ lo) && B.any fun cl => match cl with
    | .gci body head => head.all (fun x => !decide (x ∈ hi)) &&
        (body.filter (fun x => !decide (x ∈ lo))).eraseDups == [a]
    | _ => false

theorem forceNegativeB_sound {B : SRIQ.Ontology (Fin n) (Fin m)}
    {lo hi t : Finset (Fin n)} {a : Fin n} (h : forceNegativeB B lo hi a = true)
    (ht : Closed B t) (hl : lo ⊆ t) (hh : t ⊆ hi) : a ∉ t := by
  simp only [forceNegativeB,Bool.and_eq_true] at h
  obtain ⟨_,h⟩ := h
  obtain ⟨cl,hcl,h⟩ := List.any_eq_true.1 h
  cases cl <;> simp only [Bool.false_eq_true] at h
  case gci body head =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hh0,hb⟩ := h
    have hb : (body.filter (fun x => !decide (x ∈ lo))).eraseDups = [a] := beq_iff_eq.1 hb
    intro hat
    obtain ⟨x,hx,hxt⟩ := SRIQ.closed_iff.1 ht body head hcl (by
      intro x hx
      by_cases hxl : x ∈ lo
      · exact hl hxl
      · have hm : x ∈ (body.filter (fun x => !decide (x ∈ lo))).eraseDups := by
          simp only [List.mem_eraseDups,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
          exact ⟨hx,hxl⟩
        rw [hb,List.mem_singleton] at hm
        simpa [hm] using hat)
    have hn := List.all_eq_true.1 hh0 x hx
    simpa [hh hxt] using hn


def typeWalkBoth (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) : List (Finset (Fin n)) :=
  if partialTypeOK B lo (lo ∪ vars.toFinset) then
    match hn : vars.find? (forceNegativeB B lo (lo ∪ vars.toFinset)) with
    | some a => typeWalkBoth B (vars.erase a) lo
    | none => match h : vars.find? (forcePositiveB B lo (lo ∪ vars.toFinset)) with
      | some a => typeWalkBoth B (vars.erase a) (insert a lo)
      | none => match vars with
        | [] => [lo]
        | a :: rest => typeWalkBoth B rest lo ++ typeWalkBoth B rest (insert a lo)
  else []
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some hn
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  · have hm := List.mem_of_find?_eq_some h
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

theorem mem_typeWalkBoth (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo t : Finset (Fin n)) :
    t ∈ typeWalkBoth B vars lo ↔ Closed B t ∧ lo ⊆ t ∧ t ⊆ lo ∪ vars.toFinset := by
  rw [typeWalkBoth]
  split_ifs with hc
  · split
    next a ha =>
      rw [mem_typeWalkBoth]
      constructor
      · rintro ⟨ht,hl,hh⟩
        refine ⟨ht,hl,fun x hx => ?_⟩
        rcases Finset.mem_union.1 (hh hx) with hx | hx
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_of_mem_erase (List.mem_toFinset.1 hx)))
      · rintro ⟨ht,hl,hh⟩
        have hat := forceNegativeB_sound (List.find?_some ha) ht hl hh
        refine ⟨ht,hl,fun x hx => ?_⟩
        rcases Finset.mem_union.1 (hh hx) with hxl | hxv
        · exact Finset.mem_union_left _ hxl
        · have hxa : x ≠ a := fun he => hat (he ▸ hx)
          exact Finset.mem_union_right _ (List.mem_toFinset.2 ((List.mem_erase_of_ne hxa).2 (List.mem_toFinset.1 hxv)))
    next hn =>
      split
      next a ha =>
        rw [mem_typeWalkBoth]
        have hav : a ∈ vars := List.mem_of_find?_eq_some ha
        constructor
        · rintro ⟨ht,hl,hh⟩
          refine ⟨ht,fun x hx => hl (Finset.mem_insert_of_mem hx),fun x hx => ?_⟩
          rcases Finset.mem_union.1 (hh hx) with hx | hx
          · rcases Finset.mem_insert.1 hx with rfl | hx
            · exact Finset.mem_union_right _ (List.mem_toFinset.2 hav)
            · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_of_mem_erase (List.mem_toFinset.1 hx)))
        · rintro ⟨ht,hl,hh⟩
          have hat := forcePositiveB_sound (List.find?_some ha) ht hl hh
          refine ⟨ht,Finset.insert_subset hat hl,fun x hx => ?_⟩
          by_cases hxa : x = a
          · subst x; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.1 (hh hx) with hx | hx
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)
            · exact Finset.mem_union_right _ (List.mem_toFinset.2 ((List.mem_erase_of_ne hxa).2 (List.mem_toFinset.1 hx)))
      next ha =>
        cases vars with
        | nil =>
          have hc' : Closed B lo := (partialTypeOK_self B lo).1 (by simpa using hc)
          simp only [List.mem_singleton,List.toFinset_nil,Finset.union_empty]
          constructor
          · rintro rfl; exact ⟨hc',Finset.Subset.refl _,Finset.Subset.refl _⟩
          · rintro ⟨_,hl,hh⟩; exact Finset.Subset.antisymm hh hl
        | cons a rest =>
          rw [List.mem_append,mem_typeWalkBoth,mem_typeWalkBoth]
          rw [← mem_typeWalk B rest lo t,← mem_typeWalk B rest (insert a lo) t,← List.mem_append]
          have hc' : partialTypeOK B lo (lo ∪ (a :: rest).toFinset) = true := hc
          simpa only [typeWalk,if_pos hc'] using (mem_typeWalk B (a :: rest) lo t)
  · simp only [List.not_mem_nil,false_iff]
    rintro ⟨ht,hl,hh⟩
    exact hc (partialTypeOK_of_closed ht hl hh)
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some (by assumption)
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  · have hm := List.mem_of_find?_eq_some (by assumption)
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

/-- Consume each forced or branching assignment without constructing a list. -/
def typeWalkBothAny (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) (accept : Finset (Fin n) → Bool) : Bool :=
  if partialTypeOK B lo (lo ∪ vars.toFinset) then
    match hn : vars.find? (forceNegativeB B lo (lo ∪ vars.toFinset)) with
    | some a => typeWalkBothAny B (vars.erase a) lo accept
    | none => match hp : vars.find? (forcePositiveB B lo (lo ∪ vars.toFinset)) with
      | some a => typeWalkBothAny B (vars.erase a) (insert a lo) accept
      | none => match vars with
        | [] => accept lo
        | a :: rest => typeWalkBothAny B rest lo accept || typeWalkBothAny B rest (insert a lo) accept
  else false
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some hn
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  · have hm := List.mem_of_find?_eq_some hp
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

theorem typeWalkBothAny_eq (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) (accept : Finset (Fin n) → Bool) :
    typeWalkBothAny B vars lo accept = (typeWalkBoth B vars lo).any accept := by
  rw [typeWalkBothAny,typeWalkBoth]
  split_ifs with hc
  · split
    next a ha => exact typeWalkBothAny_eq B (vars.erase a) lo accept
    next hn =>
      split
      next a ha => exact typeWalkBothAny_eq B (vars.erase a) (insert a lo) accept
      next hp =>
        cases vars with
        | nil => simp
        | cons a rest =>
          dsimp only
          rw [List.any_append,typeWalkBothAny_eq B rest lo accept,
            typeWalkBothAny_eq B rest (insert a lo) accept]
  · rfl
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some (by assumption)
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  · have hm := List.mem_of_find?_eq_some (by assumption)
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

/-- Exact executable substitution: both Boolean outcomes remain unchanged. -/
@[csimp] theorem typeWalkUnitsAny_eq_both : @typeWalkUnitsAny = @typeWalkBothAny := by
  funext n m B vars lo accept
  apply Bool.eq_iff_iff.2
  simp only [typeWalkUnitsAny_eq,typeWalkBothAny_eq,List.any_eq_true,
    mem_typeWalkUnits,mem_typeWalkBoth]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.forcePositiveB_sound
#print axioms ContextCalculus.SRIQN.Proc.forceNegativeB_sound
#print axioms ContextCalculus.SRIQN.Proc.mem_typeWalkBoth
#print axioms ContextCalculus.SRIQN.Proc.typeWalkBothAny_eq
#print axioms ContextCalculus.SRIQN.Proc.typeWalkUnitsAny_eq_both
