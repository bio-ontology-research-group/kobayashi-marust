import ContextCalculus.SRIQN.Procedure
import ContextCalculus.SRIQN.GeneralStreaming

/-! Generate closed concept types by rejecting partial assignments that
already violate a GCI. Recursion visits each unassigned name once; there is
no search cap, and every closed type remains represented. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQ (Closed)
variable {n m : Nat}

def partialTypeOK (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) : Bool :=
  B.all fun cl => match cl with
    | .gci body head => !(body.all (fun a => decide (a ∈ lo))) || head.any (fun a => decide (a ∈ hi))
    | _ => true

theorem partialTypeOK_of_closed {B : SRIQ.Ontology (Fin n) (Fin m)}
    {lo hi t : Finset (Fin n)} (ht : Closed B t) (hl : lo ⊆ t) (hh : t ⊆ hi) :
    partialTypeOK B lo hi = true := by
  rw [partialTypeOK,List.all_eq_true]
  intro cl hc
  cases cl <;> simp only []
  case gci body head =>
    simp only [Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,decide_eq_true_eq, Bool.eq_false_iff]
    by_cases hb : ∀ a ∈ body, a ∈ lo
    · obtain ⟨a,ha,hat⟩ := SRIQ.closed_iff.1 ht body head hc (fun a ha => hl (hb a ha))
      exact Or.inr ⟨a,ha,hh hat⟩
    · exact Or.inl (by simpa [List.all_eq_true] using hb)

theorem partialTypeOK_self (B : SRIQ.Ontology (Fin n) (Fin m)) (t : Finset (Fin n)) :
    partialTypeOK B t t = true ↔ Closed B t := by
  constructor
  · intro h
    rw [SRIQ.closed_iff]
    intro body head hc hb
    have hv := List.all_eq_true.1 h (.gci body head) hc
    have hb' : body.all (fun a => decide (a ∈ t)) = true := by simpa [List.all_eq_true] using hb
    simpa [hb',List.any_eq_true] using hv
  · exact fun h => partialTypeOK_of_closed h (Finset.Subset.refl _) (Finset.Subset.refl _)

def typeWalk (B : SRIQ.Ontology (Fin n) (Fin m)) : List (Fin n) → Finset (Fin n) → List (Finset (Fin n))
  | vars, lo =>
    if partialTypeOK B lo (lo ∪ vars.toFinset) then
      match vars with
      | [] => [lo]
      | a :: rest => typeWalk B rest lo ++ typeWalk B rest (insert a lo)
    else []
termination_by vars => vars.length

theorem mem_typeWalk (B : SRIQ.Ontology (Fin n) (Fin m)) (vars : List (Fin n))
    (lo t : Finset (Fin n)) :
    t ∈ typeWalk B vars lo ↔ Closed B t ∧ lo ⊆ t ∧ t ⊆ lo ∪ vars.toFinset := by
  induction vars generalizing lo with
  | nil =>
    rw [typeWalk]
    simp only [List.toFinset_nil,Finset.union_empty]
    by_cases hc : partialTypeOK B lo lo = true
    · rw [if_pos hc]
      have hclosed := (partialTypeOK_self B lo).1 hc
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hclosed,Finset.Subset.refl _,Finset.Subset.refl _⟩
      · rintro ⟨_,hl,hh⟩; exact Finset.Subset.antisymm hh hl
    · rw [if_neg hc]
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨hclosed,hl,hh⟩
      exact hc (partialTypeOK_of_closed hclosed hl hh)
  | cons a rest ih =>
    rw [typeWalk]
    by_cases hc : partialTypeOK B lo (lo ∪ (a :: rest).toFinset) = true
    · rw [if_pos hc,List.mem_append,ih,ih]
      simp only [List.toFinset_cons]
      constructor
      · rintro (⟨ht,hl,hh⟩ | ⟨ht,hl,hh⟩)
        · refine ⟨ht,hl,fun x hx => ?_⟩
          have := hh hx
          simp only [Finset.mem_union,Finset.mem_insert] at this ⊢
          tauto
        · refine ⟨ht,fun x hx => hl (Finset.mem_insert_of_mem hx),fun x hx => ?_⟩
          have := hh hx
          simp only [Finset.mem_union,Finset.mem_insert] at this ⊢
          tauto
      · rintro ⟨ht,hl,hh⟩
        by_cases ha : a ∈ t
        · right
          refine ⟨ht,Finset.insert_subset ha hl,fun x hx => ?_⟩
          have := hh hx
          simp only [Finset.mem_union,Finset.mem_insert] at this ⊢
          tauto
        · left
          refine ⟨ht,hl,fun x hx => ?_⟩
          have := hh hx
          simp only [Finset.mem_union,Finset.mem_insert] at this ⊢
          rcases this with hl | he | hr
          · exact Or.inl hl
          · subst x; exact False.elim (ha hx)
          · exact Or.inr hr
    · rw [if_neg hc]
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨ht,hl,hh⟩
      exact hc (partialTypeOK_of_closed ht hl hh)

/-- A GCI whose body is known true and whose only possible head is `a`
forces `a`. Positive unit propagation changes the branch order, not answers. -/
def forceTrueB (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) (a : Fin n) : Bool :=
  !decide (a ∈ lo) && B.any fun cl => match cl with
    | .gci body head => body.all (fun x => decide (x ∈ lo)) &&
        (head.filter (fun x => decide (x ∈ hi))) == [a]
    | _ => false

theorem forceTrueB_sound {B : SRIQ.Ontology (Fin n) (Fin m)}
    {lo hi t : Finset (Fin n)} {a : Fin n} (h : forceTrueB B lo hi a = true)
    (ht : Closed B t) (hl : lo ⊆ t) (hh : t ⊆ hi) : a ∈ t := by
  simp only [forceTrueB,Bool.and_eq_true] at h
  obtain ⟨_,h⟩ := h
  obtain ⟨cl,hcl,h⟩ := List.any_eq_true.1 h
  cases cl <;> simp only [Bool.false_eq_true] at h
  case gci body head =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb,he⟩ := h
    have he : head.filter (fun x => decide (x ∈ hi)) = [a] := beq_iff_eq.1 he
    obtain ⟨x,hx,hxt⟩ := SRIQ.closed_iff.1 ht body head hcl
      (fun x hx => hl (of_decide_eq_true (List.all_eq_true.1 hb x hx)))
    have hm : x ∈ head.filter (fun x => decide (x ∈ hi)) :=
      List.mem_filter.2 ⟨hx,decide_eq_true (hh hxt)⟩
    rw [he,List.mem_singleton] at hm
    simpa [hm] using hxt

def typeWalkUnits (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) : List (Finset (Fin n)) :=
  if partialTypeOK B lo (lo ∪ vars.toFinset) then
    match h : vars.find? (forceTrueB B lo (lo ∪ vars.toFinset)) with
    | some a => typeWalkUnits B (vars.erase a) (insert a lo)
    | none => match vars with
      | [] => [lo]
      | a :: rest => typeWalkUnits B rest lo ++ typeWalkUnits B rest (insert a lo)
  else []
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some h
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

theorem mem_typeWalkUnits (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo t : Finset (Fin n)) :
    t ∈ typeWalkUnits B vars lo ↔ Closed B t ∧ lo ⊆ t ∧ t ⊆ lo ∪ vars.toFinset := by
  rw [typeWalkUnits]
  split_ifs with hc
  · split
    next a ha =>
      rw [mem_typeWalkUnits]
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
        have hat := forceTrueB_sound (List.find?_some ha) ht hl hh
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
        rw [List.mem_append,mem_typeWalkUnits,mem_typeWalkUnits]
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
  all_goals simp_wf

def closedTypes (B : SRIQ.Ontology (Fin n) (Fin m)) : List (Finset (Fin n)) :=
  typeWalkUnits B (List.finRange n) ∅

theorem mem_closedTypes (B : SRIQ.Ontology (Fin n) (Fin m)) (t : Finset (Fin n)) :
    t ∈ closedTypes B ↔ Closed B t := by
  simp [closedTypes,mem_typeWalkUnits]

theorem closedTypes_exact (B : SRIQ.Ontology (Fin n) (Fin m)) (t : Finset (Fin n)) :
    t ∈ closedTypes B ↔ t ∈ (allTypesN n).filter (fun t => decide (Closed B t)) := by
  simp [mem_closedTypes,mem_allTypesN]


theorem of_mem_funsL {α : Type} {L : List α} {k : Nat} {f : Fin k → α}
    (hf : f ∈ funsL L k) : ∀ i, f i ∈ L := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨g,hg,hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨a,ha,heq⟩ := List.mem_map.1 hf
    subst f
    intro i
    exact Fin.cases ha (fun j => ih hg j) i

theorem funsAny_true_iff {α : Type} (L : List α) (k : Nat) (accept : (Fin k → α) → Bool) :
    funsAny L k accept = true ↔ ∃ f, (∀ i, f i ∈ L) ∧ accept f = true := by
  rw [funsAny_eq,List.any_eq_true]
  exact ⟨fun ⟨f,hf,ha⟩ => ⟨f,of_mem_funsL hf,ha⟩,
    fun ⟨f,hf,ha⟩ => ⟨f,mem_funsL f hf,ha⟩⟩

theorem funsAny_congr_members {α : Type} (L L' : List α)
    (hL : ∀ x, x ∈ L ↔ x ∈ L') (k : Nat) (accept : (Fin k → α) → Bool) :
    funsAny L k accept = funsAny L' k accept := by
  apply Bool.eq_iff_iff.2
  simp only [funsAny_true_iff,hL]

theorem funsAny_closedTypes (B : SRIQ.Ontology (Fin n) (Fin m))
    (k : Nat) (accept : (Fin k → Finset (Fin n)) → Bool) :
    funsAny (closedTypes B) k accept =
      funsAny ((allTypesN n).filter fun t => decide (Closed B t)) k accept :=
  funsAny_congr_members _ _ (closedTypes_exact B) k accept


/-- Consume assignments immediately rather than allocating the result list. -/
def typeWalkUnitsAny (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) (accept : Finset (Fin n) → Bool) : Bool :=
  if partialTypeOK B lo (lo ∪ vars.toFinset) then
    match h : vars.find? (forceTrueB B lo (lo ∪ vars.toFinset)) with
    | some a => typeWalkUnitsAny B (vars.erase a) (insert a lo) accept
    | none => match vars with
      | [] => accept lo
      | a :: rest => typeWalkUnitsAny B rest lo accept || typeWalkUnitsAny B rest (insert a lo) accept
  else false
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some h
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

theorem typeWalkUnitsAny_eq (B : SRIQ.Ontology (Fin n) (Fin m))
    (vars : List (Fin n)) (lo : Finset (Fin n)) (accept : Finset (Fin n) → Bool) :
    typeWalkUnitsAny B vars lo accept = (typeWalkUnits B vars lo).any accept := by
  rw [typeWalkUnitsAny,typeWalkUnits]
  split_ifs with hc
  · split
    next a ha => exact typeWalkUnitsAny_eq B (vars.erase a) (insert a lo) accept
    next ha =>
      cases vars with
      | nil => simp
      | cons a rest =>
        dsimp only
        rw [List.any_append,typeWalkUnitsAny_eq B rest lo accept,
          typeWalkUnitsAny_eq B rest (insert a lo) accept]
  · rfl
termination_by vars.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some (by assumption)
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    omega
  all_goals simp_wf

def closedTypesAny (B : SRIQ.Ontology (Fin n) (Fin m)) (accept : Finset (Fin n) → Bool) : Bool :=
  typeWalkUnitsAny B (List.finRange n) ∅ accept

theorem closedTypesAny_eq (B : SRIQ.Ontology (Fin n) (Fin m)) (accept : Finset (Fin n) → Bool) :
    closedTypesAny B accept = (closedTypes B).any accept := typeWalkUnitsAny_eq _ _ _ _

def funsClosedAny (B : SRIQ.Ontology (Fin n) (Fin m)) : (k : Nat) → ((Fin k → Finset (Fin n)) → Bool) → Bool
  | 0,accept => accept Fin.elim0
  | k + 1,accept => funsClosedAny B k fun f => closedTypesAny B fun x => accept (Fin.cons x f)

theorem funsClosedAny_eq (B : SRIQ.Ontology (Fin n) (Fin m)) (k : Nat)
    (accept : (Fin k → Finset (Fin n)) → Bool) :
    funsClosedAny B k accept = funsAny (closedTypes B) k accept := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [funsClosedAny,funsAny,ih,closedTypesAny_eq]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.partialTypeOK_self
#print axioms ContextCalculus.SRIQN.Proc.mem_typeWalk
#print axioms ContextCalculus.SRIQN.Proc.closedTypes_exact

#print axioms ContextCalculus.SRIQN.Proc.funsAny_closedTypes

#print axioms ContextCalculus.SRIQN.Proc.typeWalkUnitsAny_eq
#print axioms ContextCalculus.SRIQN.Proc.funsClosedAny_eq
