import ContextCalculus.SRIQN.Core
import ContextCalculus.SRIQ.Procedure

/-!
# Finite slots for counted neighbours in arbitrary models

Every element of a model has only finitely many neighbours counted by an
active at-most clause. Their number is bounded by the sum of the ontology's
upper bounds, even when the model's domain is infinite. This supplies the
branching bound for model-guided nominal introduction, including at promoted
anonymous roots. It does not prove a bound on promotion depth or termination.
-/

namespace ContextCalculus.SRIQN

open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (upperL mem_upperL typeOf labelOf mem_typeOf mem_labelOf)

variable {CName Role D : Type} {B : SRIQ.Ontology CName Role}
variable (I : Interp D CName Role)

/-- One upper clause supplies an exact finite neighbour set. Inactive clauses
supply the empty set, without requiring that the model domain be finite. -/
theorem upper_neighbours_bound (hI : SRIQ.models I B)
    {a b : CName} {k : Nat} {R : RoleT Role}
    (hcl : SRIQ.Clause.atMost a k R b ∈ B) (x : D) :
    ∃ E : Finset D, (∀ y, y ∈ E ↔ I.c a x ∧ I.rt R x y ∧ I.c b y) ∧ E.card ≤ k := by
  classical
  by_cases ha : I.c a x
  · have hb := hI _ hcl x ha
    have hf : {y | I.rt R x y ∧ I.c b y}.Finite := by
      by_contra hi
      obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (k + 1)
      have hle := hb F.toList F.nodup_toList (fun y hy => hF (Finset.mem_toList.1 hy))
      simp only [Finset.length_toList, hcard] at hle
      omega
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro y
      simp [ha]
    · have hle := hb hf.toFinset.toList hf.toFinset.nodup_toList
        (fun y hy => hf.mem_toFinset.1 (Finset.mem_toList.1 hy))
      simpa using hle
  · exact ⟨∅, by simp [ha], Nat.zero_le _⟩

private theorem upper_list_neighbours_bound (hI : SRIQ.models I B) (x : D)
    (L : List (CName × Nat × RoleT Role × CName))
    (hL : ∀ q ∈ L, SRIQ.Clause.atMost q.1 q.2.1 q.2.2.1 q.2.2.2 ∈ B) :
    ∃ E : Finset D,
      (∀ y, y ∈ E ↔ ∃ q ∈ L, I.c q.1 x ∧ I.rt q.2.2.1 x y ∧ I.c q.2.2.2 y) ∧
      E.card ≤ (L.map fun q => q.2.1).sum := by
  classical
  induction L with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons q L ih =>
    obtain ⟨E, hE, hEc⟩ := upper_neighbours_bound I hI (hL q (by simp)) x
    obtain ⟨F, hF, hFc⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    refine ⟨E ∪ F, ?_, ?_⟩
    · intro y
      simp only [Finset.mem_union, hE, hF, List.mem_cons]
      simp only [exists_eq_or_imp]
    · simpa using (Finset.card_union_le E F).trans (Nat.add_le_add hEc hFc)

variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]

/-- Exact finite set of all neighbours counted by any active upper clause.
No `IsC2a`, finite-domain, nominal, or role-chain restriction is assumed. -/
theorem counted_neighbours_bound (hI : SRIQ.models I B) (x : D) :
    ∃ E : Finset D,
      (∀ y, y ∈ E ↔ Counted B (typeOf I x) (labelOf I x y) (typeOf I y)) ∧
      E.card ≤ ((upperL B).map fun q => q.2.1).sum := by
  obtain ⟨E, hE, hcard⟩ := upper_list_neighbours_bound I hI x (upperL B)
    (fun _ hq => mem_upperL.1 hq)
  refine ⟨E, ?_, hcard⟩
  intro y
  rw [hE]
  constructor
  · rintro ⟨⟨a, k, R, b⟩, hq, ha, hR, hb⟩
    exact ⟨a, k, R, b, mem_upperL.1 hq, (mem_typeOf I).2 ha,
      (mem_labelOf I).2 hR, (mem_typeOf I).2 hb⟩
  · rintro ⟨a, k, R, b, hcl, ha, hR, hb⟩
    exact ⟨(a, k, R, b), mem_upperL.2 hcl, (mem_typeOf I).1 ha,
      (mem_labelOf I).1 hR, (mem_typeOf I).1 hb⟩

/-- A duplicate-free list of promoted children counted at one parent fits
within the same bound, regardless of whether parent or children are named. -/
theorem counted_promotions_length (hI : SRIQ.models I B) (x : D)
    (L : List D) (hnd : L.Nodup)
    (hc : ∀ y ∈ L, Counted B (typeOf I x) (labelOf I x y) (typeOf I y)) :
    L.length ≤ ((upperL B).map fun q => q.2.1).sum := by
  classical
  obtain ⟨E, hE, hcard⟩ := counted_neighbours_bound I hI x
  have hs : L.toFinset ⊆ E := fun y hy => (hE y).2 (hc y (List.mem_toFinset.1 hy))
  have hle := (Finset.card_le_card hs).trans hcard
  simpa [List.toFinset_card_of_nodup hnd] using hle

/-- A family of distinct promotion slots at one parent has bounded size.
The slot labels are arbitrary; they need not be nominal names. -/
theorem counted_promotions_card (hI : SRIQ.models I B) (x : D)
    {K : Type} [Fintype K] (v : K → D) (hv : Function.Injective v)
    (hc : ∀ c, Counted B (typeOf I x) (labelOf I x (v c)) (typeOf I (v c))) :
    Fintype.card K ≤ ((upperL B).map fun q => q.2.1).sum := by
  classical
  obtain ⟨E, hE, hcard⟩ := counted_neighbours_bound I hI x
  have hs : Finset.univ.image v ⊆ E := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hy
    exact (hE (v c)).2 (hc c)
  have hle := (Finset.card_le_card hs).trans hcard
  simpa only [Finset.card_image_of_injective _ hv, Finset.card_univ] using hle

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.upper_neighbours_bound
#print axioms ContextCalculus.SRIQN.counted_neighbours_bound
#print axioms ContextCalculus.SRIQN.counted_promotions_length

#print axioms ContextCalculus.SRIQN.counted_promotions_card
