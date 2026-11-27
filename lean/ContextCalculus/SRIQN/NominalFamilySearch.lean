import ContextCalculus.SRIQN.NominalCoreTypes
import ContextCalculus.SRIQN.BidirectionalTypes
import ContextCalculus.SRIQN.NominalPartition

/-! Streaming core families with exact nominal ownership. Previously assigned
nominals are excluded immediately; the final element must carry all remaining
nominals. No placement or model is preferred or discarded. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQ (Closed)
variable {n m : Nat}

def typesBetweenAny (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) (accept : Finset (Fin n) → Bool) : Bool :=
  typeWalkUnitsAny B ((List.finRange n).filter (fun a => decide (a ∈ hi ∧ a ∉ lo))) lo accept

theorem typesBetweenAny_iff (B : SRIQ.Ontology (Fin n) (Fin m))
    (lo hi : Finset (Fin n)) (accept : Finset (Fin n) → Bool) (hsub : lo ⊆ hi) :
    typesBetweenAny B lo hi accept = true ↔
      ∃ t, Closed B t ∧ lo ⊆ t ∧ t ⊆ hi ∧ accept t = true := by
  have he : lo ∪ (((List.finRange n).filter
      (fun a => decide (a ∈ hi ∧ a ∉ lo))).toFinset) = hi := by
    ext a
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact hsub h
      · exact h
    · intro h
      by_cases hl : a ∈ lo
      · exact Or.inl hl
      · exact Or.inr ⟨h,hl⟩
  simp only [typesBetweenAny,typeWalkUnitsAny_eq,List.any_eq_true,mem_typeWalkUnits,he]
  aesop

def nominalFamilyAny (B : SRIQ.Ontology (Fin n) (Fin m))
    (N : Finset (Fin n)) : (k : Nat) → Finset (Fin n) →
      ((Fin k → Finset (Fin n)) → Bool) → Bool
  | 0,todo,accept => decide (todo = ∅) && accept Fin.elim0
  | k + 1,todo,accept =>
      typesBetweenAny B (if k = 0 then todo else ∅) (Finset.univ \ (N \ todo))
        (fun head => nominalFamilyAny B N k (todo \ head)
          (fun tail => accept (Fin.cons head tail)))

theorem nominalFamilyAny_iff (B : SRIQ.Ontology (Fin n) (Fin m))
    (N : Finset (Fin n)) (k : Nat) (todo : Finset (Fin n))
    (accept : (Fin k → Finset (Fin n)) → Bool) (hsub : todo ⊆ N) :
    nominalFamilyAny B N k todo accept = true ↔
      ∃ ty, (∀ c, Closed B (ty c)) ∧ NominalPartition N todo ty ∧ accept ty = true := by
  induction k generalizing todo with
  | zero =>
      simp only [nominalFamilyAny,Bool.and_eq_true,decide_eq_true_eq,nominalPartition_nil]
      constructor
      · rintro ⟨ht,ha⟩
        exact ⟨Fin.elim0,fun c => Fin.elim0 c,ht,ha⟩
      · rintro ⟨ty,_,ht,ha⟩
        have he : ty = Fin.elim0 := funext (fun c => Fin.elim0 c)
        exact ⟨ht,by simpa [he] using ha⟩
  | succ k ih =>
      have hlo : (if k = 0 then todo else ∅) ⊆ Finset.univ \ (N \ todo) := by
        intro a ha
        simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
        split_ifs at ha with hk
        · exact fun h => h.2 ha
        · exact False.elim (Finset.notMem_empty a ha)
      rw [nominalFamilyAny,typesBetweenAny_iff _ _ _ _ hlo]
      constructor
      · rintro ⟨head,hc,hl,hh,ht⟩
        obtain ⟨tail,htc,htp,hta⟩ := (ih _ _ (fun _ ha => hsub (Finset.mem_sdiff.1 ha).1)).1 ht
        refine ⟨Fin.cons head tail,?_,(nominalPartition_cons N todo head tail hsub).2 ⟨?_,htp⟩,hta⟩
        · intro c
          cases c using Fin.cases with
          | zero => simpa using hc
          | succ c => simpa using htc c
        · intro a ha hah
          have hn := (Finset.mem_sdiff.1 (hh hah)).2
          by_contra hnt
          exact hn (Finset.mem_sdiff.2 ⟨ha,hnt⟩)
      · rintro ⟨ty,hc,hp,ha⟩
        have he : Fin.cons (ty 0) (fun c => ty c.succ) = ty := by
          funext c
          cases c using Fin.cases <;> rfl
        have hp' := (nominalPartition_cons N todo (ty 0) (fun c => ty c.succ) hsub).1
          (by simpa only [he] using hp)
        refine ⟨ty 0,hc 0,?_,?_,?_⟩
        · split_ifs with hk
          · subst k
            have ht := (nominalPartition_nil N (todo \ ty 0) (fun c => ty c.succ)).1 hp'.2
            exact Finset.sdiff_eq_empty_iff_subset.1 ht
          · exact Finset.empty_subset _
        · intro a hah
          exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,fun hn => (Finset.mem_sdiff.1 hn).2 (hp'.1 a (Finset.mem_sdiff.1 hn).1 hah)⟩
        · apply (ih _ _ (fun _ h => hsub (Finset.mem_sdiff.1 h).1)).2
          exact ⟨(fun c => ty c.succ),fun c => hc c.succ,hp'.2,by simpa only [he] using ha⟩

def funsOwnedNominalAny (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (k : Nat) (accept : (Fin k → Finset (Fin n)) → Bool) : Bool :=
  nominalFamilyAny (nominalCoreB B N) N.toFinset k N.toFinset accept

theorem funsOwnedNominalAny_iff (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (k : Nat) (accept : (Fin k → Finset (Fin n)) → Bool) :
    funsOwnedNominalAny B N k accept = true ↔
      ∃ ty, (∀ c, Closed B (ty c) ∧ (N = [] ∨ ∃ a ∈ N, a ∈ ty c)) ∧
        NomOK N ty ∧ accept ty = true := by
  simp only [funsOwnedNominalAny,nominalFamilyAny_iff _ _ _ _ _ (Finset.Subset.refl _),
    closed_nominalCoreB,nominalPartition_root]

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.typesBetweenAny_iff
#print axioms ContextCalculus.SRIQN.Proc.nominalFamilyAny_iff
#print axioms ContextCalculus.SRIQN.Proc.funsOwnedNominalAny_iff
