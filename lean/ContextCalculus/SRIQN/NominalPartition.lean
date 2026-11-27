import ContextCalculus.SRIQN.Core
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact remaining nominal ownership for recursive core-type generation.
A nominal already assigned to a preceding core element cannot appear again. -/
namespace ContextCalculus.SRIQN.Proc
variable {n k : Nat}

def NominalPartition (N todo : Finset (Fin n)) (ty : Fin k → Finset (Fin n)) : Prop :=
  (∀ a ∈ todo, ∃! c, a ∈ ty c) ∧
  (∀ c a, a ∈ N → a ∈ ty c → a ∈ todo)

theorem nominalPartition_nil (N todo : Finset (Fin n)) (ty : Fin 0 → Finset (Fin n)) :
    NominalPartition N todo ty ↔ todo = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.2
    intro a ha
    obtain ⟨c,_,_⟩ := h.1 a ha
    exact Fin.elim0 c
  · rintro rfl
    exact ⟨by simp,fun c => Fin.elim0 c⟩

theorem nominalPartition_cons (N todo head : Finset (Fin n))
    (tail : Fin k → Finset (Fin n)) (hsub : todo ⊆ N) :
    NominalPartition N todo (Fin.cons head tail) ↔
      (∀ a ∈ N, a ∈ head → a ∈ todo) ∧ NominalPartition N (todo \ head) tail := by
  constructor
  · intro h
    refine ⟨fun a ha hh => h.2 0 a ha (by simpa using hh),?_,?_⟩
    · intro a ha
      obtain ⟨hat,han⟩ := Finset.mem_sdiff.1 ha
      obtain ⟨c,hc,hu⟩ := h.1 a hat
      cases c using Fin.cases with
      | zero => exact False.elim (han (by simpa using hc))
      | succ c =>
        refine ⟨c,by simpa using hc,fun d hd => ?_⟩
        exact Fin.succ_injective k (hu d.succ (by simpa using hd))
    · intro c a ha hc
      have hat := h.2 c.succ a ha (by simpa using hc)
      refine Finset.mem_sdiff.2 ⟨hat,?_⟩
      intro hh
      obtain ⟨owner,_,unique⟩ := h.1 a hat
      have he0 := unique 0 (by simpa using hh)
      have hes := unique c.succ (by simpa using hc)
      exact Fin.succ_ne_zero c (hes.trans he0.symm)
  · rintro ⟨hh,ht⟩
    constructor
    · intro a ha
      by_cases hah : a ∈ head
      · refine ⟨0,by simpa using hah,?_⟩
        intro c hc
        cases c using Fin.cases with
        | zero => rfl
        | succ c =>
          have hn := (Finset.mem_sdiff.1 (ht.2 c a (hsub ha) (by simpa using hc))).2
          exact False.elim (hn hah)
      · obtain ⟨c,hc,hu⟩ := ht.1 a (Finset.mem_sdiff.2 ⟨ha,hah⟩)
        refine ⟨c.succ,by simpa using hc,?_⟩
        intro d hd
        cases d using Fin.cases with
        | zero => exact False.elim (hah (by simpa using hd))
        | succ d => exact congrArg Fin.succ (hu d (by simpa using hd))
    · intro c a ha hc
      cases c using Fin.cases with
      | zero => exact hh a ha (by simpa using hc)
      | succ c => exact (Finset.mem_sdiff.1 (ht.2 c a ha (by simpa using hc))).1

theorem nominalPartition_root (N : List (Fin n)) (ty : Fin k → Finset (Fin n)) :
    NominalPartition N.toFinset N.toFinset ty ↔ NomOK N ty := by
  simp only [NominalPartition,List.mem_toFinset,NomOK]
  exact ⟨And.left,fun h => ⟨h,fun _ _ ha _ => ha⟩⟩

end ContextCalculus.SRIQN.Proc
#print axioms ContextCalculus.SRIQN.Proc.nominalPartition_nil
#print axioms ContextCalculus.SRIQN.Proc.nominalPartition_cons
#print axioms ContextCalculus.SRIQN.Proc.nominalPartition_root
