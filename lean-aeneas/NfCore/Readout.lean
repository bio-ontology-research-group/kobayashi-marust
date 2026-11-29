import NfCore.Pair

/-!
# The readout from labels to published rows (`nfcore::nf_row`, `nf_flag`)

`row_spec`: `nf_row sups cid out` appends exactly the members of the label
`sups` other than `cid` and `⊤`, in label order; `row_mem` the membership
form. `flag_spec`: `nf_flag l` answers `true` exactly when `⊥` is in `l`.
With `ELCore.core_init_exact` (for a seeded context `a ≠ ⊥`, `b` or `⊥` is
in `L(a)` exactly when the normal forms entail `a ⊑ b`; `⊥ ∈ L(⊤)` exactly
when they are inconsistent) this is the reading of the published rows.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore

def keep (cid : U32) (d : U32) : Bool := d != cid && d != NF_TOP

theorem row_spec (sups : Slice U32) (cid : U32) (out : alloc.vec.Vec U32)
    (hcap : out.val.length + sups.val.length ≤ Usize.max) :
    nf_row sups cid out ⦃ r => r.val = out.val ++ sups.val.filter (keep cid) ⦄ := by
  unfold nf_row nf_row_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => sups.val.length - p.2.val)
    (fun p => p.2.val ≤ sups.val.length ∧ p.1.val = out.val ++ (sups.val.take p.2.val).filter (keep cid))
  · rintro ⟨o, i⟩ ⟨hle, ho⟩
    simp only at hle ho ⊢
    unfold nf_row_loop.body
    by_cases hlt : i < Slice.len sups
    · rw [if_pos hlt]
      have hlt' : i.val < sups.val.length := by have := Slice.len_val sups; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec sups i hlt'); rintro d hd
      have hol : o.val.length < Usize.max := by
        have := List.length_filter_le (keep cid) (sups.val.take i.val)
        rw [ho, List.length_append]; simp at this; omega
      apply WP.spec_bind (Pₘ := fun o1 : alloc.vec.Vec U32 =>
        o1.val = o.val ++ (if keep cid d then [d] else []))
      · by_cases h1 : (d != cid) = true
        · rw [if_pos h1]
          by_cases h2 : (d != NF_TOP) = true
          · rw [if_pos h2]
            apply WP.spec_mono (alloc.vec.Vec.push_spec o d hol)
            intro o1 h; rw [h]; simp [keep, h1, h2]
          · rw [if_neg h2, WP.spec_ok]; simp [keep, h1, h2]
        · rw [if_neg h1, WP.spec_ok]; simp [keep, h1]
      rintro o1 ho1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)); rintro i1 hi1
      rw [WP.spec_ok]
      simp only
      have hi1' : i1.val = i.val + 1 := by simpa using hi1
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [ho1, ho, hi1', take_snoc _ _ hlt', List.filter_append, hd]
      simp only [List.append_assoc]
      congr 1
      by_cases hk : keep cid sups.val[i.val] = true <;> simp [hk]
    · rw [if_neg hlt, WP.spec_ok]
      have : i.val = sups.val.length := by
        have : ¬ i.val < sups.val.length := fun h => hlt (by have := Slice.len_val sups; scalar_tac)
        omega
      simp only
      rw [ho, this, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem row_mem (sups : Slice U32) (cid : U32) (out : alloc.vec.Vec U32)
    (hcap : out.val.length + sups.val.length ≤ Usize.max) :
    nf_row sups cid out ⦃ r => ∀ d, d ∈ r.val ↔ d ∈ out.val ∨ (d ∈ sups.val ∧ d ≠ cid ∧ d.val ≠ 0) ⦄ := by
  apply WP.spec_mono (row_spec sups cid out hcap)
  intro r hr d
  rw [hr, List.mem_append, List.mem_filter]
  have ht : NF_TOP = 0#u32 := by unfold NF_TOP; rfl
  constructor
  · rintro (h | ⟨h, hk⟩)
    · exact Or.inl h
    · simp only [keep, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      refine Or.inr ⟨h, hk.1, fun e => hk.2 ?_⟩
      rw [ht]; exact UScalar.eq_of_val_eq e
  · rintro (h | ⟨h, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      simp only [keep, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨h1, fun e => h2 ?_⟩
      rw [e, ht]; rfl

theorem flag_spec (l : Slice U32) : nf_flag l ⦃ b => (b = true ↔ NF_BOTTOM ∈ l.val) ⦄ := by
  unfold nf_flag nf_flag_loop
  apply loop.spec_decr_nat (fun i : Usize => l.val.length - i.val)
    (fun i => i.val ≤ l.val.length ∧ NF_BOTTOM ∉ l.val.take i.val)
  · rintro i ⟨hle, hn⟩
    unfold nf_flag_loop.body
    by_cases hlt : i < Slice.len l
    · rw [if_pos hlt]
      have hlt' : i.val < l.val.length := by have := Slice.len_val l; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec l i hlt'); rintro d hd
      by_cases hb : d = NF_BOTTOM
      · rw [if_pos hb, WP.spec_ok]
        simp only [true_iff]
        rw [← hb, hd]; exact List.getElem_mem _
      · rw [if_neg hb]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)); rintro i1 hi1
        rw [WP.spec_ok]
        simp only
        have hi1' : i1.val = i.val + 1 := by simpa using hi1
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi1', take_snoc _ _ hlt', List.mem_append, ← hd]
        rintro (h | h)
        · exact hn h
        · simp at h; exact hb h.symm
    · rw [if_neg hlt, WP.spec_ok]
      have : i.val = l.val.length := by
        have : ¬ i.val < l.val.length := fun h => hlt (by have := Slice.len_val l; scalar_tac)
        omega
      rw [this, List.take_length] at hn
      simp only [Bool.false_eq_true, false_iff]
      exact hn
  · exact ⟨by simp, by simp⟩

end NfCore
