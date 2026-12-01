import ELCore.Arms

/-! # The Sub arm: `core_process_sub` fires every rule of a popped `Sub(c, d)`. -/

namespace ELCore

open Aeneas Aeneas.Std Result ControlFlow
open elcore
open ContextCalculus.ELCompletion

variable {R L K : Type} {W : Nat}
  {IR : elcore.CoreRules R} {IL : elcore.CoreLabels L} {IK : elcore.CoreLinks K}
  {rules : R} {O : Ontology Nat Nat}
  {sub : L → Nat → Nat → Prop} {queue : L → List Item}
  {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}

local notation "S" => stOf sub queue edge prop

theorem sub_arm_ok (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
    (hR : RulesOK IR rules O) (l : L) (k : K) (c d : U32) :
    ArmOK W O sub queue edge prop (.sub c.val d.val) l k
      (elcore.core_process_sub IR IL IK rules l k c d) := by
  intro hgood hst
  have hcd : sub l c.val d.val := hst
  unfold elcore.core_process_sub
  apply WP.spec_bind (sub_nf1_ok hL k hR l c d hgood hcd)
  rintro l1 ⟨hg1, hgr1, h1⟩
  apply WP.spec_bind (fire_nf2_ok hL k hR l1 c d hg1 (hgr1.sub hcd))
  rintro l2 ⟨hg2, hgr2, h2⟩
  apply WP.spec_bind (sub_nf5_ok hL k hR l2 c d hg2 (hgr2.sub (hgr1.sub hcd)))
  rintro l3 ⟨hg3, hgr3, h3⟩
  apply WP.spec_bind (sub_nf3_ok hL hK hR l3 k c d hg3 (hgr3.sub (hgr2.sub (hgr1.sub hcd))))
  rintro ⟨l4, k1⟩ ⟨hg4, hgr4, h4⟩
  have g04 : Grow (S l k) (S l4 k1) := hgr1.trans (hgr2.trans (hgr3.trans hgr4))
  apply WP.spec_bind (Pₘ := fun l5 => Good W TOP BOT O (S l5 k1) ∧ Grow (S l4 k1) (S l5 k1) ∧
    (d.val = BOT → ∀ p r, edge k1 p r c.val → sub l5 p BOT))
  · split
    · rename_i hdb
      have hdb' : d.val = BOT := by rw [hdb]; exact core_bottom_val
      apply WP.spec_mono (sub_bottom_back_ok hL k1 hK l4 c hg4 (by
        rw [← hdb']; exact g04.sub hcd))
      rintro l5 ⟨hg5, hgr5, h5⟩
      exact ⟨hg5, hgr5, fun _ => h5⟩
    · rename_i hdb
      show WP.spec (ok l4) _
      rw [WP.spec_ok]
      refine ⟨hg4, Grow.refl _, fun h => absurd ?_ hdb⟩
      apply UScalar.eq_of_val_eq; rw [h]; exact core_bottom_val.symm
  rintro l5 ⟨hg5, hgr5, h5⟩
  apply WP.spec_mono (sub_nf4_ok hL k1 hK hR l5 c d hg5 (hgr5.sub (g04.sub hcd)))
  rintro ⟨l6, k2⟩ ⟨hg6, hgr6, h6r, h6j⟩
  have g46 : Grow (S l4 k1) (S l6 k2) := hgr5.trans hgr6
  have g36 : Grow (S l3 k) (S l6 k2) := hgr4.trans g46
  have g26 : Grow (S l2 k) (S l6 k2) := hgr3.trans g36
  have g16 : Grow (S l1 k) (S l6 k2) := hgr2.trans g26
  refine ⟨hg6, g04.trans g46, ?_⟩
  refine {
    nf1 := ?_, nf2l := ?_, nf2r := ?_, nf5 := ?_, nf4e := ?_, nf4s := ?_, bote := ?_,
    bots := ?_, nf3 := ?_, nf6 := ?_, nf7a := ?_, nf7b := ?_, reg := ?_ }
  · intro a s t hi hc; cases hi; exact g16.sub (h1 t hc)
  · intro a l' r t hi hr hc; cases hi; exact g26.sub (h2 r t (hgr1.sub hr) (Or.inl hc))
  · intro a l' r t hi hl hc; cases hi; exact g26.sub (h2 l' t (hgr1.sub hl) (Or.inr hc))
  · intro a s hi hc; cases hi; exact g36.sub (h3 hc)
  · intro a r t s hi; cases hi
  · intro a r t f s hi he hc; cases hi
    exact h6j a r s (hgr5.edge (g04.edge he)) hc
  · intro a r t hi; cases hi
  · intro a r t hi he
    obtain ⟨rfl, hdb⟩ := Item.sub.inj hi
    exact hgr6.sub (h5 hdb a r (g04.edge he))
  · intro a s r f hi hc; cases hi; exact (hgr5.trans hgr6).edge (h4 r f hc)
  · intro a r t s hi; cases hi
  · intro a r m r₂ t s hi; cases hi
  · intro a r m r₂ t s hi; cases hi
  · intro c' x r e hi hc; cases hi; exact h6r r e hc

end ELCore
