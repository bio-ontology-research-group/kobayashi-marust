import ELCore.SubArm

/-! # NF7 with the new edge second, and the Edge arm `core_process_edge`. -/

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

section

variable (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop) (hR : RulesOK IR rules O)
include hL hK hR

/-- **NF7, new edge second**: every edge `(a, r₀, c)` with a chain
`r₀ ∘ r ⊑ s` gives `(a, s, d)`. -/
theorem edge_nf7_in_ok (l : L) (k : K) (c r d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_nf7_in IR IL IK rules l k c r d) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ a r₀ s, edge k a r₀ c.val → Clause.nf7 r₀ r.val s ∈ O → edge p.2 a s d.val := by
  unfold elcore.core_edge_nf7_in
  apply WP.spec_bind (hK.in_roles_vec k c (hgood.edge_lt hcd).1)
  intro roles hroles
  have hcd' : Edge TOP BOT O c.val r.val d.val := hgood.sound (.edge _ _ _) hcd
  unfold elcore.core_edge_nf7_in_loop0
  apply WP.spec_mono (foreach_spec roles.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2))
    (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun i p => ∀ hi : i < roles.length, ∀ a s, edge k a (roles.val[i]'hi).val c.val →
      Clause.nf7 (roles.val[i]'hi).val r.val s ∈ O → edge p.2 a s d.val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj a s h1 h2 => hpq.edge (hP hj a s h1 h2)) ?_ ?_ (l, k, 0#usize)
    ⟨hgood, Grow.refl _⟩)
  · rintro p ⟨⟨hg, _⟩, hgr, hP⟩
    refine ⟨hg, hgr, fun a r₀ s he hs => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hroles a r₀ he
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj a s he hs
  · rintro ⟨l1, k1, i⟩ ⟨hI, hgr1⟩ hi
    simp only at hI hgr1 hi
    simp only [elcore.core_edge_nf7_in_loop0.body]
    rw [if_pos (show i < alloc.vec.Vec.len roles by
      show i.val < (alloc.vec.Vec.len roles).val; rw [alloc.vec.Vec.len_val]; exact hi)]
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec roles i hi)
    rintro r₀ rfl
    apply WP.spec_bind (hR.nf7 _ r)
    intro sups hsups
    apply WP.spec_bind (core.slice.Slice.is_empty_spec sups)
    intro b hb
    have hroles_len : roles.length ≤ Usize.max := by have := roles.property; scalar_tac
    cases b with
    | true =>
      show WP.spec (do let i2 ← i + 1#usize; ok (cont (l1, k1, i2))) _
      apply WP.spec_bind (incr_spec i hroles_len hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      refine ⟨(l1, k1, i'), rfl, by simpa using hi', ⟨hI, hgr1⟩, Grow.refl _, fun _ a s _ hs => ?_⟩
      obtain ⟨x, hx, -⟩ := (hsups s).mpr hs
      have : sups.length = 0 := by simpa using hb.symm
      simp [Slice.length] at this
      simp [this] at hx
    | false =>
      show WP.spec (do
        let ps ← IK.parents_vec k1 c (roles.val[i.val])
        let (labels1, links1) ← elcore.core_edge_nf7_in_loop0_loop0 IR IL IK rules l1 k1 r d
          (roles.val[i.val]) ps 0#usize
        let i2 ← i + 1#usize
        ok (cont (labels1, links1, i2))) _
      apply WP.spec_bind (hK.parents_vec k1 c _)
      intro ps hps
      have hcd1 : Edge TOP BOT O c.val r.val d.val := hcd'
      -- the inner loop over the parents
      apply WP.spec_bind (foreach_spec ps.length (fun x : L × K × Usize => x.2.2.val)
        (fun x => (x.1, x.2.1))
        (fun x => elcore.core_edge_nf7_in_loop0_loop0.body IR IL IK rules r d
          (roles.val[i.val]) ps x.1 x.2.1 x.2.2)
        (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
        (fun j p => ∀ hj : j < ps.length, ∀ s, Clause.nf7 (roles.val[i.val]).val r.val s ∈ O →
          edge p.2 (ps.val[j]'hj).val s d.val)
        (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
        (fun j p q hpq hP hj s hs => hpq.edge (hP hj s hs)) ?_ ?_ (l1, k1, 0#usize) hI)
      · rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hP2⟩
        apply WP.spec_bind (incr_spec i hroles_len hi)
        rintro i' hi'
        simp only [WP.spec_ok]
        refine ⟨(l2, k2, i'), rfl, by simpa using hi', ⟨hg2, hgr1.trans hgr2⟩, hgr2,
          fun _ a s ha hs => ?_⟩
        obtain ⟨x, hx, rfl⟩ := (hps a).mpr (hgr1.edge ha)
        obtain ⟨j, hj, rfl⟩ := exists_index hx
        exact hP2 j (Nat.zero_le _) hj hj s hs
      · rintro ⟨l2, k2, j⟩ hI2 hj
        simp only at hI2 hj
        simp only [elcore.core_edge_nf7_in_loop0_loop0.body]
        rw [if_pos (show j < alloc.vec.Vec.len ps by
          show j.val < (alloc.vec.Vec.len ps).val; rw [alloc.vec.Vec.len_val]; exact hj)]
        rw [alloc.vec.Vec.index_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ps j hj)
        rintro p rfl
        have hpc : Edge TOP BOT O (ps.val[j.val]).val (roles.val[i.val]).val c.val :=
          hI.sound (.edge _ _ _) ((hps _).mp ⟨_, List.getElem_mem hj, rfl⟩)
        apply WP.spec_bind (fire_nf7_ok hL hK hR l2 k2 _ _ r d hI2
          (fun T hT => Edge.nf7 hpc hcd1 hT)
          (hI.edge_lt ((hps _).mp ⟨_, List.getElem_mem hj, rfl⟩)).1)
        rintro ⟨l3, k3⟩ ⟨hg3, hgr3, hs3⟩
        apply WP.spec_bind (incr_spec j (n := ps.length) (by have := ps.property; scalar_tac) hj)
        rintro j' hj'
        simp only [WP.spec_ok]
        exact ⟨(l3, k3, j'), rfl, by simpa using hj', hg3, hgr3, fun _ s hs => hs3 s hs⟩
      · rintro ⟨l2, k2, j⟩ _ hj
        simp only at hj
        simp only [elcore.core_edge_nf7_in_loop0_loop0.body]
        rw [if_neg (show ¬ j < alloc.vec.Vec.len ps by
          show ¬ j.val < (alloc.vec.Vec.len ps).val; rw [alloc.vec.Vec.len_val]; exact hj)]
        simp
  · rintro ⟨l1, k1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_edge_nf7_in_loop0.body]
    rw [if_neg (show ¬ i < alloc.vec.Vec.len roles by
      show ¬ i.val < (alloc.vec.Vec.len roles).val; rw [alloc.vec.Vec.len_val]; exact hi)]
    simp

end

end ELCore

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

theorem edge_arm_ok (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
    (hR : RulesOK IR rules O) (l : L) (k : K) (c r d : U32) :
    ArmOK W O sub queue edge prop (.edge c.val r.val d.val) l k
      (elcore.core_process_edge IR IL IK rules l k c r d) := by
  intro hgood hst
  have hcd : edge k c.val r.val d.val := hst
  unfold elcore.core_process_edge
  apply WP.spec_bind hR.has_nf4
  intro b4 hb4
  apply WP.spec_bind (Pₘ := fun l1 => Good W TOP BOT O (S l1 k) ∧ Grow (S l k) (S l1 k) ∧
    ∀ e, prop k d.val r.val e → sub l1 c.val e)
  · split
    · exact edge_nf4_ok hL k hK l c r d hgood hcd
    · rename_i hb
      show WP.spec (ok l) _
      rw [WP.spec_ok]
      refine ⟨hgood, Grow.refl _, fun e he => ?_⟩
      obtain ⟨x, _, hx⟩ := hgood.propSound (c := d.val) (r := r.val) (e := e) he
      exact absurd hx (hb4 (by simpa using hb) _ _ _)
  rintro l1 ⟨hg1, hgr1, h1⟩
  apply WP.spec_bind (edge_bottom_ok hL k l1 c d r.val hg1 hcd)
  rintro l2 ⟨hg2, hgr2, h2⟩
  apply WP.spec_bind hR.has_nf7
  intro b7 hb7
  have g02 : Grow (S l k) (S l2 k) := hgr1.trans hgr2
  apply WP.spec_bind (Pₘ := fun p => Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l2 k) (S p.1 p.2) ∧
    (∀ r₂ t s, edge k d.val r₂ t → Clause.nf7 r.val r₂ s ∈ O → edge p.2 c.val s t) ∧
    (∀ a r₀ s, edge k a r₀ c.val → Clause.nf7 r₀ r.val s ∈ O → edge p.2 a s d.val))
  · split
    · apply WP.spec_bind (edge_nf7_out_ok hL hK hR l2 k c r d hg2 hcd)
      rintro ⟨l3, k3⟩ ⟨hg3, hgr3, h3⟩
      apply WP.spec_mono (edge_nf7_in_ok hL hK hR l3 k3 c r d hg3 (hgr3.edge hcd))
      rintro ⟨l4, k4⟩ ⟨hg4, hgr4, h4⟩
      exact ⟨hg4, hgr3.trans hgr4, fun r₂ t s he hs => hgr4.edge (h3 r₂ t s he hs),
        fun a r₀ s he hs => h4 a r₀ s (hgr3.edge he) hs⟩
    · rename_i hb
      show WP.spec (ok (l2, k)) _
      rw [WP.spec_ok]
      have hno := hb7 (by simpa using hb)
      exact ⟨hg2, Grow.refl _, fun _ _ s _ hs => absurd hs (hno _ _ _),
        fun _ _ s _ hs => absurd hs (hno _ _ _)⟩
  rintro ⟨l3, k3⟩ ⟨hg3, hgr3, h3o, h3i⟩
  have g03 : Grow (S l k) (S l3 k3) := g02.trans hgr3
  apply WP.spec_mono (edge_lift_ok hL hK hR l3 k3 c r d hg3 (g03.edge hcd))
  rintro ⟨l5, k5⟩ ⟨hg5, hgr5, h5⟩
  refine ⟨hg5, g03.trans hgr5, ?_⟩
  refine {
    nf1 := ?_, nf2l := ?_, nf2r := ?_, nf5 := ?_, nf4e := ?_, nf4s := ?_, bote := ?_,
    bots := ?_, nf3 := ?_, nf6 := ?_, nf7a := ?_, nf7b := ?_, reg := ?_ }
  · intro a s t hi; cases hi
  · intro a l' r' t hi; cases hi
  · intro a l' r' t hi; cases hi
  · intro a s hi; cases hi
  · intro a r' t s hi hp; cases hi
    exact (hgr2.trans (hgr3.trans hgr5)).sub (h1 s hp)
  · intro a r' t f s hi; cases hi
  · intro a r' t hi hb; cases hi
    exact (hgr3.trans hgr5).sub (h2 (hgr1.sub hb))
  · intro a r' t hi; cases hi
  · intro a s r' f hi; cases hi
  · intro a r' t s hi hc; cases hi; exact h5 s hc
  · intro a r' m r₂ t s hi he hc; cases hi
    exact hgr5.edge (h3o r₂ t s he hc)
  · intro a r' m r₂ t s hi he hc; cases hi
    exact hgr5.edge (h3i a r' s he hc)
  · intro c' x r' e hi; cases hi

/-- **Both arms**, for instances meeting the contracts. -/
theorem armsOK (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
    (hR : RulesOK IR rules O) : ArmsOK W IR IL IK rules O sub queue edge prop :=
  ⟨fun l k c d => sub_arm_ok hL hK hR l k c d, fun l k c r d => edge_arm_ok hL hK hR l k c r d⟩

end ELCore
