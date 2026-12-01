import ELCore.Main

/-!
# The start store: `core_seed_labels`, `core_seed_reflexive`, then the loop

`elcomplete::init_state` and `seed_reflexive_edges` now run the translated
`core_seed_labels` (`C ⊑ C`, `C ⊑ ⊤` for every context but `⊥`) and
`core_seed_reflexive` (`(C, R, C)` for every context but `⊥` and every listed
role) on an empty store. `core_init_exact` composes them with
`core_saturate`: from the empty store, the three translated functions return,
do not panic, and give exactly the entailed subsumers for every seeded
context and the inconsistency flag. What remains assumed is about the inputs
(the context list holds every NF3 filler and `⊤`, the role list holds every
reflexive role and only roles whose self-edges are derivable), and the trait
contracts.
-/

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

@[simp] theorem core_top_val : (elcore.CORE_TOP).val = TOP := by
  unfold elcore.CORE_TOP; rfl

theorem ne_bot_of_bne {c : U32} (h : (c != elcore.CORE_BOTTOM) = true) : c.val ≠ BOT := by
  intro hc
  have : c = elcore.CORE_BOTTOM := UScalar.eq_of_val_eq (by rw [hc, core_bottom_val])
  simp [this] at h

theorem bot_of_not_bne {c : U32} (h : ¬ (c != elcore.CORE_BOTTOM) = true) : c.val = BOT := by
  simpa using h

section Seed

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- `core_seed_labels`: `c ⊑ c` and `c ⊑ ⊤` for every listed context but `⊥`. -/
theorem seed_labels_ok (l : L) (cs : Slice U32) (hgood : Good W TOP BOT O (S l k))
    (hcs : ∀ x ∈ cs.val, x.val < W) :
    WP.spec (elcore.core_seed_labels IL l cs) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ x ∈ cs.val, x.val ≠ BOT → sub l' x.val x.val ∧ sub l' x.val TOP := by
  unfold elcore.core_seed_labels elcore.core_seed_labels_loop
  apply WP.spec_mono (foreach_spec cs.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < cs.length, (cs.val[j]'hj).val ≠ BOT →
      sub l' (cs.val[j]'hj).val (cs.val[j]'hj).val ∧ sub l' (cs.val[j]'hj).val TOP)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj hne => ⟨hab.sub (hP hj hne).1, hab.sub (hP hj hne).2⟩) ?_ ?_
    (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_seed_labels_loop.body]
    rw [if_pos (show i < Slice.len cs by show i.val < (Slice.len cs).val; rw [Slice.len_val]; exact hi)]
    apply WP.spec_bind (Slice.index_usize_spec cs i hi)
    rintro c rfl
    have hcw : (cs.val[i.val]).val < W := hcs _ (List.getElem_mem hi)
    apply WP.spec_bind (Pₘ := fun l2 => Good W TOP BOT O (S l2 k) ∧ Grow (S l1 k) (S l2 k) ∧
      ((cs.val[i.val]).val ≠ BOT →
        sub l2 (cs.val[i.val]).val (cs.val[i.val]).val ∧ sub l2 (cs.val[i.val]).val TOP))
    · split
      · apply WP.spec_bind (add_sub_ok hL l1 k _ _ hI (Sub.refl _) hcw)
        rintro l2 ⟨hg2, hgr2, hs2⟩
        apply WP.spec_mono (add_sub_ok hL l2 k _ elcore.CORE_TOP hg2 (by simpa using Sub.top _) hcw)
        rintro l3 ⟨hg3, hgr3, hs3⟩
        exact ⟨hg3, hgr2.trans hgr3, fun _ => ⟨hgr3.sub hs2, by simpa using hs3⟩⟩
      · rename_i hb
        show WP.spec (ok l1) _
        rw [WP.spec_ok]
        exact ⟨hI, Grow.refl _, fun hne => absurd (bot_of_not_bne hb) hne⟩
    · rintro l2 ⟨hg2, hgr2, hs2⟩
      apply WP.spec_bind (incr_spec i (slice_len_le cs) hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      exact ⟨(l2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_seed_labels_loop.body]
    rw [if_neg (show ¬ i < Slice.len cs by show ¬ i.val < (Slice.len cs).val; rw [Slice.len_val]; exact hi)]
    simp

end Seed

section SeedEdges

variable (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
include hL hK

/-- `core_seed_reflexive`: `(c, r, c)` for every listed context but `⊥` and
every listed role, given that these self-edges are derivable. -/
theorem seed_reflexive_ok (l : L) (k : K) (cs rs : Slice U32) (hgood : Good W TOP BOT O (S l k))
    (hcs : ∀ x ∈ cs.val, x.val < W)
    (hrs : ∀ r ∈ rs.val, ∀ a, Edge TOP BOT O a r.val a) :
    WP.spec (elcore.core_seed_reflexive IL IK l k cs rs) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ x ∈ cs.val, x.val ≠ BOT → ∀ r ∈ rs.val, edge p.2 x.val r.val x.val := by
  unfold elcore.core_seed_reflexive elcore.core_seed_reflexive_loop0
  apply WP.spec_mono (foreach_spec cs.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < cs.length, (cs.val[j]'hj).val ≠ BOT →
      ∀ r ∈ rs.val, edge p.2 (cs.val[j]'hj).val r.val (cs.val[j]'hj).val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj hne r hr => hpq.edge (hP hj hne r hr)) ?_ ?_ (l, k, 0#usize) hgood)
  · rintro p ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_seed_reflexive_loop0.body]
    rw [if_pos (show i < Slice.len cs by show i.val < (Slice.len cs).val; rw [Slice.len_val]; exact hi)]
    apply WP.spec_bind (Slice.index_usize_spec cs i hi)
    rintro c rfl
    have hcw : (cs.val[i.val]).val < W := hcs _ (List.getElem_mem hi)
    split
    · have hloop : elcore.core_seed_reflexive_loop0_loop0 IL IK l1 k1 rs (cs.val[i.val]) 0#usize =
          elcore.core_fire_nf7_loop0_loop0 IL IK l1 k1 (cs.val[i.val]) (cs.val[i.val]) rs 0#usize :=
        rfl
      rw [hloop]
      apply WP.spec_bind (addEdges_loop_ok hL hK l1 k1 _ _ rs hI
        (fun r hr => hrs r hr _) hcw)
      rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
      apply WP.spec_bind (incr_spec i (slice_len_le cs) hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      exact ⟨(l2, k2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ _ r hr => hs2 r hr⟩
    · rename_i hb
      apply WP.spec_bind (incr_spec i (slice_len_le cs) hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      exact ⟨(l1, k1, i'), rfl, by simpa using hi', hI, Grow.refl _,
        fun _ hne => absurd (bot_of_not_bne hb) hne⟩
  · rintro ⟨l1, k1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_seed_reflexive_loop0.body]
    rw [if_neg (show ¬ i < Slice.len cs by show ¬ i.val < (Slice.len cs).val; rw [Slice.len_val]; exact hi)]
    simp

end SeedEdges

/-- The empty store is good, given the width bounds. -/
theorem good_empty {l : L} {k : K} (hO : OntLt W O) (hW : 2 ≤ W)
    (hs : ∀ a b, ¬ sub l a b) (he : ∀ a r b, ¬ edge k a r b) (hp : ∀ a r b, ¬ prop k a r b)
    (hq : queue l = []) : Good W TOP BOT O (S l k) where
  sound x h := by cases x <;> simp [St.stored, stOf, hs, he] at h
  propSound h := absurd h (hp _ _ _)
  queued x h := by simp [stOf, hq] at h
  bnd x h := by cases x <;> simp [St.stored, stOf, hs, he] at h
  ont := hO
  topLt := by show 0 < W; omega
  botLt := by show 1 < W; omega

/-- **From the empty store to exact labels.** Seed the labels of the
contexts `cs`, seed the self-edges of the roles `rs`, and run the loop: the
three translated functions return without panicking, and for every listed
context `a ≠ ⊥` the final label holds `b` (or `⊥`) exactly when the normal
forms entail `a ⊑ b`; `⊥ ∈ L(⊤)` exactly when they are inconsistent. -/
theorem core_init_exact (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
    (hR : RulesOK IR rules O) (l : L) (k : K) (cs rs : Slice U32)
    (hO : OntLt W O) (hW : 2 ≤ W)
    (hs : ∀ a b, ¬ sub l a b) (he : ∀ a r b, ¬ edge k a r b) (hp : ∀ a r b, ¬ prop k a r b)
    (hq : queue l = [])
    (hcs : ∀ x ∈ cs.val, x.val < W)
    (hfill : ∀ {s r f}, Clause.nf3 s r f ∈ O → (∃ x ∈ cs.val, x.val = f) ∧ f ≠ BOT)
    (htopc : ∃ x ∈ cs.val, x.val = TOP)
    (hrs : ∀ r ∈ rs.val, ∀ a, Edge TOP BOT O a r.val a)
    (hrefl : ∀ {r}, Clause.reflexive r ∈ O → ∃ x ∈ rs.val, x.val = r) :
    WP.spec (do
        let l1 ← elcore.core_seed_labels IL l cs
        let (l2, k2) ← elcore.core_seed_reflexive IL IK l1 k cs rs
        elcore.core_saturate IR IL IK rules l2 k2) fun p =>
      (∀ {a b}, (∃ x ∈ cs.val, x.val = a) → a ≠ BOT →
        (EntailsSub (top := TOP) (bottom := BOT) O a b ↔ sub p.1 a BOT ∨ sub p.1 a b)) ∧
      (Unsatisfiable (top := TOP) (bottom := BOT) O ↔ sub p.1 TOP BOT) := by
  have hg0 := good_empty (O := O) (queue := queue) (prop := prop) hO hW hs he hp hq
  apply WP.spec_bind (seed_labels_ok hL k l cs hg0 hcs)
  rintro l1 ⟨hg1, hgr1, hs1⟩
  apply WP.spec_bind (seed_reflexive_ok hL hK l1 k cs rs hg1 hcs hrs)
  rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
  have hgr := hgr1.trans hgr2
  -- every stored fact is new, hence queued
  have hall : ∀ x, (S l2 k2).stored x → x ∈ queue l2 := by
    intro x hx
    exact hgr.fresh hx (by cases x <;> simp [St.stored, stOf, hs, he])
  let U : Nat → Prop := fun a => (∃ x ∈ cs.val, x.val = a) ∧ a ≠ BOT
  have hTOP : U TOP := ⟨htopc, by decide⟩
  apply WP.spec_mono (core_saturate_exact (U := U) hL hK hR l2 k2 hg2 hall
    (fun h => hfill h)
    (fun a ⟨⟨x, hx, hxa⟩, hne⟩ => by subst hxa; exact hgr2.sub (hs1 x hx hne).1)
    (fun a ⟨⟨x, hx, hxa⟩, hne⟩ => by subst hxa; exact hgr2.sub (hs1 x hx hne).2)
    (fun a ⟨⟨x, hx, hxa⟩, hne⟩ r hr => by
      subst hxa
      obtain ⟨y, hy, rfl⟩ := hrefl hr
      exact hs2 x hx hne y hy))
  rintro p ⟨h1, h2⟩
  exact ⟨fun ha hne => h1 ⟨ha, hne⟩, h2 hTOP⟩

end ELCore
