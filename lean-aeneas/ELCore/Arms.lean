import ELCore.Ops

/-!
# The rule blocks of the two arms

One lemma per rule function of `elcore.rs`: from a good store it returns a
good extension (`Grow`) in which the rule's conclusions are stored.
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

/-- A list member is an element at some index. -/
theorem exists_index {β : Type} {s : List β} {x : β} (h : x ∈ s) : ∃ j, ∃ hj : j < s.length, s[j] = x :=
  List.mem_iff_getElem.mp h

section Labels

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- The common shape of a label-only rule loop: `Q` is `Grow` on the label
store, `I` is goodness. -/
theorem grow_refl_l (l : L) : Grow (S l k) (S l k) := Grow.refl _
theorem grow_trans_l (a b c : L) (h₁ : Grow (S a k) (S b k)) (h₂ : Grow (S b k) (S c k)) :
    Grow (S a k) (S c k) := h₁.trans h₂

/-- The loop `for x in s { labels.add_sub(c, x) }` (NF1, and the edge-side
NF4 join): with every element a derivable subsumer of `c`, it stores them all. -/
theorem addAll_loop_ok (l : L) (c : U32) (s : Slice U32)
    (hgood : Good W TOP BOT O (S l k)) (hder : ∀ x ∈ s.val, Sub TOP BOT O c.val x.val)
    (hc : c.val < W) :
    WP.spec (elcore.core_sub_nf1_loop IL l c s 0#usize) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧ ∀ x ∈ s.val, sub l' c.val x.val := by
  unfold elcore.core_sub_nf1_loop
  apply WP.spec_mono (foreach_spec s.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < s.length, sub l' c.val (s.val[j]'hj).val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj => hab.sub (hP hj)) ?_ ?_ (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_nf1_loop.body]
    have hlt : i < Slice.len s := by
      show i.val < (Slice.len s).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec s i hi)
    rintro x rfl
    apply WP.spec_bind (add_sub_ok hL l1 k c _ hI (hder _ (List.getElem_mem hi)) hc)
    rintro l2 ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le s) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    exact ⟨(l2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_nf1_loop.body]
    have hlt : ¬ i < Slice.len s := by
      intro h; apply hi
      have : i.val < (Slice.len s).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **NF1.** -/
theorem sub_nf1_ok (hR : RulesOK IR rules O) (l : L) (c d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf1 IR IL rules l c d) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ e, Clause.nf1 d.val e ∈ O → sub l' c.val e := by
  unfold elcore.core_sub_nf1
  apply WP.spec_bind (hR.nf1 d)
  intro s hs
  have hder : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  apply WP.spec_mono (addAll_loop_ok hL k l c s hgood
    (fun x hx => Sub.nf1 hder ((hs _).mp ⟨x, hx, rfl⟩)) (hgood.sub_lt hcd).1)
  rintro l' ⟨hg, hgr, hP⟩
  refine ⟨hg, hgr, fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hs e).mpr he
  exact hP x hx

/-- **NF5.** -/
theorem sub_nf5_ok (hR : RulesOK IR rules O) (l : L) (c d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf5 IR IL rules l c d) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      (Clause.nf5 d.val ∈ O → sub l' c.val BOT) := by
  unfold elcore.core_sub_nf5
  apply WP.spec_bind (hR.nf5 d)
  intro b hb
  cases b with
  | true =>
    have hder : Sub TOP BOT O c.val BOT :=
      Sub.nf5 (hgood.sound (.sub _ _) hcd) (hb.mp rfl)
    apply WP.spec_mono (add_sub_ok hL l k c elcore.CORE_BOTTOM hgood (by simpa using hder)
      (hgood.sub_lt hcd).1)
    rintro l' ⟨hg, hgr, hs⟩
    exact ⟨hg, hgr, fun _ => by simpa using hs⟩
  | false =>
    show WP.spec (ok l) _
    rw [WP.spec_ok]
    exact ⟨hgood, Grow.refl _, fun h => absurd (hb.mpr h) (by simp)⟩

/-- **⊥ over an edge**, edge side. -/
theorem edge_bottom_ok (l : L) (c d : U32) (r : Nat)
    (hgood : Good W TOP BOT O (S l k)) (hcd : edge k c.val r d.val) :
    WP.spec (elcore.core_edge_bottom IL l c d) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      (sub l d.val BOT → sub l' c.val BOT) := by
  unfold elcore.core_edge_bottom
  apply WP.spec_bind (hL.has_sub l d elcore.CORE_BOTTOM (hgood.edge_lt hcd).2.2)
  intro b hb
  cases b with
  | true =>
    have hdb : sub l d.val BOT := by simpa using hb.mp rfl
    have hder : Sub TOP BOT O c.val BOT :=
      Sub.bottomEdge (hgood.sound (.edge _ _ _) hcd) (hgood.sound (.sub _ _) hdb)
    apply WP.spec_mono (add_sub_ok hL l k c elcore.CORE_BOTTOM hgood (by simpa using hder)
      (hgood.edge_lt hcd).1)
    rintro l' ⟨hg, hgr, hs⟩
    exact ⟨hg, hgr, fun _ => by simpa using hs⟩
  | false =>
    show WP.spec (ok l) _
    rw [WP.spec_ok]
    exact ⟨hgood, Grow.refl _, fun h => absurd (hb.mpr (by simpa using h)) (by simp)⟩

/-- **NF4, edge side**: fire the propagations registered at the target. -/
theorem edge_nf4_ok (hK : LinksOK W IK edge prop) (l : L) (c r d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_nf4 IL IK l k c r d) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ e, prop k d.val r.val e → sub l' c.val e := by
  unfold elcore.core_edge_nf4
  apply WP.spec_bind (hK.propagations k d r)
  intro s hs
  have hloop : elcore.core_edge_nf4_loop IL l c s 0#usize =
      elcore.core_sub_nf1_loop IL l c s 0#usize := rfl
  rw [hloop]
  have hder : ∀ x ∈ s.val, Sub TOP BOT O c.val x.val := by
    intro x hx
    obtain ⟨f, hf, hax⟩ := hgood.propSound ((hs _).mp ⟨x, hx, rfl⟩)
    exact Sub.nf4 (hgood.sound (.edge _ _ _) hcd) hf hax
  apply WP.spec_mono (addAll_loop_ok hL k l c s hgood hder (hgood.edge_lt hcd).1)
  rintro l' ⟨hg, hgr, hP⟩
  refine ⟨hg, hgr, fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hs e).mpr he
  exact hP x hx

/-- The loop `for p in ps { labels.add_sub(p, ⊥) }`. -/
theorem addBot_loop_ok (l : L) (ps : Slice U32)
    (hgood : Good W TOP BOT O (S l k)) (hder : ∀ x ∈ ps.val, Sub TOP BOT O x.val BOT)
    (hpsw : ∀ x ∈ ps.val, x.val < W) :
    WP.spec (elcore.core_sub_bottom_back_loop0_loop0 IL l ps 0#usize) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧ ∀ x ∈ ps.val, sub l' x.val BOT := by
  unfold elcore.core_sub_bottom_back_loop0_loop0
  apply WP.spec_mono (foreach_spec ps.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < ps.length, sub l' (ps.val[j]'hj).val BOT)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj => hab.sub (hP hj)) ?_ ?_ (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_bottom_back_loop0_loop0.body]
    have hlt : i < Slice.len ps := by
      show i.val < (Slice.len ps).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec ps i hi)
    rintro x rfl
    apply WP.spec_bind (add_sub_ok hL l1 k _ elcore.CORE_BOTTOM hI
      (by simpa using hder _ (List.getElem_mem hi)) (hpsw _ (List.getElem_mem hi)))
    rintro l2 ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le ps) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    exact ⟨(l2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => by simpa using hs2⟩
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_bottom_back_loop0_loop0.body]
    have hlt : ¬ i < Slice.len ps := by
      intro h; apply hi
      have : i.val < (Slice.len ps).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **⊥ back-propagation**: `c ⊑ ⊥` reaches every predecessor of `c`. -/
theorem sub_bottom_back_ok (hK : LinksOK W IK edge prop) (l : L) (c : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcb : sub l c.val BOT) :
    WP.spec (elcore.core_sub_bottom_back IL IK l k c) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ p r, edge k p r c.val → sub l' p BOT := by
  unfold elcore.core_sub_bottom_back
  apply WP.spec_bind (hK.in_roles k c (hgood.sub_lt hcb).1)
  intro roles hroles
  have hcb' : Sub TOP BOT O c.val BOT := hgood.sound (.sub _ _) hcb
  unfold elcore.core_sub_bottom_back_loop0
  apply WP.spec_mono (foreach_spec roles.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < roles.length, ∀ p, edge k p (roles.val[j]'hj).val c.val → sub l' p BOT)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj p hp => hab.sub (hP hj p hp)) ?_ ?_ (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun p r hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hroles p r hp
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj p hp
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_bottom_back_loop0.body]
    have hlt : i < Slice.len roles := by
      show i.val < (Slice.len roles).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec roles i hi)
    rintro x rfl
    apply WP.spec_bind (hK.parents k c _)
    intro ps hps
    have hder : ∀ y ∈ ps.val, Sub TOP BOT O y.val BOT := by
      intro y hy
      exact Sub.bottomEdge (hgood.sound (.edge _ _ _) ((hps _).mp ⟨y, hy, rfl⟩)) hcb'
    apply WP.spec_bind (addBot_loop_ok hL k l1 ps hI hder
      (fun y hy => (hgood.edge_lt ((hps _).mp ⟨y, hy, rfl⟩)).1))
    rintro l2 ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le roles) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    refine ⟨(l2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ p hp => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hps p).mpr hp
    exact hs2 y hy
  · rintro ⟨l1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_bottom_back_loop0.body]
    have hlt : ¬ i < Slice.len roles := by
      intro h; apply hi
      have : i.val < (Slice.len roles).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

end Labels

section Both

variable (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
include hL hK

/-- The loop `for x in roles { add_edge(a, x, t) }` (inner loop of
`core_fire_nf7`): with every edge derivable, it stores them all. -/
theorem addEdges_loop_ok (l : L) (k : K) (a t : U32) (roles : Slice U32)
    (hgood : Good W TOP BOT O (S l k))
    (hder : ∀ x ∈ roles.val, Edge TOP BOT O a.val x.val t.val) (ha : a.val < W) :
    WP.spec (elcore.core_fire_nf7_loop0_loop0 IL IK l k a t roles 0#usize) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ x ∈ roles.val, edge p.2 a.val x.val t.val := by
  unfold elcore.core_fire_nf7_loop0_loop0
  apply WP.spec_mono (foreach_spec roles.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < roles.length, edge p.2 a.val (roles.val[j]'hj).val t.val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj => hpq.edge (hP hj)) ?_ ?_ (l, k, 0#usize) hgood)
  · rintro p ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_fire_nf7_loop0_loop0.body]
    have hlt : i < Slice.len roles := by
      show i.val < (Slice.len roles).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec roles i hi)
    rintro x rfl
    apply WP.spec_bind (add_edge_ok hL hK l1 k1 a _ t hI (hder _ (List.getElem_mem hi)) ha)
    rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le roles) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    exact ⟨(l2, k2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_fire_nf7_loop0_loop0.body]
    have hlt : ¬ i < Slice.len roles := by
      intro h; apply hi
      have : i.val < (Slice.len roles).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **NF3.** -/
theorem sub_nf3_ok (hR : RulesOK IR rules O) (l : L) (k : K) (c d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf3 IR IL IK rules l k c d) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ r f, Clause.nf3 d.val r f ∈ O → edge p.2 c.val r f := by
  unfold elcore.core_sub_nf3
  apply WP.spec_bind (hR.nf3 d)
  intro exs hexs
  have hcd' : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  unfold elcore.core_sub_nf3_loop
  apply WP.spec_mono (foreach_spec exs.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < exs.length,
      edge p.2 c.val (fst2 (exs.val[j]'hj)) (snd2 (exs.val[j]'hj)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj => hpq.edge (hP hj)) ?_ ?_ (l, k, 0#usize) hgood)
  · rintro p ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun r f hrf => ?_⟩
    obtain ⟨x, hx, rfl, rfl⟩ := (hexs r f).mpr hrf
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_nf3_loop.body]
    have hlt : i < Slice.len exs := by
      show i.val < (Slice.len exs).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec exs i hi)
    rintro x rfl
    apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
    rintro r hr
    apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
    rintro f hf
    have hrv : r.val = fst2 (exs.val[i.val]) := by rw [hr]; exact arr_get0 _ _
    have hfv : f.val = snd2 (exs.val[i.val]) := by rw [hf]; exact arr_get1 _ _
    have hax : Clause.nf3 d.val r.val f.val ∈ O := by
      rw [hrv, hfv]; exact (hexs _ _).mp ⟨_, List.getElem_mem hi, rfl, rfl⟩
    apply WP.spec_bind (add_edge_ok hL hK l1 k1 c r f hI (Edge.nf3 hcd' hax) (hgood.sub_lt hcd).1)
    rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le exs) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    rw [hrv, hfv] at hs2
    exact ⟨(l2, k2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_sub_nf3_loop.body]
    have hlt : ¬ i < Slice.len exs := by
      intro h; apply hi
      have : i.val < (Slice.len exs).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **NF7 conclusions** of one edge pair: for every chain `first ∘ second ⊑ T`
the edge `(a, S, t)` for every `S` in `role_supers T`, in particular `T`. -/
theorem fire_nf7_ok (hR : RulesOK IR rules O) (l : L) (k : K) (a first second t : U32)
    (hgood : Good W TOP BOT O (S l k))
    (hder : ∀ T, Clause.nf7 first.val second.val T ∈ O → Edge TOP BOT O a.val T t.val)
    (ha : a.val < W) :
    WP.spec (elcore.core_fire_nf7 IR IL IK rules l k a first second t) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ T, Clause.nf7 first.val second.val T ∈ O → edge p.2 a.val T t.val := by
  unfold elcore.core_fire_nf7
  apply WP.spec_bind (hR.nf7 first second)
  intro sups hsups
  unfold elcore.core_fire_nf7_loop0
  apply WP.spec_mono (foreach_spec sups.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < sups.length, edge p.2 a.val (sups.val[j]'hj).val t.val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj => hpq.edge (hP hj)) ?_ ?_ (l, k, 0#usize) hgood)
  · rintro p ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun T hT => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hsups T).mpr hT
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_fire_nf7_loop0.body]
    have hlt : i < Slice.len sups := by
      show i.val < (Slice.len sups).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec sups i hi)
    rintro T rfl
    have hT : Clause.nf7 first.val second.val (sups.val[i.val]).val ∈ O :=
      (hsups _).mp ⟨_, List.getElem_mem hi, rfl⟩
    apply WP.spec_bind (hR.roles _)
    rintro roles ⟨hup, -, hself⟩
    apply WP.spec_bind (addEdges_loop_ok hL hK l1 k1 a t roles hI
      (fun y hy => hup y hy (hder _ hT)) ha)
    rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le sups) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    obtain ⟨y, hy, hyv⟩ := hself ⟨_, _, hT⟩
    exact ⟨(l2, k2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ => by
      rw [← hyv]; exact hs2 y hy⟩
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_fire_nf7_loop0.body]
    have hlt : ¬ i < Slice.len sups := by
      intro h; apply hi
      have : i.val < (Slice.len sups).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **Role lift**: the new edge `(c, r, d)` under every super-role. -/
theorem edge_lift_ok (hR : RulesOK IR rules O) (l : L) (k : K) (c r d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_lift IR IL IK rules l k c r d) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ t, Clause.nf6 r.val t ∈ O → edge p.2 c.val t d.val := by
  unfold elcore.core_edge_lift
  apply WP.spec_bind (hR.roles r)
  rintro sups ⟨hup, hdirect, -⟩
  have hcd' : Edge TOP BOT O c.val r.val d.val := hgood.sound (.edge _ _ _) hcd
  unfold elcore.core_edge_lift_loop
  apply WP.spec_mono (foreach_spec sups.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2) ∧ edge p.2 c.val r.val d.val)
    (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < sups.length, edge p.2 c.val (sups.val[j]'hj).val d.val)
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj => hpq.edge (hP hj)) ?_ ?_ (l, k, 0#usize) ⟨hgood, hcd⟩)
  · rintro p ⟨⟨hg, -⟩, hgr, hP⟩
    refine ⟨hg, hgr, fun t ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hdirect t ht
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj
  · rintro ⟨l1, k1, i⟩ ⟨hI, hE⟩ hi
    simp only at hI hE hi
    simp only [elcore.core_edge_lift_loop.body]
    have hlt : i < Slice.len sups := by
      show i.val < (Slice.len sups).val
      rw [Slice.len_val]; exact hi
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec sups i hi)
    rintro x rfl
    apply WP.spec_bind (Pₘ := fun p => Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l1 k1) (S p.1 p.2) ∧
      edge p.2 c.val (sups.val[i.val]).val d.val)
    · split
      · exact add_edge_ok hL hK l1 k1 c _ d hI (hup _ (List.getElem_mem hi) hcd')
          (hgood.edge_lt hcd).1
      · rename_i hne
        have heq : sups.val[i.val] = r := by
          by_contra h; exact hne (bne_iff_ne.mpr h)
        show WP.spec (ok (l1, k1)) _
        rw [WP.spec_ok]
        exact ⟨hI, Grow.refl _, by rw [heq]; exact hE⟩
    · rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
      apply WP.spec_bind (incr_spec i (slice_len_le sups) hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      exact ⟨(l2, k2, i'), rfl, by simpa using hi', ⟨hg2, hgr2.edge hE⟩, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, k1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_edge_lift_loop.body]
    have hlt : ¬ i < Slice.len sups := by
      intro h; apply hi
      have : i.val < (Slice.len sups).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

end Both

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

/-- `core_role_run_end`: the end of the run of axioms with role `role`
starting at `hi`. -/
theorem role_run_end_ok (axs : Slice (Array U32 2#usize)) (role : U32) (hi : Usize)
    (hhi : hi.val ≤ axs.length) :
    WP.spec (elcore.core_role_run_end axs role hi) fun h =>
      hi.val ≤ h.val ∧ h.val ≤ axs.length ∧
      ∀ m (hm : m < axs.length), hi.val ≤ m → m < h.val → fst2 (axs.val[m]'hm) = role.val := by
  unfold elcore.core_role_run_end elcore.core_role_run_end_loop
  apply loop.spec_decr_nat (fun h : Usize => axs.length - h.val)
    (fun h => hi.val ≤ h.val ∧ h.val ≤ axs.length ∧
      ∀ m (hm : m < axs.length), hi.val ≤ m → m < h.val → fst2 (axs.val[m]'hm) = role.val)
  · rintro h ⟨h1, h2, h3⟩
    simp only [elcore.core_role_run_end_loop.body]
    by_cases hlt : h.val < axs.length
    · have hlt' : h < Slice.len axs := by
        show h.val < (Slice.len axs).val; rw [Slice.len_val]; exact hlt
      rw [if_pos hlt']
      apply WP.spec_bind (Slice.index_usize_spec axs h hlt)
      rintro x rfl
      apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
      rintro r0 hr0
      by_cases heq : r0 = role
      · rw [if_pos heq]
        apply WP.spec_bind (incr_spec h (slice_len_le axs) hlt)
        rintro h' hh'
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, by omega, fun m hm hm1 hm2 => ?_⟩, by omega⟩
        by_cases hmh : m < h.val
        · exact h3 m hm hm1 hmh
        · have : m = h.val := by omega
          subst this
          rw [← arr_get0 _ (arr_lt0 _), ← hr0, heq]
      · rw [if_neg heq]
        simp only [WP.spec_ok]
        exact ⟨h1, h2, h3⟩
    · have hlt' : ¬ h < Slice.len axs := by
        intro hh; apply hlt
        have : h.val < (Slice.len axs).val := hh
        rwa [Slice.len_val] at this
      rw [if_neg hlt']
      simp only [WP.spec_ok]
      exact ⟨h1, h2, h3⟩
  · exact ⟨le_refl _, hhi, fun m hm hm1 hm2 => absurd hm2 (by omega)⟩

section NF4

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- `core_sub_nf4_group`: the conclusions `axs[m].1` for `m ∈ [lo, hi)` at
every parent in `ps`. -/
theorem nf4_group_ok (l : L) (axs : Slice (Array U32 2#usize)) (lo hi : Usize)
    (ps : Slice U32) (hhi : hi.val ≤ axs.length)
    (hgood : Good W TOP BOT O (S l k))
    (hder : ∀ p ∈ ps.val, ∀ m (hm : m < axs.length), lo.val ≤ m → m < hi.val →
      Sub TOP BOT O p.val (snd2 (axs.val[m]'hm)))
    (hpsw : ∀ p ∈ ps.val, p.val < W) :
    WP.spec (elcore.core_sub_nf4_group IL l axs lo hi ps) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ p ∈ ps.val, ∀ m (hm : m < axs.length), lo.val ≤ m → m < hi.val →
        sub l' p.val (snd2 (axs.val[m]'hm)) := by
  unfold elcore.core_sub_nf4_group elcore.core_sub_nf4_group_loop0
  apply WP.spec_mono (foreach_spec ps.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < ps.length, ∀ m (hm : m < axs.length), lo.val ≤ m → m < hi.val →
        sub l' (ps.val[j]'hj).val (snd2 (axs.val[m]'hm)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj m hm h1 h2 => hab.sub (hP hj m hm h1 h2)) ?_ ?_ (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun p hp m hm h1 h2 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hp
    exact hP j (Nat.zero_le _) hj hj m hm h1 h2
  · rintro ⟨l1, j⟩ hI hj
    simp only at hI hj
    simp only [elcore.core_sub_nf4_group_loop0.body]
    have hlt : j < Slice.len ps := by
      show j.val < (Slice.len ps).val
      rw [Slice.len_val]; exact hj
    rw [if_pos hlt]
    -- the inner loop over `k ∈ [lo, hi)`
    apply WP.spec_bind (foreach_from_spec hi.val (fun x : L × Usize => x.2.val) (fun x => x.1)
      (fun x => elcore.core_sub_nf4_group_loop0_loop0.body IL axs hi ps j x.1 x.2)
      (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
      (fun m l' => ∀ hm : m < axs.length, sub l' (ps.val[j.val]'hj).val (snd2 (axs.val[m]'hm)))
      (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun m a b hab hP hm => hab.sub (hP hm)) (l1, lo) ?_ ?_ hI)
    · rintro l2 ⟨hg2, hgr2, hP2⟩
      apply WP.spec_bind (incr_spec j (slice_len_le ps) hj)
      rintro j' hj'
      simp only [WP.spec_ok]
      exact ⟨(l2, j'), rfl, by simpa using hj', hg2, hgr2,
        fun _ m hm h1 h2 => hP2 m h1 h2 hm⟩
    · rintro ⟨l2, kk⟩ hI2 hlo hk
      simp only at hI2 hlo hk
      simp only [elcore.core_sub_nf4_group_loop0_loop0.body]
      rw [if_pos (show kk < hi from hk)]
      have hka : kk.val < axs.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec ps j hj)
      rintro p rfl
      apply WP.spec_bind (Slice.index_usize_spec axs kk hka)
      rintro x rfl
      apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
      rintro e he
      have hev : e.val = snd2 (axs.val[kk.val]) := by rw [he]; exact arr_get1 _ _
      have hd : Sub TOP BOT O (ps.val[j.val]).val e.val := by
        rw [hev]; exact hder _ (List.getElem_mem hj) kk.val hka hlo hk
      apply WP.spec_bind (add_sub_ok hL l2 k _ e hI2 hd (hpsw _ (List.getElem_mem hj)))
      rintro l3 ⟨hg3, hgr3, hs3⟩
      apply WP.spec_bind (incr_spec kk (n := axs.length) (by have := slice_len_le axs; omega) hka)
      rintro kk' hkk'
      simp only [WP.spec_ok]
      exact ⟨(l3, kk'), rfl, by simpa using hkk', hg3, hgr3, fun _ => by rw [← hev]; exact hs3⟩
    · rintro ⟨l2, kk⟩ _ hk
      simp only at hk
      simp only [elcore.core_sub_nf4_group_loop0_loop0.body]
      rw [if_neg (show ¬ kk < hi from hk)]
      simp
  · rintro ⟨l1, j⟩ hI hj
    simp only at hI hj
    simp only [elcore.core_sub_nf4_group_loop0.body]
    have hlt : ¬ j < Slice.len ps := by
      intro h; apply hj
      have : j.val < (Slice.len ps).val := h
      rwa [Slice.len_val] at this
    rw [if_neg hlt]
    simp

/-- **NF4, sub side**: register the propagations of `d` at `c`, then join
them with every backward link of `c`. -/
theorem sub_nf4_ok (hK : LinksOK W IK edge prop) (hR : RulesOK IR rules O) (l : L) (c d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf4 IR IL IK rules l k c d) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      (∀ r e, Clause.nf4 r d.val e ∈ O → prop p.2 c.val r e) ∧
      (∀ a r e, edge k a r c.val → Clause.nf4 r d.val e ∈ O → sub p.1 a e) := by
  unfold elcore.core_sub_nf4
  apply WP.spec_bind (hR.nf4 d)
  intro axs haxs
  have hcd' : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  have hn4 : (Slice.len axs).val = axs.length := Slice.len_val axs
  -- registration
  unfold elcore.core_sub_nf4_loop0
  apply WP.spec_bind (foreach_spec axs.length (fun x : K × Usize => x.2.val) (fun x => x.1)
    (fun x => elcore.core_sub_nf4_loop0.body IK c axs (Slice.len axs) x.1 x.2)
    (fun k' => Good W TOP BOT O (S l k') ∧ edge k' = edge k) (fun a b => Grow (S l a) (S l b))
    (fun j k' => ∀ hj : j < axs.length, prop k' c.val (fst2 (axs.val[j]'hj)) (snd2 (axs.val[j]'hj)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj => hab.prop (hP hj)) ?_ ?_ (k, 0#usize) ⟨hgood, rfl⟩)
  rotate_left
  · rintro ⟨k1, i⟩ ⟨hI, hE⟩ hi
    simp only at hI hE hi
    simp only [elcore.core_sub_nf4_loop0.body]
    rw [if_pos (show i < Slice.len axs by show i.val < (Slice.len axs).val; omega)]
    apply WP.spec_bind (Slice.index_usize_spec axs i hi)
    rintro x rfl
    apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
    rintro r hr
    apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
    rintro e he
    have hrv : r.val = fst2 (axs.val[i.val]) := by rw [hr]; exact arr_get0 _ _
    have hev : e.val = snd2 (axs.val[i.val]) := by rw [he]; exact arr_get1 _ _
    have hax : Clause.nf4 r.val d.val e.val ∈ O := by
      rw [hrv, hev]; exact (haxs _ _).mp ⟨_, List.getElem_mem hi, rfl, rfl⟩
    apply WP.spec_bind (push_prop_ok hK l k1 c r e hI ⟨d.val, hcd', hax⟩)
    rintro k2 ⟨hg2, hgr2, hp2, hE2⟩
    apply WP.spec_bind (incr_spec i (slice_len_le axs) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    rw [hrv, hev] at hp2
    exact ⟨(k2, i'), rfl, by simpa using hi', ⟨hg2, hE2.trans hE⟩, hgr2, fun _ => hp2⟩
  · rintro ⟨k1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_sub_nf4_loop0.body]
    rw [if_neg (show ¬ i < Slice.len axs by show ¬ i.val < (Slice.len axs).val; omega)]
    simp
  rintro k1 ⟨⟨hg1, hE1⟩, hgr1, hreg⟩
  have hreg' : ∀ r e, Clause.nf4 r d.val e ∈ O → prop k1 c.val r e := by
    intro r e h
    obtain ⟨x, hx, rfl, rfl⟩ := (haxs r e).mpr h
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hreg j (Nat.zero_le _) hj hj
  apply WP.spec_bind (hK.in_roles k1 c (hgood.sub_lt hcd).1)
  intro roles hroles
  apply WP.spec_bind (core.slice.Slice.is_empty_spec roles)
  intro b hb
  cases b with
  | true =>
    show WP.spec (ok (l, k1)) _
    rw [WP.spec_ok]
    refine ⟨hg1, hgr1, hreg', fun a r e he _ => ?_⟩
    obtain ⟨x, hx, -⟩ := hroles a r (by rw [hE1]; exact he)
    have : roles.length = 0 := by simpa using hb.symm
    simp [Slice.length] at this
    simp [this] at hx
  | false =>
    -- the group loop
    apply WP.spec_bind (foreach_jump_spec axs.length (fun x : L × Usize => x.2.val) (fun x => x.1)
      (fun x => elcore.core_sub_nf4_loop1.body IL IK k1 c axs (Slice.len axs) x.1 x.2)
      (fun l' => Good W TOP BOT O (S l' k1)) (fun a b => Grow (S a k1) (S b k1))
      (fun m l' => ∀ hm : m < axs.length, ∀ a, edge k1 a (fst2 (axs.val[m]'hm)) c.val →
        sub l' a (snd2 (axs.val[m]'hm)))
      (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun m a b hab hP hm x hx => hab.sub (hP hm x hx)) ?_ ?_ (l, 0#usize) hg1)
    rotate_left
    · rintro ⟨l1, lo⟩ hI hlo
      simp only at hI hlo
      simp only [elcore.core_sub_nf4_loop1.body]
      rw [if_pos (show lo < Slice.len axs by show lo.val < (Slice.len axs).val; omega)]
      apply WP.spec_bind (Slice.index_usize_spec axs lo hlo)
      rintro x rfl
      apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
      rintro role hrole
      have hrolev : role.val = fst2 (axs.val[lo.val]) := by rw [hrole]; exact arr_get0 _ _
      apply WP.spec_bind (incr_spec lo (slice_len_le axs) hlo)
      rintro lo1 hlo1
      apply WP.spec_bind (role_run_end_ok axs role lo1 (by omega))
      rintro hi ⟨hhi1, hhi2, hrun⟩
      apply WP.spec_bind (hK.parents k1 c role)
      intro ps hps
      have hall : ∀ m (hm : m < axs.length), lo.val ≤ m → m < hi.val → fst2 (axs.val[m]'hm) = role.val := by
        intro m hm h1 h2
        by_cases hm0 : m = lo.val
        · subst hm0; exact hrolev.symm
        · exact hrun m hm (by omega) h2
      apply WP.spec_bind (nf4_group_ok hL k1 l1 axs lo hi ps hhi2 hI (fun p hp m hm h1 h2 => by
        have hedge := (hps _).mp ⟨p, hp, rfl⟩
        have hax : Clause.nf4 role.val d.val (snd2 (axs.val[m]'hm)) ∈ O := by
          rw [← hall m hm h1 h2]; exact (haxs _ _).mp ⟨_, List.getElem_mem hm, rfl, rfl⟩
        exact Sub.nf4 (hg1.sound (.edge _ _ _) hedge) hcd' hax)
        (fun p hp => (hg1.edge_lt ((hps _).mp ⟨p, hp, rfl⟩)).1))
      rintro l2 ⟨hg2, hgr2, hs2⟩
      simp only [WP.spec_ok]
      refine ⟨(l2, hi), rfl, by simp only; omega, hg2, hgr2, fun m h1 h2 hm a ha => ?_⟩
      rw [hall m hm h1 h2] at ha
      obtain ⟨p, hp, rfl⟩ := (hps a).mpr ha
      exact hs2 p hp m hm h1 h2
    · rintro ⟨l1, lo⟩ _ hlo
      simp only at hlo
      simp only [elcore.core_sub_nf4_loop1.body]
      rw [if_neg (show ¬ lo < Slice.len axs by show ¬ lo.val < (Slice.len axs).val; omega)]
      simp
    rintro l2 ⟨hg2, hgr2, hjoin⟩
    simp only [WP.spec_ok]
    refine ⟨hg2, hgr1.trans hgr2, fun r e h => hgr2.prop (hreg' r e h), fun a r e he hax => ?_⟩
    obtain ⟨x, hx, hr, he'⟩ := (haxs r e).mpr hax
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    have := hjoin j (Nat.zero_le _) hj hj a (by rw [hr, hE1]; exact he)
    rwa [he'] at this

end NF4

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

section NF7

variable (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop) (hR : RulesOK IR rules O)
include hL hK hR

/-- **NF7, new edge first**: `(c, r, d)` composed with every edge leaving `d`. -/
theorem edge_nf7_out_ok (l : L) (k : K) (c r d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_nf7_out IR IL IK rules l k c r d) fun p =>
      Good W TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ r₂ t s, edge k d.val r₂ t → Clause.nf7 r.val r₂ s ∈ O → edge p.2 c.val s t := by
  unfold elcore.core_edge_nf7_out
  apply WP.spec_bind (hK.out_edges k d (hgood.edge_lt hcd).2.2)
  intro out hout
  have hcd' : Edge TOP BOT O c.val r.val d.val := hgood.sound (.edge _ _ _) hcd
  unfold elcore.core_edge_nf7_out_loop
  apply WP.spec_mono (foreach_spec out.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good W TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
    (fun j p => ∀ hj : j < out.length, ∀ s, Clause.nf7 r.val (fst2 (out.val[j]'hj)) s ∈ O →
      edge p.2 c.val s (snd2 (out.val[j]'hj)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j p q hpq hP hj s hs => hpq.edge (hP hj s hs)) ?_ ?_ (l, k, 0#usize) hgood)
  · rintro p ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun r₂ t s he hs => ?_⟩
    obtain ⟨x, hx, h1, h2⟩ := (hout r₂ t).mpr he
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    have := hP j (Nat.zero_le _) hj hj s (by rw [h1]; exact hs)
    rwa [h2] at this
  · rintro ⟨l1, k1, i⟩ hI hi
    simp only at hI hi
    simp only [elcore.core_edge_nf7_out_loop.body]
    rw [if_pos (show i < alloc.vec.Vec.len out by show i.val < (alloc.vec.Vec.len out).val; rw [alloc.vec.Vec.len_val]; exact hi)]
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec out i hi)
    rintro x rfl
    apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
    rintro r₂ hr₂
    apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
    rintro t ht
    have hr₂v : r₂.val = fst2 (out.val[i.val]) := by rw [hr₂]; exact arr_get0 _ _
    have htv : t.val = snd2 (out.val[i.val]) := by rw [ht]; exact arr_get1 _ _
    have hdt : Edge TOP BOT O d.val r₂.val t.val := by
      rw [hr₂v, htv]
      exact hgood.sound (.edge _ _ _) ((hout _ _).mp ⟨_, List.getElem_mem hi, rfl, rfl⟩)
    apply WP.spec_bind (fire_nf7_ok hL hK hR l1 k1 c r r₂ t hI
      (fun T hT => Edge.nf7 hcd' hdt hT) (hgood.edge_lt hcd).1)
    rintro ⟨l2, k2⟩ ⟨hg2, hgr2, hs2⟩
    apply WP.spec_bind (incr_spec i (n := out.length) (by have := out.property; scalar_tac) hi)
    rintro i' hi'
    simp only [WP.spec_ok]
    refine ⟨(l2, k2, i'), rfl, by simpa using hi', hg2, hgr2, fun _ s hs => ?_⟩
    rw [← hr₂v] at hs
    rw [← htv]; exact hs2 s hs
  · rintro ⟨l1, k1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_edge_nf7_out_loop.body]
    rw [if_neg (show ¬ i < alloc.vec.Vec.len out by show ¬ i.val < (alloc.vec.Vec.len out).val; rw [alloc.vec.Vec.len_val]; exact hi)]
    simp

end NF7

end ELCore

namespace ELCore

open Aeneas Aeneas.Std Result ControlFlow
open elcore
open ContextCalculus.ELCompletion

/-- The binary search of the NF2 label-side join: over candidates sorted by
partner, the first index whose partner is not below `present`. -/
theorem nf2_search_ok (cands : Slice (Array U32 2#usize)) (present : U32)
    (hsort : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≤ j →
      fst2 (cands.val[i]'hi) ≤ fst2 (cands.val[j]'hj)) :
    WP.spec (elcore.core_fire_nf2_loop2_loop0 cands present 0#usize (Slice.len cands)) fun lo =>
      lo.val ≤ cands.length ∧
      (∀ m (hm : m < cands.length), m < lo.val → fst2 (cands.val[m]'hm) < present.val) ∧
      (∀ m (hm : m < cands.length), lo.val ≤ m → present.val ≤ fst2 (cands.val[m]'hm)) := by
  unfold elcore.core_fire_nf2_loop2_loop0
  have hn : (Slice.len cands).val = cands.length := Slice.len_val cands
  apply loop.spec_decr_nat (fun p : Usize × Usize => p.2.val - p.1.val)
    (fun p => p.1.val ≤ p.2.val ∧ p.2.val ≤ cands.length ∧
      (∀ m (hm : m < cands.length), m < p.1.val → fst2 (cands.val[m]'hm) < present.val) ∧
      (∀ m (hm : m < cands.length), p.2.val ≤ m → present.val ≤ fst2 (cands.val[m]'hm)))
  · rintro ⟨lo, hi⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    simp only [elcore.core_fire_nf2_loop2_loop0.body]
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      have hlt' : lo.val < hi.val := hlt
      apply WP.spec_bind (Usize.sub_spec (x := hi) (y := lo) (by omega))
      rintro w ⟨hw, -⟩
      apply WP.spec_bind (Usize.div_spec w (y := 2#usize) (by simp))
      rintro h hh
      have hhv : h.val = w.val / 2 := by simpa using hh
      apply WP.spec_bind (Usize.add_spec (x := lo) (y := h) (by
        have := slice_len_le cands; scalar_tac))
      rintro mid hmid
      have hmidv : mid.val = lo.val + (hi.val - lo.val) / 2 := by rw [hmid, hhv, hw]
      have hmlt : mid.val < hi.val := by omega
      have hmc : mid.val < cands.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec cands mid hmc)
      rintro x rfl
      apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
      rintro y hy
      have hyv : y.val = fst2 (cands.val[mid.val]) := by rw [hy]; exact arr_get0 _ _
      by_cases hyp : y < present
      · rw [if_pos hyp]
        have hyp' : y.val < present.val := hyp
        apply WP.spec_bind (incr_spec mid (slice_len_le cands) hmc)
        rintro mid' hmid'
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, h2, fun m hm hm' => ?_, h4⟩, by show hi.val - mid'.val < hi.val - lo.val; omega⟩
        by_cases hmm : m < lo.val
        · exact h3 m hm hmm
        · have := hsort m mid.val hm hmc (by omega)
          omega
      · rw [if_neg hyp]
        have hyp' : ¬ y.val < present.val := hyp
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, by omega, h3, fun m hm hm' => ?_⟩, by show mid.val - lo.val < hi.val - lo.val; omega⟩
        have := hsort mid.val m hmc hm hm'
        omega
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : lo.val = hi.val := by
        have : ¬ lo.val < hi.val := hlt
        omega
      exact ⟨by omega, h3, fun m hm hm' => h4 m hm (by omega)⟩
  · simp only
    refine ⟨Nat.zero_le _, by omega, fun m _ h => absurd h (Nat.not_lt_zero _), fun m hm h => ?_⟩
    omega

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

section NF2

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- The NF2 conclusion of a candidate `[X, E]` of `d` at `c` is derivable when
`c ⊑ d` and `c ⊑ X` are. -/
theorem nf2_der {c d X E : Nat} (hcd : Sub TOP BOT O c d) (hcX : Sub TOP BOT O c X)
    (hax : Clause.nf2 d X E ∈ O ∨ Clause.nf2 X d E ∈ O) : Sub TOP BOT O c E := by
  rcases hax with h | h
  · exact Sub.nf2 hcd hcX h
  · exact Sub.nf2 hcX hcd h

/-- The forward scan of the label-side join: from `lo`, every candidate with
partner `present` (a run, by sortedness) has its conclusion added. -/
theorem nf2_fwd_ok (l : L) (c : U32) (cands : Slice (Array U32 2#usize)) (present : U32)
    (lo : Usize) (hlo : lo.val ≤ cands.length) (hgood : Good W TOP BOT O (S l k)) (hcw : c.val < W)
    (hder : ∀ m (hm : m < cands.length), fst2 (cands.val[m]'hm) = present.val →
      Sub TOP BOT O c.val (snd2 (cands.val[m]'hm))) :
    WP.spec (elcore.core_fire_nf2_loop2_loop1 IL l c cands (Slice.len cands) present lo) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∃ stop, lo.val ≤ stop ∧ stop ≤ cands.length ∧
        (∀ (hs : stop < cands.length), fst2 (cands.val[stop]'hs) ≠ present.val) ∧
        ∀ m (hm : m < cands.length), lo.val ≤ m → m < stop → sub l' c.val (snd2 (cands.val[m]'hm)) := by
  unfold elcore.core_fire_nf2_loop2_loop1
  have hn : (Slice.len cands).val = cands.length := Slice.len_val cands
  apply loop.spec_decr_nat (fun p : L × Usize => cands.length - p.2.val)
    (fun p => Good W TOP BOT O (S p.1 k) ∧ Grow (S l k) (S p.1 k) ∧ lo.val ≤ p.2.val ∧
      p.2.val ≤ cands.length ∧
      ∀ m (hm : m < cands.length), lo.val ≤ m → m < p.2.val → sub p.1 c.val (snd2 (cands.val[m]'hm)))
  · rintro ⟨l1, i⟩ ⟨hg, hgr, h1, h2, h3⟩
    simp only at hg hgr h1 h2 h3 ⊢
    simp only [elcore.core_fire_nf2_loop2_loop1.body]
    by_cases hlt : i.val < cands.length
    · rw [if_pos (show i < Slice.len cands by show i.val < (Slice.len cands).val; omega)]
      apply WP.spec_bind (Slice.index_usize_spec cands i hlt)
      rintro x rfl
      apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
      rintro y hy
      have hyv : y.val = fst2 (cands.val[i.val]) := by rw [hy]; exact arr_get0 _ _
      by_cases hyp : y = present
      · rw [if_pos hyp]
        apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
        rintro e he
        have hev : e.val = snd2 (cands.val[i.val]) := by rw [he]; exact arr_get1 _ _
        apply WP.spec_bind (add_sub_ok hL l1 k c e hg (by
          rw [hev]; exact hder _ hlt (by rw [← hyv, hyp])) hcw)
        rintro l2 ⟨hg2, hgr2, hs2⟩
        apply WP.spec_bind (incr_spec i (slice_len_le cands) hlt)
        rintro i' hi'
        simp only [WP.spec_ok]
        refine ⟨⟨hg2, hgr.trans hgr2, by omega, by omega, fun m hm hm1 hm2 => ?_⟩,
          by show cands.length - i'.val < cands.length - i.val; omega⟩
        by_cases hmi : m < i.val
        · exact hgr2.sub (h3 m hm hm1 hmi)
        · have : m = i.val := by omega
          subst this; rw [← hev]; exact hs2
      · rw [if_neg hyp]
        simp only [WP.spec_ok]
        refine ⟨hg, hgr, i.val, h1, h2, fun _ => ?_, h3⟩
        rw [← hyv]; intro h; exact hyp (UScalar.eq_of_val_eq h)
    · rw [if_neg (show ¬ i < Slice.len cands by show ¬ i.val < (Slice.len cands).val; omega)]
      simp only [WP.spec_ok]
      exact ⟨hg, hgr, i.val, h1, h2, fun hs => absurd hs hlt, h3⟩
  · exact ⟨hgood, Grow.refl _, le_refl _, hlo, fun m _ h1 h2 => absurd h2 (by show ¬ m < lo.val; omega)⟩

end NF2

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

@[simp] theorem ratio_val : (elcore.CORE_NF2_LABEL_SIDE_RATIO).val = 8 := by
  unfold elcore.CORE_NF2_LABEL_SIDE_RATIO; rfl

section NF2b

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- The scan side of NF2: test every candidate's partner in the label. -/
theorem nf2_scan_ok (l : L) (c : U32) (cands : Slice (Array U32 2#usize))
    (hgood : Good W TOP BOT O (S l k)) (hcw : c.val < W)
    (hder : ∀ m (hm : m < cands.length), Sub TOP BOT O c.val (fst2 (cands.val[m]'hm)) →
      Sub TOP BOT O c.val (snd2 (cands.val[m]'hm))) :
    WP.spec (elcore.core_fire_nf2_loop0 IL l c cands (Slice.len cands) 0#usize) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ m (hm : m < cands.length), sub l c.val (fst2 (cands.val[m]'hm)) →
        sub l' c.val (snd2 (cands.val[m]'hm)) := by
  unfold elcore.core_fire_nf2_loop0
  have hn : (Slice.len cands).val = cands.length := Slice.len_val cands
  apply WP.spec_mono (foreach_spec cands.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < cands.length, sub l c.val (fst2 (cands.val[j]'hj)) →
      sub l' c.val (snd2 (cands.val[j]'hj)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj hx => hab.sub (hP hj hx)) ?_ ?_ (l, 0#usize) ⟨hgood, Grow.refl _⟩)
  · rintro l' ⟨⟨hg, _⟩, hgr, hP⟩
    exact ⟨hg, hgr, fun m hm hx => hP m (Nat.zero_le _) hm hm hx⟩
  · rintro ⟨l1, i⟩ ⟨hI, hgr1⟩ hi
    simp only at hI hgr1 hi
    simp only [elcore.core_fire_nf2_loop0.body]
    rw [if_pos (show i < Slice.len cands by show i.val < (Slice.len cands).val; omega)]
    apply WP.spec_bind (Slice.index_usize_spec cands i hi)
    rintro x rfl
    apply WP.spec_bind (Array.index_usize_spec _ 0#usize (arr_lt0 _))
    rintro X hX
    have hXv : X.val = fst2 (cands.val[i.val]) := by rw [hX]; exact arr_get0 _ _
    apply WP.spec_bind (hL.has_sub l1 c X hcw)
    intro b hb
    apply WP.spec_bind (Pₘ := fun l2 => Good W TOP BOT O (S l2 k) ∧ Grow (S l1 k) (S l2 k) ∧
      (sub l c.val (fst2 (cands.val[i.val])) → sub l2 c.val (snd2 (cands.val[i.val]))))
    · split
      · rename_i hbt
        have hs : sub l1 c.val X.val := hb.mp hbt
        apply WP.spec_bind (Array.index_usize_spec _ 1#usize (arr_lt1 _))
        rintro E hE
        have hEv : E.val = snd2 (cands.val[i.val]) := by rw [hE]; exact arr_get1 _ _
        apply WP.spec_mono (add_sub_ok hL l1 k c E hI (by
          rw [hEv]; exact hder _ hi (by rw [← hXv]; exact hI.sound (.sub _ _) hs)) hcw)
        rintro l2 ⟨hg2, hgr2, hs2⟩
        exact ⟨hg2, hgr2, fun _ => by rw [← hEv]; exact hs2⟩
      · rename_i hbf
        show WP.spec (ok l1) _
        rw [WP.spec_ok]
        refine ⟨hI, Grow.refl _, fun h => ?_⟩
        rw [← hXv] at h
        exact absurd (hb.mpr (hgr1.sub h)) hbf
    · rintro l2 ⟨hg2, hgr2, hs2⟩
      apply WP.spec_bind (incr_spec i (slice_len_le cands) hi)
      rintro i' hi'
      simp only [WP.spec_ok]
      exact ⟨(l2, i'), rfl, by simpa using hi', ⟨hg2, hgr1.trans hgr2⟩, hgr2, fun _ => hs2⟩
  · rintro ⟨l1, i⟩ _ hi
    simp only at hi
    simp only [elcore.core_fire_nf2_loop0.body]
    rw [if_neg (show ¬ i < Slice.len cands by show ¬ i.val < (Slice.len cands).val; omega)]
    simp

end NF2b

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

section NF2c

variable (hL : LabelsOK W IL sub queue) (k : K)
include hL

/-- The label side of NF2: for every label member, every candidate with that
partner (found by binary search, then scanned forward). -/
theorem nf2_label_ok (l : L) (c : U32) (cands : Slice (Array U32 2#usize))
    (label : alloc.vec.Vec U32)
    (hsort : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≤ j →
      fst2 (cands.val[i]'hi) ≤ fst2 (cands.val[j]'hj))
    (hgood : Good W TOP BOT O (S l k)) (hcw : c.val < W)
    (hder : ∀ x ∈ label.val, ∀ m (hm : m < cands.length), fst2 (cands.val[m]'hm) = x.val →
      Sub TOP BOT O c.val (snd2 (cands.val[m]'hm))) :
    WP.spec (elcore.core_fire_nf2_loop2 IL l c cands (Slice.len cands) label
        (alloc.vec.Vec.len label) 0#usize) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ x ∈ label.val, ∀ m (hm : m < cands.length), fst2 (cands.val[m]'hm) = x.val →
        sub l' c.val (snd2 (cands.val[m]'hm)) := by
  unfold elcore.core_fire_nf2_loop2
  have hn : (Slice.len cands).val = cands.length := Slice.len_val cands
  have hm' : (alloc.vec.Vec.len label).val = label.length := alloc.vec.Vec.len_val label
  apply WP.spec_mono (foreach_spec label.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good W TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
    (fun j l' => ∀ hj : j < label.length, ∀ m (hm : m < cands.length),
      fst2 (cands.val[m]'hm) = (label.val[j]'hj).val → sub l' c.val (snd2 (cands.val[m]'hm)))
    (fun _ => Grow.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun j a b hab hP hj m hm he => hab.sub (hP hj m hm he)) ?_ ?_ (l, 0#usize) hgood)
  · rintro l' ⟨hg, hgr, hP⟩
    refine ⟨hg, hgr, fun x hx m hm he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_index hx
    exact hP j (Nat.zero_le _) hj hj m hm he
  · rintro ⟨l1, j⟩ hI hj
    simp only at hI hj
    simp only [elcore.core_fire_nf2_loop2.body]
    rw [if_pos (show j < alloc.vec.Vec.len label by
      show j.val < (alloc.vec.Vec.len label).val; omega)]
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec label j hj)
    rintro present rfl
    apply WP.spec_bind (nf2_search_ok cands _ hsort)
    rintro lo ⟨hlo1, hlo2, hlo3⟩
    apply WP.spec_bind (nf2_fwd_ok hL k l1 c cands _ lo hlo1 hI hcw
      (fun m hm he => hder _ (List.getElem_mem hj) m hm he))
    rintro l2 ⟨hg2, hgr2, stop, hs1, hs2, hs3, hs4⟩
    apply WP.spec_bind (incr_spec j (n := label.length) (by have := label.property; scalar_tac) hj)
    rintro j' hj'
    simp only [WP.spec_ok]
    refine ⟨(l2, j'), rfl, by simpa using hj', hg2, hgr2, fun _ m hm he => ?_⟩
    have hge : lo.val ≤ m := by
      by_contra h
      have := hlo2 m hm (by omega)
      omega
    have hlt : m < stop := by
      by_contra h
      have hsl : stop < cands.length := by omega
      have h1 := hlo3 stop hsl (by omega)
      have h2 := hsort stop m hsl hm (by omega)
      exact hs3 hsl (by omega)
    exact hs4 m hm hge hlt
  · rintro ⟨l1, j⟩ _ hj
    simp only at hj
    simp only [elcore.core_fire_nf2_loop2.body]
    rw [if_neg (show ¬ j < alloc.vec.Vec.len label by
      show ¬ j.val < (alloc.vec.Vec.len label).val; omega)]
    simp

/-- **NF2.** -/
theorem fire_nf2_ok (hR : RulesOK IR rules O) (l : L) (c d : U32)
    (hgood : Good W TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_fire_nf2 IR IL rules l c d) fun l' =>
      Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ X E, sub l c.val X → (Clause.nf2 d.val X E ∈ O ∨ Clause.nf2 X d.val E ∈ O) →
        sub l' c.val E := by
  unfold elcore.core_fire_nf2
  apply WP.spec_bind (hR.nf2 d)
  rintro cands ⟨hc, hsorted⟩
  have hcd' : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  have hcw : c.val < W := (hgood.sub_lt hcd).1
  have hsort : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≤ j →
      fst2 (cands.val[i]'hi) ≤ fst2 (cands.val[j]'hj) := by
    intro i j hi hj hij
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    · have := List.pairwise_iff_getElem.mp hsorted i j (by simpa using hi) (by simpa using hj) h
      simpa using this
    · exact le_refl _
  have hn : (Slice.len cands).val = cands.length := Slice.len_val cands
  -- every candidate pair is an NF2 axiom of `d`
  have hax : ∀ m (hm : m < cands.length), Clause.nf2 d.val (fst2 (cands.val[m]'hm))
      (snd2 (cands.val[m]'hm)) ∈ O ∨ Clause.nf2 (fst2 (cands.val[m]'hm)) d.val
      (snd2 (cands.val[m]'hm)) ∈ O :=
    fun m hm => (hc _ _).mp ⟨_, List.getElem_mem hm, rfl, rfl⟩
  have hfinish : ∀ l', (∀ m (hm : m < cands.length), sub l c.val (fst2 (cands.val[m]'hm)) →
      sub l' c.val (snd2 (cands.val[m]'hm))) →
      ∀ X E, sub l c.val X → (Clause.nf2 d.val X E ∈ O ∨ Clause.nf2 X d.val E ∈ O) →
        sub l' c.val E := by
    intro l' h X E hX hXE
    obtain ⟨x, hx, rfl, rfl⟩ := (hc X E).mpr hXE
    obtain ⟨m, hm, rfl⟩ := exists_index hx
    exact h m hm hX
  have hscan := nf2_scan_ok hL k l c cands hgood hcw
    (fun m hm hX => nf2_der hL hcd' hX (hax m hm))
  have hscan' : WP.spec (elcore.core_fire_nf2_loop1 IL l c cands (Slice.len cands) 0#usize)
      fun l' => Good W TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ X E, sub l c.val X → (Clause.nf2 d.val X E ∈ O ∨ Clause.nf2 X d.val E ∈ O) →
        sub l' c.val E := by
    have : elcore.core_fire_nf2_loop1 IL l c cands (Slice.len cands) 0#usize =
        elcore.core_fire_nf2_loop0 IL l c cands (Slice.len cands) 0#usize := rfl
    rw [this]
    apply WP.spec_mono hscan
    rintro l' ⟨hg, hgr, h⟩
    exact ⟨hg, hgr, hfinish l' h⟩
  by_cases h0 : Slice.len cands = 0#usize
  · rw [if_pos h0]
    rw [WP.spec_ok]
    refine ⟨hgood, Grow.refl _, fun X E _ hXE => ?_⟩
    obtain ⟨x, hx, -, -⟩ := (hc X E).mpr hXE
    have : cands.length = 0 := by rw [← hn, h0]; rfl
    simp [Slice.length] at this
    simp [this] at hx
  · rw [if_neg h0]
    apply WP.spec_bind (hL.label_len l c hcw)
    intro len _
    apply WP.spec_bind (Usize.div_spec core.num.Usize.MAX (y := elcore.CORE_NF2_LABEL_SIDE_RATIO)
      (by simp))
    intro q hq
    by_cases hbig : len > q
    · rw [if_pos hbig]
      apply WP.spec_mono hscan
      rintro l' ⟨hg, hgr, h⟩
      exact ⟨hg, hgr, hfinish l' h⟩
    · rw [if_neg hbig]
      have hlen : len.val * 8 ≤ Usize.max := by
        have : ¬ len.val > q.val := hbig
        have hq' : q.val = Usize.max / 8 := by simpa using hq
        omega
      apply WP.spec_bind (Usize.mul_spec (x := len) (y := elcore.CORE_NF2_LABEL_SIDE_RATIO)
        (by simpa using hlen))
      intro p _
      by_cases hsmall : Slice.len cands ≤ p
      · rw [if_pos hsmall]
        exact hscan'
      · rw [if_neg hsmall]
        apply WP.spec_bind (hL.label l c hcw)
        intro label hlabel
        apply WP.spec_mono (nf2_label_ok hL k l c cands label hsort hgood hcw
          (fun x hx m hm he => by
            have hx' : sub l c.val x.val := (hlabel _).mp ⟨x, hx, rfl⟩
            exact nf2_der hL hcd' (by rw [he]; exact hgood.sound (.sub _ _) hx') (hax m hm)))
        rintro l' ⟨hg, hgr, h⟩
        refine ⟨hg, hgr, hfinish l' fun m hm hX => ?_⟩
        obtain ⟨x, hx, hxv⟩ := (hlabel _).mpr hX
        exact h x hx m hm hxv.symm

end NF2c

end ELCore
