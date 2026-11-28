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

variable {R L K : Type}
  {IR : elcore.CoreRules R} {IL : elcore.CoreLabels L} {IK : elcore.CoreLinks K}
  {rules : R} {O : Ontology Nat Nat}
  {sub : L → Nat → Nat → Prop} {queue : L → List Item}
  {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}

local notation "S" => stOf sub queue edge prop

/-- A list member is an element at some index. -/
theorem exists_index {β : Type} {s : List β} {x : β} (h : x ∈ s) : ∃ j, ∃ hj : j < s.length, s[j] = x :=
  List.mem_iff_getElem.mp h

section Labels

variable (hL : LabelsOK IL sub queue) (k : K)
include hL

/-- The common shape of a label-only rule loop: `Q` is `Grow` on the label
store, `I` is goodness. -/
theorem grow_refl_l (l : L) : Grow (S l k) (S l k) := Grow.refl _
theorem grow_trans_l (a b c : L) (h₁ : Grow (S a k) (S b k)) (h₂ : Grow (S b k) (S c k)) :
    Grow (S a k) (S c k) := h₁.trans h₂

/-- The loop `for x in s { labels.add_sub(c, x) }` (NF1, and the edge-side
NF4 join): with every element a derivable subsumer of `c`, it stores them all. -/
theorem addAll_loop_ok (l : L) (c : U32) (s : Slice U32)
    (hgood : Good TOP BOT O (S l k)) (hder : ∀ x ∈ s.val, Sub TOP BOT O c.val x.val) :
    WP.spec (elcore.core_sub_nf1_loop IL l c s 0#usize) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧ ∀ x ∈ s.val, sub l' c.val x.val := by
  unfold elcore.core_sub_nf1_loop
  apply WP.spec_mono (foreach_spec s.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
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
    apply WP.spec_bind (add_sub_ok hL l1 k c _ hI (hder _ (List.getElem_mem hi)))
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
    (hgood : Good TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf1 IR IL rules l c d) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ e, Clause.nf1 d.val e ∈ O → sub l' c.val e := by
  unfold elcore.core_sub_nf1
  apply WP.spec_bind (hR.nf1 d)
  intro s hs
  have hder : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  apply WP.spec_mono (addAll_loop_ok hL k l c s hgood
    (fun x hx => Sub.nf1 hder ((hs _).mp ⟨x, hx, rfl⟩)))
  rintro l' ⟨hg, hgr, hP⟩
  refine ⟨hg, hgr, fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hs e).mpr he
  exact hP x hx

/-- **NF5.** -/
theorem sub_nf5_ok (hR : RulesOK IR rules O) (l : L) (c d : U32)
    (hgood : Good TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf5 IR IL rules l c d) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      (Clause.nf5 d.val ∈ O → sub l' c.val BOT) := by
  unfold elcore.core_sub_nf5
  apply WP.spec_bind (hR.nf5 d)
  intro b hb
  cases b with
  | true =>
    have hder : Sub TOP BOT O c.val BOT :=
      Sub.nf5 (hgood.sound (.sub _ _) hcd) (hb.mp rfl)
    apply WP.spec_mono (add_sub_ok hL l k c elcore.CORE_BOTTOM hgood (by simpa using hder))
    rintro l' ⟨hg, hgr, hs⟩
    exact ⟨hg, hgr, fun _ => by simpa using hs⟩
  | false =>
    show WP.spec (ok l) _
    rw [WP.spec_ok]
    exact ⟨hgood, Grow.refl _, fun h => absurd (hb.mpr h) (by simp)⟩

/-- **⊥ over an edge**, edge side. -/
theorem edge_bottom_ok (l : L) (c d : U32) (r : Nat)
    (hgood : Good TOP BOT O (S l k)) (hcd : edge k c.val r d.val) :
    WP.spec (elcore.core_edge_bottom IL l c d) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      (sub l d.val BOT → sub l' c.val BOT) := by
  unfold elcore.core_edge_bottom
  apply WP.spec_bind (hL.has_sub l d elcore.CORE_BOTTOM)
  intro b hb
  cases b with
  | true =>
    have hdb : sub l d.val BOT := by simpa using hb.mp rfl
    have hder : Sub TOP BOT O c.val BOT :=
      Sub.bottomEdge (hgood.sound (.edge _ _ _) hcd) (hgood.sound (.sub _ _) hdb)
    apply WP.spec_mono (add_sub_ok hL l k c elcore.CORE_BOTTOM hgood (by simpa using hder))
    rintro l' ⟨hg, hgr, hs⟩
    exact ⟨hg, hgr, fun _ => by simpa using hs⟩
  | false =>
    show WP.spec (ok l) _
    rw [WP.spec_ok]
    exact ⟨hgood, Grow.refl _, fun h => absurd (hb.mpr (by simpa using h)) (by simp)⟩

/-- **NF4, edge side**: fire the propagations registered at the target. -/
theorem edge_nf4_ok (hK : LinksOK IK edge prop) (l : L) (c r d : U32)
    (hgood : Good TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_nf4 IL IK l k c r d) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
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
  apply WP.spec_mono (addAll_loop_ok hL k l c s hgood hder)
  rintro l' ⟨hg, hgr, hP⟩
  refine ⟨hg, hgr, fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hs e).mpr he
  exact hP x hx

/-- The loop `for p in ps { labels.add_sub(p, ⊥) }`. -/
theorem addBot_loop_ok (l : L) (ps : Slice U32)
    (hgood : Good TOP BOT O (S l k)) (hder : ∀ x ∈ ps.val, Sub TOP BOT O x.val BOT) :
    WP.spec (elcore.core_sub_bottom_back_loop0_loop0 IL l ps 0#usize) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧ ∀ x ∈ ps.val, sub l' x.val BOT := by
  unfold elcore.core_sub_bottom_back_loop0_loop0
  apply WP.spec_mono (foreach_spec ps.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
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
      (by simpa using hder _ (List.getElem_mem hi)))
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
theorem sub_bottom_back_ok (hK : LinksOK IK edge prop) (l : L) (c : U32)
    (hgood : Good TOP BOT O (S l k)) (hcb : sub l c.val BOT) :
    WP.spec (elcore.core_sub_bottom_back IL IK l k c) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧
      ∀ p r, edge k p r c.val → sub l' p BOT := by
  unfold elcore.core_sub_bottom_back
  apply WP.spec_bind (hK.in_roles k c)
  intro roles hroles
  have hcb' : Sub TOP BOT O c.val BOT := hgood.sound (.sub _ _) hcb
  unfold elcore.core_sub_bottom_back_loop0
  apply WP.spec_mono (foreach_spec roles.length (fun x : L × Usize => x.2.val) (fun x => x.1) _
    (fun l' => Good TOP BOT O (S l' k)) (fun a b => Grow (S a k) (S b k))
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
    apply WP.spec_bind (addBot_loop_ok hL k l1 ps hI hder)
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

variable (hL : LabelsOK IL sub queue) (hK : LinksOK IK edge prop)
include hL hK

/-- The loop `for x in roles { add_edge(a, x, t) }` (inner loop of
`core_fire_nf7`): with every edge derivable, it stores them all. -/
theorem addEdges_loop_ok (l : L) (k : K) (a t : U32) (roles : Slice U32)
    (hgood : Good TOP BOT O (S l k))
    (hder : ∀ x ∈ roles.val, Edge TOP BOT O a.val x.val t.val) :
    WP.spec (elcore.core_fire_nf7_loop0_loop0 IL IK l k a t roles 0#usize) fun p =>
      Good TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ x ∈ roles.val, edge p.2 a.val x.val t.val := by
  unfold elcore.core_fire_nf7_loop0_loop0
  apply WP.spec_mono (foreach_spec roles.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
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
    apply WP.spec_bind (add_edge_ok hL hK l1 k1 a _ t hI (hder _ (List.getElem_mem hi)))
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
    (hgood : Good TOP BOT O (S l k)) (hcd : sub l c.val d.val) :
    WP.spec (elcore.core_sub_nf3 IR IL IK rules l k c d) fun p =>
      Good TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ r f, Clause.nf3 d.val r f ∈ O → edge p.2 c.val r f := by
  unfold elcore.core_sub_nf3
  apply WP.spec_bind (hR.nf3 d)
  intro exs hexs
  have hcd' : Sub TOP BOT O c.val d.val := hgood.sound (.sub _ _) hcd
  unfold elcore.core_sub_nf3_loop
  apply WP.spec_mono (foreach_spec exs.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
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
    apply WP.spec_bind (add_edge_ok hL hK l1 k1 c r f hI (Edge.nf3 hcd' hax))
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
    (hgood : Good TOP BOT O (S l k))
    (hder : ∀ T, Clause.nf7 first.val second.val T ∈ O → Edge TOP BOT O a.val T t.val) :
    WP.spec (elcore.core_fire_nf7 IR IL IK rules l k a first second t) fun p =>
      Good TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ T, Clause.nf7 first.val second.val T ∈ O → edge p.2 a.val T t.val := by
  unfold elcore.core_fire_nf7
  apply WP.spec_bind (hR.nf7 first second)
  intro sups hsups
  unfold elcore.core_fire_nf7_loop0
  apply WP.spec_mono (foreach_spec sups.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good TOP BOT O (S p.1 p.2)) (fun p q => Grow (S p.1 p.2) (S q.1 q.2))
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
      (fun y hy => hup y hy (hder _ hT)))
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
    (hgood : Good TOP BOT O (S l k)) (hcd : edge k c.val r.val d.val) :
    WP.spec (elcore.core_edge_lift IR IL IK rules l k c r d) fun p =>
      Good TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧
      ∀ t, Clause.nf6 r.val t ∈ O → edge p.2 c.val t d.val := by
  unfold elcore.core_edge_lift
  apply WP.spec_bind (hR.roles r)
  rintro sups ⟨hup, hdirect, -⟩
  have hcd' : Edge TOP BOT O c.val r.val d.val := hgood.sound (.edge _ _ _) hcd
  unfold elcore.core_edge_lift_loop
  apply WP.spec_mono (foreach_spec sups.length (fun x : L × K × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1)) _
    (fun p => Good TOP BOT O (S p.1 p.2) ∧ edge p.2 c.val r.val d.val)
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
    apply WP.spec_bind (Pₘ := fun p => Good TOP BOT O (S p.1 p.2) ∧ Grow (S l1 k1) (S p.1 p.2) ∧
      edge p.2 c.val (sups.val[i.val]).val d.val)
    · split
      · exact add_edge_ok hL hK l1 k1 c _ d hI (hup _ (List.getElem_mem hi) hcd')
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
