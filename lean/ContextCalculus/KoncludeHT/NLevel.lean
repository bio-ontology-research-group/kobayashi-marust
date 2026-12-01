import ContextCalculus.KoncludeHT.NStrat

/-!
# The level invariant and the nominal bound for the restricted search

Horrocks–Sattler's termination argument for the restricted relation
`RStep` (`NStrat`), with levels read off canonical positions (`nlvl`):

* every created nominal position is an individual position or `niPos x k i`
  with `x` a created nominal position and `k < |cl|`, of level at most
  `nDepth cl` (`LInv.shape`, `LInv.lvl`);
* a blockable node `u` with a lateral edge to a nominal `v` has
  `|u| + level v ≤ nDepth cl` (`LInv.latD`);
* the node of every individual has level 0 (`LInv.indL`);
* for an alive nominal `x` and closure index `k`, the positions `niPos x k _`
  created so far are matched by a pairwise-unequal list of nominal
  `r`-neighbours of `x` with `c` of level at most `level x + 1`, where `≤n r.c`
  is the `k`-th closure entry and is in the label of `x` (`LInv.lists`); so in
  a clash-free state there are at most `n` of them, and at most `N + 1`
  in every reachable state (`LInv.cntB`).

From this, the created nominal positions of level `ℓ + 1` are at most
`|cl| · (N + 1)` times those of level `ℓ`, which bounds `nomC` on every
reachable state and discharges `rnextC_acc_of_bound`.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S S' : NS}

/-- The number of created positions `niPos x k _`. -/
def NS.cnt (S : NS) (x : QNode) (k : Nat) : Nat :=
  (S.created.filter fun v => ∃ i, v = niPos x k i).card

/-- The sum of the numbers of the `≤` entries of the closure (a bound on each). -/
def atMostMax (cl : List XS) : Nat := (cl.map fun s => (s.atMostPart.map (·.1)).getD 0).sum

theorem le_atMostMax {s : XS} (hs : s ∈ cl) {n : Nat} {r : Role} {c : XC}
    (hp : s.atMostPart = some (n, r, c)) : n ≤ atMostMax cl := by
  unfold atMostMax
  have : (s.atMostPart.map (·.1)).getD 0 = n := by rw [hp]; rfl
  rw [← this]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)

/-- The level invariant. -/
structure LInv (cl : List XS) (inds : List Nat) (H : List RIA) (S : NS) : Prop where
  shape : ∀ v ∈ S.created, v.length = 1 → (∃ i ∈ inds, v = indPos i) ∨
    ∃ x k i, x ∈ S.created ∧ x.length = 1 ∧ k < cl.length ∧ v = niPos x k i
  lvl : ∀ v ∈ S.created, v.length = 1 → nlvl v ≤ nDepth cl
  latD : ∀ u ∈ S.alive, ∀ v ∈ S.alive, ∀ r ∈ S.lat u v, 2 ≤ u.length →
    u.length + nlvl v ≤ nDepth cl
  indL : ∀ i ∈ inds, nlvl (S.ind i) = 0
  cntB : ∀ x : QNode, x.length = 1 → ∀ k, S.cnt x k ≤ atMostMax cl + 1
  lists : ∀ x ∈ S.alive, x.length = 1 → ∀ k, 0 < S.cnt x k → ∃ s ∈ S.label x,
    cl.idxOf s = k ∧ ∃ n r c, s.atMostPart = some (n, r, c) ∧ ∃ zs : List QNode, zs.Nodup ∧
      zs.length = S.cnt x k ∧ (∀ z ∈ zs, S.NIW H x r c z) ∧
      ∀ a ∈ zs, ∀ b ∈ zs, a ≠ b → S.Neq a b

/-! ## Merges -/

theorem merge_created {y w : QNode} : (S.merge y w).created = S.created := rfl

theorem merge_cnt {y w x : QNode} {k : Nat} : (S.merge y w).cnt x k = S.cnt x k := rfl

theorem merge_ind {y w : QNode} (i : Nat) : (S.merge y w).ind i = redirect y w (S.ind i) := rfl

theorem merge_neq_of {y w a b : QNode} (h : S.Neq a b) :
    (S.merge y w).Neq (redirect y w a) (redirect y w b) := by
  rcases h with h | h
  · left; show _ ∈ S.neq.image _
    exact Finset.mem_image_of_mem (fun p : QNode × QNode => (redirect y w p.1, redirect y w p.2)) h
  · right; show _ ∈ S.neq.image _
    exact Finset.mem_image_of_mem (fun p : QNode × QNode => (redirect y w p.1, redirect y w p.2)) h

/-- A lateral edge of the merged state is old or comes from `mergeE`. -/
theorem merge_lat_cases {y w u v : QNode} {r : Role} (hr : r ∈ (S.merge y w).lat u v) :
    r ∈ S.lat u v ∨ (¬ TreeRel u v ∧ (r ∈ S.mergeE y w u v ∨ r.inverse ∈ S.mergeE y w v u)) :=
  addE_lat_cases (S := S.merge0 y w) hr

theorem len_dropLast (v : QNode) : v.dropLast.length = v.length - 1 := List.length_dropLast

/-- The depth–level bound survives a merge under the side conditions `H1`–`H3`. -/
theorem latD_merge (hI : NInv cl inds A S) {Dp : Nat}
    (hL : ∀ u ∈ S.alive, ∀ v ∈ S.alive, ∀ r ∈ S.lat u v, 2 ≤ u.length → u.length + nlvl v ≤ Dp)
    {y w : QNode} (hy : y ∈ S.alive) (hw : w ∈ S.alive) (hyw : ¬ y <+: w)
    (hok1 : y.length = 1 → w.length = 1)
    (hok2 : 2 ≤ y.length → w.length = 1 ∨ w = y.dropLast ∨ TreeRel y.dropLast w)
    (H1 : 2 ≤ w.length → w.length ≤ y.length) (H2 : y.length = 1 → nlvl w ≤ nlvl y)
    (H3 : 3 ≤ y.length → w.length = 1 → w ≠ y.dropLast → ¬ TreeRel y.dropLast w →
      y.length - 1 + nlvl w ≤ Dp) :
    ∀ u ∈ (S.merge y w).alive, ∀ v ∈ (S.merge y w).alive, ∀ r ∈ (S.merge y w).lat u v,
      2 ≤ u.length → u.length + nlvl v ≤ Dp := by
  have hI' := hI.merge hy hw hyw hok1 hok2
  have hyn : y.length ≠ 0 := by
    intro h; exact hI.nilA (List.eq_nil_of_length_eq_zero h ▸ hy)
  intro u hu v hv r hr hu2
  have hv1 : v.length = 1 := ((hI'.latShape u hu v hv r hr).1).resolve_left (by omega)
  have hu' := (merge_alive.1 hu).1
  have hv' := (merge_alive.1 hv).1
  rcases merge_lat_cases hr with hr | ⟨htr, hr | hr⟩
  · exact hL u hu' v hv' r hr hu2
  · rcases mergeE_cases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨hl, rfl, rfl, hne, _⟩
    · have hy2 : 2 ≤ y.length := by
        by_contra hc; have := hok1 (by omega); omega
      have := hL y hy v hv' r h hy2
      have := H1 hu2; omega
    · have hy1 : y.length = 1 := ((hI.latShape u hu' y hy r h).1).resolve_left (by omega)
      have := hL u hu' y hy r h hu2
      have := H2 hy1; omega
    · omega
    · have hl' := len_dropLast y
      have := H3 (by omega) hv1 hne htr; omega
  · rcases mergeE_cases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨hl, rfl, rfl, hne, _⟩
    · have hy1 : y.length = 1 := ((hI.latShape y hy u hu' _ h).1).resolve_right (by omega)
      have h' := hI.latSym _ _ _ h
      rw [Role.inverse_inverse] at h'
      have := hL u hu' y hy r h' hu2
      have := H2 hy1; omega
    · have hy2 : 2 ≤ y.length := by
        by_contra hc; have := hok1 (by omega); omega
      have h' := hI.latSym _ _ _ h
      rw [Role.inverse_inverse] at h'
      have := hL y hy v hv' r h' hy2
      have := H1 hu2; omega
    · omega
    · rcases hok2 hl with h1 | h1 | h1
      · omega
      · exact absurd h1 hne
      · exact absurd (treeRel_symm.1 h1) htr

/-- A merge redirects a pairwise-unequal list of NI partners of an alive
nominal `x` to such a list. -/
theorem niw_merge (hI : NInv cl inds A S) {H : List RIA} {y w x z : QNode} {r : Role} {c : XC}
    (hy : y ∈ S.alive) (hw : w ∈ S.alive) (hyw : ¬ y <+: w)
    (hok : y.length = 1 → w.length = 1 ∧ nlvl w ≤ nlvl y)
    (hx : x ∈ (S.merge y w).alive) (hx1 : x.length = 1) (hz : S.NIW H x r c z) :
    (S.merge y w).NIW H x r c (redirect y w z) := by
  have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
  have hwa : w ∈ (S.merge y w).alive := merge_alive.2 ⟨hw, hyw⟩
  have hxy : x ≠ y := fun h => (merge_alive.1 hx).2 (h ▸ List.prefix_refl _)
  obtain ⟨hn, hc, hz1, hlv⟩ := hz
  unfold redirect
  split_ifs with h
  · subst h
    obtain ⟨hw1, hwl⟩ := hok hz1
    refine ⟨⟨hx, hwa, ?_⟩, ?_, hw1, by omega⟩
    · obtain ⟨-, -, hc'⟩ := hn
      rcases hc' with ⟨k, he, -⟩ | ⟨k, he, -⟩ | ⟨r', hr', hs⟩ | ⟨he, -⟩
      · have := congrArg List.length he; simp at this; omega
      · have := congrArg List.length he; simp at this; omega
      · refine Or.inr (Or.inr (Or.inl ⟨r', ?_, hs⟩))
        refine addE_E_sub (S := S.merge0 z w) ?_ (mergeE_mem2 hr')
        unfold TreeRel; omega
      · exact absurd he.symm hxy
    · rw [merge_label, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
  · have hza : z ∈ (S.merge y w).alive :=
      merge_alive.2 ⟨hn.2.1, fun hp => h (prefix_short hyn hz1 hp).symm⟩
    exact ⟨merge_nbr_keep hx hza hn, merge_label_sup _ _ _ _ hc, hz1, hlv⟩

theorem list_merge (hI : NInv cl inds A S) {H : List RIA} {y w x : QNode} {r : Role} {c : XC}
    (hy : y ∈ S.alive) (hw : w ∈ S.alive) (hyw : ¬ y <+: w)
    (hok : y.length = 1 → w.length = 1 ∧ nlvl w ≤ nlvl y) (hnq : ¬ S.Neq y w)
    (hx : x ∈ (S.merge y w).alive) (hx1 : x.length = 1) {zs : List QNode} (hnd : zs.Nodup)
    (hz : ∀ z ∈ zs, S.NIW H x r c z) (hpw : ∀ a ∈ zs, ∀ b ∈ zs, a ≠ b → S.Neq a b) :
    (zs.map (redirect y w)).Nodup ∧ (zs.map (redirect y w)).length = zs.length ∧
      (∀ z ∈ zs.map (redirect y w), (S.merge y w).NIW H x r c z) ∧
      ∀ a ∈ zs.map (redirect y w), ∀ b ∈ zs.map (redirect y w), a ≠ b → (S.merge y w).Neq a b := by
  refine ⟨hnd.map_on ?_, List.length_map _, ?_, ?_⟩
  · intro a ha b hb hab
    by_contra hne
    unfold redirect at hab
    split_ifs at hab with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · subst h1; subst hab; exact hnq (hpw _ ha _ hb hne)
    · subst h2; subst hab; exact hnq ((hpw _ ha _ hb hne).symm)
    · exact hne hab
  · intro z hz'
    obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz'
    exact niw_merge hI hy hw hyw hok hx hx1 (hz z0 hz0)
  · intro a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact merge_neq_of (hpw a0 ha0 b0 hb0 (fun h => hab (h ▸ rfl)))


theorem LInv.merge {H : List RIA} (hL : LInv cl inds H S) (hI : NInv cl inds A S) {y w : QNode}
    (hy : y ∈ S.alive) (hw : w ∈ S.alive) (hyw : ¬ y <+: w)
    (hok1 : y.length = 1 → w.length = 1)
    (hok2 : 2 ≤ y.length → w.length = 1 ∨ w = y.dropLast ∨ TreeRel y.dropLast w)
    (H1 : 2 ≤ w.length → w.length ≤ y.length) (H2 : y.length = 1 → nlvl w ≤ nlvl y)
    (H3 : 3 ≤ y.length → w.length = 1 → w ≠ y.dropLast → ¬ TreeRel y.dropLast w →
      y.length - 1 + nlvl w ≤ nDepth cl) (hnq : ¬ S.Neq y w) :
    LInv cl inds H (S.merge y w) where
  shape := hL.shape
  lvl := hL.lvl
  latD := latD_merge hI hL.latD hy hw hyw hok1 hok2 H1 H2 H3
  indL := by
    intro i hi
    rw [merge_ind]; unfold redirect
    split_ifs with h
    · have h1 := (hI.indA i hi).2.1
      rw [h] at h1
      have := H2 h1; have := hL.indL i hi; rw [h] at this; omega
    · exact hL.indL i hi
  cntB := hL.cntB
  lists := by
    intro x hx hx1 k hk
    obtain ⟨s, hs, hidx, n, r, c, hp, zs, hnd, hlen, hz, hpw⟩ :=
      hL.lists x (merge_alive.1 hx).1 hx1 k hk
    obtain ⟨h1, h2, h3, h4⟩ := list_merge hI hy hw hyw (fun h => ⟨hok1 h, H2 h⟩) hnq hx hx1 hnd hz hpw
    exact ⟨s, merge_label_sup _ _ _ _ hs, hidx, n, r, c, hp, _, h1, h2.trans hlen, h3, h4⟩


/-! ## Extensions (the label rules and the generating rule) -/

theorem cnt_eq_of {S S' : NS}
    (hcr : ∀ v, v.length = 1 → (v ∈ S'.created ↔ v ∈ S.created)) (x : QNode) (k : Nat) :
    S'.cnt x k = S.cnt x k := by
  unfold NS.cnt; congr 1; ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, i, rfl⟩; exact ⟨(hcr _ (niPos_length _ _ _)).1 h1, i, rfl⟩
  · rintro ⟨h1, i, rfl⟩; exact ⟨(hcr _ (niPos_length _ _ _)).2 h1, i, rfl⟩

theorem LInv.ext {H : List RIA} (hL : LInv cl inds H S) (hE : NExt S S')
    (hcr : ∀ v, v.length = 1 → (v ∈ S'.created ↔ v ∈ S.created))
    (hal : ∀ x ∈ S'.alive, x.length = 1 → x ∈ S.alive)
    (hlat : ∀ u ∈ S'.alive, ∀ v ∈ S'.alive, ∀ r ∈ S'.lat u v,
      u ∈ S.alive ∧ v ∈ S.alive ∧ r ∈ S.lat u v)
    (hind : S'.ind = S.ind) : LInv cl inds H S' where
  shape := by
    intro v hv hv1
    rcases hL.shape v ((hcr v hv1).1 hv) hv1 with h | ⟨x, k, i, hx, hx1, hk, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, k, i, (hcr x hx1).2 hx, hx1, hk, he⟩
  lvl := fun v hv hv1 => hL.lvl v ((hcr v hv1).1 hv) hv1
  latD := by
    intro u hu v hv r hr hu2
    obtain ⟨hu', hv', hr'⟩ := hlat u hu v hv r hr
    exact hL.latD u hu' v hv' r hr' hu2
  indL := fun i hi => by rw [hind]; exact hL.indL i hi
  cntB := fun x hx k => by rw [cnt_eq_of hcr]; exact hL.cntB x hx k
  lists := by
    intro x hx hx1 k hk
    rw [cnt_eq_of hcr] at hk ⊢
    obtain ⟨s, hs, hidx, n, r, c, hp, zs, hnd, hlen, hz, hpw⟩ := hL.lists x (hal x hx hx1) hx1 k hk
    refine ⟨s, hE.label _ (hal x hx hx1) hs, hidx, n, r, c, hp, zs, hnd, hlen, fun z hz' => ?_,
      fun a ha b hb hab => hE.neqP (hpw a ha b hb hab)⟩
    obtain ⟨hn, hc, h1, h2⟩ := hz z hz'
    exact ⟨hE.nbr hn, hE.label _ hn.2.1 hc, h1, h2⟩

theorem LInv.addLabel {H : List RIA} (hL : LInv cl inds H S) (v : QNode) (p : XS) :
    LInv cl inds H (S.addLabel v p) :=
  hL.ext (NExt.addLabel S v p) (fun _ _ => Iff.rfl) (fun _ hx _ => hx)
    (fun _ hu _ hv _ hr => ⟨hu, hv, hr⟩) rfl

theorem LInv.mkN_tree {H : List RIA} (hL : LInv cl inds H S) (h0 : S.Inv0) {x : QNode} {r : Role}
    {f : XS} {ps : List QNode} (hps : ∀ v ∈ ps, v ∉ S.created ∧ 2 ≤ v.length ∧ v.dropLast = x) :
    LInv cl inds H (S.mkN x r f ps) := by
  have hnot : ∀ u v, ∀ t ∈ NS.newE x r ps u v, TreeRel u v := by
    intro u v t ht
    simp only [NS.newE] at ht
    split_ifs at ht with h
    · obtain ⟨rfl, hv⟩ := h
      exact Or.inl ⟨(hps v hv).2.1, (hps v hv).2.2.symm⟩
    · simp at ht
  refine hL.ext (NExt.mkN S x r f fun v hv ha => (hps v hv).1 (h0.aliveC ha)) ?_ ?_ ?_ rfl
  · intro v hv1
    simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact h
      · have := (hps v h).2.1; omega
    · exact Or.inl
  · intro v hv hv1
    simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset] at hv
    rcases hv with hv | hv
    · exact hv
    · have := (hps v hv).2.1; omega
  · intro u hu v hv t ht
    have ht' : t ∈ S.lat u v := by
      rcases addE_lat_cases (S := S.mk0 f ps) ht with ht | ⟨htr, ht | ht⟩
      · exact ht
      · exact absurd (hnot u v t ht) htr
      · exact absurd (treeRel_symm.1 (hnot v u _ ht)) htr
    obtain ⟨hu', hv'⟩ := h0.latC u v t ht'
    have hal : ∀ w ∈ (S.mkN x r f ps).alive, w ∈ S.created → w ∈ S.alive := by
      intro w hw hc
      simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset] at hw
      exact hw.resolve_right fun h => (hps w h).1 hc
    exact ⟨hal u hu hu', hal v hv hv', ht'⟩

theorem NStep.base_shape (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    (hk : ∀ S' ∈ Gs, NExt S S' ∧ nomC S' = nomC S) (hS' : S' ∈ Gs) :
    (∃ v p, S' = S.addLabel v p) ∨ ∃ x r f ps, x ∈ S.alive ∧
      (∀ v ∈ ps, v ∉ S.created ∧ 2 ≤ v.length ∧ v.dropLast = x) ∧ S' = S.mkN x r f ps := by
  cases h with
  | not => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | and => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | and₂ => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | or => simp at hS'; rcases hS' with h | h <;> exact Or.inl ⟨_, _, h⟩
  | all => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | allTrans => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | rule => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | domain => simp at hS'; exact Or.inl ⟨_, _, hS'⟩
  | choose => simp at hS'; rcases hS' with h | h <;> exact Or.inl ⟨_, _, h⟩
  | @gen x s n r f g hx _ _ _ _ hfresh =>
      simp at hS'
      refine Or.inr ⟨x, r, f, _, hx, fun v hv => ?_, hS'⟩
      obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hv
      have : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have : x.length ≠ 0 := by simpa using this
      exact ⟨hfresh _ hv, by simp; omega, by simp⟩
  | merge _ _ _ _ _ _ hall _ _ honly =>
      exfalso
      obtain ⟨y, hy, z, -, -, -, -, rfl⟩ := honly S' hS'
      exact (merge_alive.1 ((hk _ hS').1.alive (hall y hy).1.2.1)).2 (List.prefix_refl _)
  | @nom x i hx =>
      exfalso
      simp at hS'; subst hS'
      exact (merge_alive.1 ((hk _ (List.mem_singleton_self _)).1.alive hx)).2 (List.prefix_refl _)
  | @nn x y s n r c g hx _ hs hp _ _ _ _ _ hfresh =>
      exfalso
      obtain ⟨m, hm1, hmn, rfl⟩ := mem_nnAlts.1 hS'
      have := nn_nomC_lt (S := S) (r := r) (c := c) hm1 hmn hfresh
      have := (hk _ hS').2; omega


/-! ## Canonical positions and counts -/

theorem niPos_eq_iff {a b : QNode} {k k' i i' : Nat} :
    niPos a k i = niPos b k' i' ↔ a.headD 0 = b.headD 0 ∧ k = k' ∧ i = i' := by
  unfold niPos
  simp only [List.cons.injEq, and_true, Nat.pair_eq_pair, Nat.add_right_cancel_iff]
  tauto

theorem eq_of_len1 {a b : QNode} (ha : a.length = 1) (hb : b.length = 1)
    (h : a.headD 0 = b.headD 0) : a = b := by
  match a, b, ha, hb with
  | [p], [q], _, _ => simp at h; rw [h]

theorem indPos_ne_niPos {j : Nat} {x : QNode} {k i : Nat} : indPos j ≠ niPos x k i := by
  intro h
  unfold indPos niPos at h
  simp only [List.cons.injEq, and_true, Nat.pair_eq_pair] at h
  omega

theorem niPos_ne_self {x : QNode} {k i : Nat} : niPos x k i ≠ x := by
  intro h
  have := nlvl_niPos x k i
  rw [h] at this; omega

theorem cnt_insert {S S' : NS} {p : QNode} (hcr : ∀ v, v ∈ S'.created ↔ v ∈ S.created ∨ v = p)
    (hpc : p ∉ S.created) (x : QNode) (k : Nat) :
    S'.cnt x k = S.cnt x k + if ∃ i, p = niPos x k i then 1 else 0 := by
  unfold NS.cnt
  split_ifs with hP
  · rw [← Finset.card_insert_of_notMem (s := S.created.filter _) (a := p)
      (fun h => hpc (Finset.mem_filter.1 h).1)]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_insert, hcr]
    constructor
    · rintro ⟨h | rfl, hv⟩
      · exact Or.inr ⟨h, hv⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h, hv⟩)
      · exact ⟨Or.inr rfl, hP⟩
      · exact ⟨Or.inl h, hv⟩
  · rw [Nat.add_zero]; congr 1; ext v
    simp only [Finset.mem_filter, hcr]
    constructor
    · rintro ⟨h | rfl, hv⟩
      · exact ⟨h, hv⟩
      · exact absurd hv hP
    · rintro ⟨h, hv⟩; exact ⟨Or.inl h, hv⟩

theorem LInv.cnt_pos_created {H : List RIA} (hL : LInv cl inds H S) {x : QNode} (hx1 : x.length = 1)
    {k : Nat} (hk : 0 < S.cnt x k) : x ∈ S.created := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hk
  obtain ⟨hvc, i, rfl⟩ := Finset.mem_filter.1 hv
  rcases hL.shape _ hvc (niPos_length _ _ _) with ⟨j, -, hj⟩ | ⟨x', k', i', hx', hx1', -, he⟩
  · exact absurd hj.symm indPos_ne_niPos
  · rw [eq_of_len1 hx1 hx1' (niPos_eq_iff.1 he).1]; exact hx'

/-- In a clash-free state, at most `n` positions `niPos x k _` exist for
the `≤n` entry with index `k` in the label of `x`. -/
theorem LInv.cnt_le {H : List RIA} (hL : LInv cl inds H S) (hI : NInv cl inds A S)
    (hnc : ¬ S.Clash H) {x : QNode} (hx : x ∈ S.alive) (hx1 : x.length = 1) {s : XS}
    (hs : s ∈ S.label x) {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c)) :
    S.cnt x (cl.idxOf s) ≤ n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s', hs', hidx, n', r', c', hp', zs, hnd, hlen, hz, hpw⟩ :=
    hL.lists x hx hx1 (cl.idxOf s) (by omega)
  have hss : s' = s := (List.idxOf_inj (hI.labels x hx s' hs')).1 hidx
  subst hss
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl, rfl⟩ := hp'
  apply hnc
  refine ⟨x, hx, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s', hs', n, r, c, hp,
    zs.take (n + 1), hnd.sublist (List.take_sublist _ _), ?_, ?_, ?_⟩)))))⟩
  · rw [List.length_take, hlen]; omega
  · intro a ha b hb hab
    exact hpw a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb) hab
  · intro z hz'
    obtain ⟨hn, hc, -⟩ := hz z (List.mem_of_mem_take hz')
    exact ⟨hn, hc⟩

theorem NExt.addNeq' (S : NS) (p : QNode) (ws : List QNode) : NExt S (S.addNeq p ws) :=
  ⟨subset_rfl, fun _ _ => subset_rfl, fun _ => subset_rfl, fun _ _ => subset_rfl,
    Finset.subset_union_left⟩

/-- A lateral candidate of a nominal is joined to it by a lateral edge. -/
theorem lat_of_lateral {H : List RIA} {x y : QNode} {r : Role} (hn : S.Nbr H x r y)
    (hx1 : x.length = 1) (hy2 : 2 ≤ y.length) (hyx : y.dropLast ≠ x) : ∃ t, t ∈ S.lat x y := by
  obtain ⟨-, -, hc⟩ := hn
  rcases hc with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨t, ht, -⟩ | ⟨he, -⟩
  · simp at hyx
  · simp at hx1; simp [hx1] at hy2
  · exact ⟨t, ht⟩
  · rw [he] at hy2; omega


/-! ## The conversion of the NI step -/

theorem LInv.convertW (hcl : NClosed T cl) (hL : LInv cl inds T.rias S) (hI : NInv cl inds A S)
    (hnc : ¬ S.Clash T.rias) {x y : QNode} {s : XS} {n : Nat} {r : Role} {c : XC} {i : Nat}
    {ws : List QNode} (hx : x ∈ S.alive) (hx1 : x.length = 1) (hs : s ∈ S.label x)
    (hp : s.atMostPart = some (n, r, c)) (hnb : S.Nbr T.rias x r y) (hy2 : 2 ≤ y.length)
    (hyx : y.dropLast ≠ x) (hws : ∀ z, z ∈ ws ↔ S.NIW T.rias x r c z)
    (hpc : niPos x (cl.idxOf s) i ∉ S.created) :
    LInv cl inds T.rias (S.convertW x r c y (niPos x (cl.idxOf s) i) ws) := by
  set k := cl.idxOf s with hk
  set p := niPos x k i with hpdef
  have hp1 : p.length = 1 := niPos_length _ _ _
  have hscl : s ∈ cl := hI.labels x hx s hs
  obtain ⟨t, ht⟩ := lat_of_lateral hnb hx1 hy2 hyx
  have hyD := hL.latD y hnb.2.1 x hx t.inverse (hI.latSym _ _ _ ht) hy2
  have hlp : nlvl p = nlvl x + 1 := nlvl_niPos _ _ _
  -- the state before the merge
  set S1 := (S.mkN x r ⟨c, false⟩ [p]).addNeq p ws with hS1
  have hwa : ∀ z ∈ ws, z ∈ S.alive := fun z hz => ((hws z).1 hz).1.2.1
  have hI1 : NInv cl inds A S1 := by
    have hc := hcl.toXClosed
    have hI' := hI.mkN (r := r) (fl := ⟨c, false⟩) (ps := [p]) hx (by simpa using hpc)
      (hc.choose _ hscl _ _ _ hp).1 (hcl.selfAtMost _ hscl _ _ _ hp)
      (by intro v hv; simp at hv; subst hv; exact Or.inr hp1)
    exact hI'.addNeq (p := p) (ws := ws) (show p ∈ S.created ∪ [p].toFinset by simp)
      (fun z hz => Finset.mem_union_left _ (hI.aliveC (hwa z hz)))
  have hE1 : NExt S S1 :=
    (NExt.mkN S x r ⟨c, false⟩ (ps := [p]) (fun v hv ha => by
      simp at hv; subst hv; exact hpc (hI.aliveC ha))).trans (NExt.addNeq' _ _ _)
  have hcr1 : ∀ v, v ∈ S1.created ↔ v ∈ S.created ∨ v = p := by
    intro v; simp [hS1, NS.addNeq, NS.mkN, NS.addE, NS.mk0]; tauto
  have hal1 : ∀ v, v ∈ S1.alive ↔ v ∈ S.alive ∨ v = p := by
    intro v; simp [hS1, NS.addNeq, NS.mkN, NS.addE, NS.mk0]; tauto
  have hlat1 : ∀ u v, ∀ t ∈ S1.lat u v, t ∈ S.lat u v ∨ u.length = 1 ∧ v.length = 1 := by
    intro u v t ht
    rcases addE_lat_cases (S := S.mk0 ⟨c, false⟩ [p]) (E := NS.newE x r [p]) ht with
      h | ⟨-, h | h⟩
    · exact Or.inl h
    · simp only [NS.newE] at h; split_ifs at h with he
      · obtain ⟨rfl, hv⟩ := he; simp at hv; subst hv; exact Or.inr ⟨hx1, hp1⟩
      · simp at h
    · simp only [NS.newE] at h; split_ifs at h with he
      · obtain ⟨rfl, hv⟩ := he; simp at hv; subst hv; exact Or.inr ⟨hp1, hx1⟩
      · simp at h
  have hxa1 : x ∈ S1.alive := (hal1 x).2 (Or.inl hx)
  have hpa1 : p ∈ S1.alive := (hal1 p).2 (Or.inr rfl)
  have hniwp : S1.NIW T.rias x r c p := by
    refine ⟨⟨hxa1, hpa1, Or.inr (Or.inr (Or.inl ⟨r, ?_, SubRole.refl _⟩))⟩, ?_, hp1, by omega⟩
    · refine addE_E_sub (S := S.mk0 ⟨c, false⟩ [p]) (E := NS.newE x r [p]) ?_ (by simp [NS.newE])
      unfold TreeRel; omega
    · simp [hS1, NS.addNeq, NS.mkN, NS.addE, NS.mk0]
  have hniwS : ∀ {x r c} z, S.NIW T.rias x r c z → S1.NIW T.rias x r c z := by
    rintro x r c z ⟨hn, hc, h1, h2⟩
    exact ⟨hE1.nbr hn, hE1.label _ hn.2.1 hc, h1, h2⟩
  have hneqp : ∀ z, S.NIW T.rias x r c z → S1.Neq p z := by
    intro z hz; left
    simp only [hS1, NS.addNeq, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨z, (hws z).2 hz, rfl⟩
  have hcnt : ∀ x' : QNode, x'.length = 1 → ∀ k', S1.cnt x' k' =
      S.cnt x' k' + if x' = x ∧ k' = k then 1 else 0 := by
    intro x' hx' k'
    rw [cnt_insert hcr1 hpc]
    congr 1
    by_cases h : x' = x ∧ k' = k
    · rw [if_pos h, if_pos ⟨i, by rw [h.1, h.2]⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨i', he⟩
      obtain ⟨h1, h2, -⟩ := niPos_eq_iff.1 he
      exact h ⟨eq_of_len1 hx' hx1 h1.symm, h2.symm⟩
  have hle := hL.cnt_le hI hnc hx hx1 hs hp
  have hL1 : LInv cl inds T.rias S1 :=
    { shape := by
        intro v hv hv1
        rcases (hcr1 v).1 hv with hv | rfl
        · rcases hL.shape v hv hv1 with h | ⟨x', k', i', hx', h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨x', k', i', (hcr1 x').2 (Or.inl hx'), h1, h2, h3⟩
        · exact Or.inr ⟨x, k, i, (hcr1 x).2 (Or.inl (hI.aliveC hx)), hx1,
            List.idxOf_lt_length_of_mem hscl, rfl⟩
      lvl := by
        intro v hv hv1
        rcases (hcr1 v).1 hv with hv | rfl
        · exact hL.lvl v hv hv1
        · omega
      latD := by
        intro u hu v hv t ht hu2
        rcases hlat1 u v t ht with ht | h
        · obtain ⟨hu', hv'⟩ := hI.latC u v t ht
          have hu'' := ((hal1 u).1 hu).resolve_right (fun h => hpc (h ▸ hu'))
          have hv'' := ((hal1 v).1 hv).resolve_right (fun h => hpc (h ▸ hv'))
          exact hL.latD u hu'' v hv'' t ht hu2
        · omega
      indL := hL.indL
      cntB := by
        intro x' hx' k'
        rw [hcnt x' hx' k']
        split_ifs with h
        · obtain ⟨h1, h2⟩ := h
          subst h1; rw [h2, hk]
          have := le_atMostMax hscl hp; omega
        · have := hL.cntB x' hx' k'; omega
      lists := by
        intro x' hx' hx'1 k' hk'
        rw [hcnt x' hx'1 k'] at hk' ⊢
        by_cases h : x' = x ∧ k' = k
        · obtain ⟨rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩]
          by_cases h0 : S.cnt x' k = 0
          · refine ⟨s, hE1.label _ hx hs, rfl, n, r, c, hp, [p], by simp, by simp [h0], ?_, ?_⟩
            · intro z hz; simp at hz; subst hz; exact hniwp
            · intro a ha b hb hab; simp at ha hb; subst ha; subst hb; exact absurd rfl hab
          · obtain ⟨s', hs', hidx, n', r', c', hp', zs, hnd, hlen, hz, hpw⟩ :=
              hL.lists x' hx hx1 k (by omega)
            have hss : s' = s := (List.idxOf_inj (hI.labels x' hx s' hs')).1 hidx
            subst hss
            rw [hp] at hp'
            simp only [Option.some.injEq, Prod.mk.injEq] at hp'
            obtain ⟨rfl, rfl, rfl⟩ := hp'
            refine ⟨s', hE1.label _ hx hs, rfl, n, r, c, hp, p :: zs, ?_, by simp [hlen], ?_, ?_⟩
            · refine List.nodup_cons.2 ⟨fun hm => hpc (hI.aliveC (hz p hm).1.2.1), hnd⟩
            · intro z hz'
              rcases List.mem_cons.1 hz' with rfl | hz'
              · exact hniwp
              · exact hniwS z (hz z hz')
            · intro a ha b hb hab
              rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
              · exact absurd rfl hab
              · exact hneqp b (hz b hb)
              · exact (hneqp a (hz a ha)).elim Or.inr Or.inl
              · exact hE1.neqP (hpw a ha b hb hab)
        · rw [if_neg h, Nat.add_zero] at hk' ⊢
          have hx'S : x' ∈ S.alive := ((hal1 x').1 hx').resolve_right (by
            rintro rfl; exact hpc (hL.cnt_pos_created hp1 hk'))
          obtain ⟨s', hs', hidx, n', r', c', hp', zs, hnd, hlen, hz, hpw⟩ :=
            hL.lists x' hx'S hx'1 k' hk'
          exact ⟨s', hE1.label _ hx'S hs', hidx, n', r', c', hp', zs, hnd, hlen,
            fun z hz' => hniwS z (hz z hz'), fun a ha b hb hab => hE1.neqP (hpw a ha b hb hab)⟩ }
  have hya1 : y ∈ S1.alive := (hal1 y).2 (Or.inl hnb.2.1)
  have hnq : ¬ S1.Neq y p := by
    have hyp : y ≠ p := fun h => by rw [h] at hy2; omega
    have key : ∀ q ∈ S1.neq, q ≠ (y, p) ∧ q ≠ (p, y) := by
      intro q hq
      simp only [hS1, NS.addNeq, NS.mkN, NS.addE, NS.mk0, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, List.mem_toFinset, List.mem_map, List.mem_singleton] at hq
      rcases hq with (hq | ⟨⟨h1, h2⟩, -⟩) | ⟨z, hz, rfl⟩
      · have := hI.neqC q hq
        constructor <;> rintro rfl
        · exact hpc this.2
        · exact hpc this.1
      · constructor <;> rintro rfl
        · exact hyp h1
        · exact hyp h2
      · constructor
        · intro he; simp only [Prod.mk.injEq] at he; exact hyp he.1.symm
        · intro he; simp only [Prod.mk.injEq] at he
          have := ((hws z).1 hz).2.2.1; rw [he.2] at this; omega
    rintro (h | h)
    · exact (key _ h).1 rfl
    · exact (key _ h).2 rfl
  exact hL1.merge hI1 hya1 hpa1 (fun hpre => by have := hpre.length_le; omega)
    (fun h => by omega) (fun _ => Or.inl hp1) (fun h => by omega) (fun h => by omega)
    (fun _ _ _ _ => by omega) hnq


/-! ## Every restricted step keeps the level invariant -/

theorem canMerge_H1 {x y z : QNode} (h : CanMerge x y z) : 2 ≤ z.length → z.length ≤ y.length := by
  have hd := len_dropLast
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3, h4 | h4⟩
  · omega
  · omega
  · intro; have := hd y; omega
  · intro; have := hd y; have := hd z; rw [h3] at *; rw [h4] at *; omega
  · intro; have := hd y; have := hd x; rw [h3] at *; rw [h4] at *; omega

theorem merge_H3 {H : List RIA} (hI : NInv cl inds A S) (hL : LInv cl inds H S) {x y z : QNode}
    {r : Role} (hny : S.Nbr H x r y) (hnz : S.Nbr H x r z)
    (hres : x.length = 1 → 2 ≤ y.length → y.dropLast = x) (hyz : y ≠ z) (h3 : 3 ≤ y.length)
    (hz1 : z.length = 1) (hzd : z ≠ y.dropLast) (htr : ¬ TreeRel y.dropLast z) :
    y.length - 1 + nlvl z ≤ nDepth cl := by
  have hxa := hny.1
  have hxn : x.length ≠ 0 := by
    intro h; exact hI.nilA (List.eq_nil_of_length_eq_zero h ▸ hxa)
  have hx2 : 2 ≤ x.length := by
    by_contra hc
    have := hres (by omega) (by omega)
    have := len_dropLast y; rw [‹y.dropLast = x›] at this; omega
  -- `y` is a tree neighbour of `x` or `x` itself
  have hy : (y.dropLast = x ∧ y.length = x.length + 1) ∨ (x.dropLast = y ∧ y.length + 1 = x.length)
      ∨ y = x := by
    obtain ⟨-, hya, hc⟩ := hny
    rcases hc with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨t, ht, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
    · have := (hI.latShape x hxa y hya t ht).1; omega
    · exact Or.inr (Or.inr rfl)
  obtain ⟨-, hza, hc⟩ := hnz
  rcases hc with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨t, ht, -⟩ | ⟨rfl, -⟩
  · simp only [List.length_append, List.length_singleton] at hz1; omega
  · exfalso
    have hxd : (z ++ [k]).dropLast = z := by simp
    rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩ | rfl
    · apply htr; rw [h1]; exact Or.inr ⟨hx2, hxd.symm⟩
    · exact hyz (h1.symm.trans hxd)
    · exact hzd hxd.symm
  · have := hL.latD x hxa z hza t ht hx2
    rcases hy with ⟨-, h1⟩ | ⟨-, h1⟩ | rfl <;> omega
  · omega

theorem RStep.linv (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    (hL : LInv cl inds T.rias S) (hnc : ¬ S.Clash T.rias) {Gs : List NS} (h : RStep T cl S Gs)
    (hS' : S' ∈ Gs) (hnc' : ¬ S'.Clash T.rias) : LInv cl inds T.rias S' := by
  cases h with
  | base h hk =>
      rcases h.base_shape hI hk hS' with ⟨v, p, rfl⟩ | ⟨x, r, f, ps, -, hps, rfl⟩
      · exact hL.addLabel v p
      · exact hL.mkN_tree hI.toInv0 hps
  | @merge x s n r c ys Gs hx hi hs hp hnd hl hall hres hex hcov honly =>
      obtain ⟨y, hy, z, hz, hyz, hn, hcm, hdir, rfl⟩ := honly S' hS'
      obtain ⟨h1, h2, h3⟩ := canMerge_ok hyz hcm
      exact hL.merge hI (hall y hy).1.2.1 (hall z hz).1.2.1 h1 h2 h3 (canMerge_H1 hcm) hdir
        (fun hy3 hz1 hzd htr => merge_H3 hI hL (hall y hy).1 (hall z hz).1
          (fun hx1 hy2 => hres hx1 y hy hy2) hyz hy3 hz1 hzd htr) hn
  | @nom x i hx hi hn hia hne =>
      simp at hS'; subst hS'
      have hii : i ∈ inds := by
        by_contra h; rw [hI.indN i h] at hia; exact hI.nilA hia
      have hl := (hI.indA i hii).2.1
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hyw : ¬ x <+: S.ind i := fun hp => hne (prefix_short hxn hl hp)
      have hnq : ¬ S.Neq x (S.ind i) := by
        intro hq
        apply hnc'
        have h' := merge_neq_of (y := x) (w := S.ind i) hq
        unfold redirect at h'
        rw [if_pos rfl, if_neg (Ne.symm hne)] at h'
        refine ⟨S.ind i, merge_alive.2 ⟨hia, hyw⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
        exact h'.elim id id
      exact hL.merge hI hx hia hyw (fun _ => hl) (fun _ => Or.inl hl) (fun h => by omega)
        (fun _ => by rw [hL.indL i hii]; omega)
        (fun _ _ _ _ => by rw [hL.indL i hii]; have := hD x hx; omega) hnq
  | @ni x y s n r c i ms ws hx hl hs hp hnb hy2 hyx hc hms hws hpc =>
      rcases List.mem_append.1 hS' with hS' | hS'
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hS'
        obtain ⟨hz', hnq⟩ := (hms z).1 hz
        obtain ⟨t, ht⟩ := lat_of_lateral hnb hl hy2 hyx
        have hyD := hL.latD y hnb.2.1 x hx t.inverse (hI.latSym _ _ _ ht) hy2
        have hz1 := hz'.2.2.1
        have hzl := hz'.2.2.2
        exact hL.merge hI hnb.2.1 hz'.1.2.1 (fun hpre => by have := hpre.length_le; omega)
          (fun h => by omega) (fun _ => Or.inl hz1) (fun h => by omega) (fun h => by omega)
          (fun _ _ _ _ => by omega) hnq
      · simp at hS'; subst hS'
        exact hL.convertW hcl hI hnc hx hl hs hp hnb hy2 hyx hws hpc


/-! ## The initial state and reachable states -/

theorem init_created {v : QNode} :
    v ∈ (NS.init A inds).created ↔ ∃ i ∈ inds, indPos i = v := by
  simp [NS.init]

theorem LInv.init (H : List RIA) : LInv cl inds H (NS.init A inds) where
  shape := by
    intro v hv _
    obtain ⟨i, hi, rfl⟩ := init_created.1 hv
    exact Or.inl ⟨i, hi, rfl⟩
  lvl := by
    intro v hv _
    obtain ⟨i, hi, rfl⟩ := init_created.1 hv
    rw [nlvl_indPos]; omega
  latD := by
    intro u hu v hv r hr hu2
    obtain ⟨i, hi, rfl⟩ := init_alive.1 hu
    simp [indPos] at hu2
  indL := by
    intro i hi
    show nlvl (if i ∈ inds then indPos i else []) = 0
    rw [if_pos hi, nlvl_indPos]
  cntB := by
    intro x _ k
    have : (NS.init A inds).cnt x k = 0 := by
      unfold NS.cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v hv ⟨i, rfl⟩
      obtain ⟨j, -, hj⟩ := init_created.1 hv
      exact indPos_ne_niPos hj
    omega
  lists := by
    intro x _ _ k hk
    exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hk
    obtain ⟨hvc, i, rfl⟩ := Finset.mem_filter.1 hv
    obtain ⟨j, -, hj⟩ := init_created.1 hvc
    exact indPos_ne_niPos hj

theorem RStep.nomC_le {Gs : List NS} (h : RStep T cl S Gs) (hS' : S' ∈ Gs) :
    nomC S' ≤ nomC S + 1 := by
  cases h with
  | base _ hk => have := (hk S' hS').2; omega
  | merge _ _ _ _ _ _ _ _ _ _ honly =>
      obtain ⟨y, -, z, -, -, -, -, -, rfl⟩ := honly S' hS'
      exact Nat.le_succ _
  | nom => simp at hS'; subst hS'; exact Nat.le_succ _
  | ni _ _ _ _ _ _ _ _ _ _ hpc =>
      rcases List.mem_append.1 hS' with hS' | hS'
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hS'
        exact Nat.le_succ _
      · simp at hS'; subst hS'
        rw [convertW_nomC (niPos_length _ _ _) hpc]

/-- The invariants on clash-free reachable states. -/
theorem RReach.linv (hcl : NClosed T cl) {S₀ : NS} (hI : NInv cl inds A S₀)
    (hD : NDepthOK cl S₀) (hL : LInv cl inds T.rias S₀) {S : NS}
    (h : Relation.ReflTransGen (RNextC T cl) S₀ S) :
    ¬ S.Clash T.rias → NInv cl inds A S ∧ NDepthOK cl S ∧ LInv cl inds T.rias S := by
  induction h with
  | refl => exact fun _ => ⟨hI, hD, hL⟩
  | tail _ hn ih =>
      intro hnc'
      obtain ⟨hnc, Gs, hs, hm⟩ := hn
      obtain ⟨hI1, hD1, hL1⟩ := ih hnc
      exact ⟨hs.ninv hcl hI1 _ hm, (hs.measure hcl hI1 hD1 hm hnc').1,
        hs.linv hcl hI1 hD1 hL1 hnc hm hnc'⟩

/-! ## Counting -/

/-- The bound on the created nominal positions. -/
def nomBound (cl : List XS) (inds : List Nat) : Nat :=
  (nDepth cl + 1) * (inds.length * (cl.length * (atMostMax cl + 1) + 1) ^ nDepth cl)

/-- The parent code and closure index of a canonical new-nominal position. -/
def niParent (v : QNode) : QNode × Nat :=
  ([(Nat.unpair ((Nat.unpair (v.headD 0)).1 - 1)).1], (Nat.unpair ((Nat.unpair (v.headD 0)).1 - 1)).2)

theorem niParent_niPos {x : QNode} (hx : x.length = 1) (k i : Nat) :
    niParent (niPos x k i) = (x, k) := by
  unfold niParent niPos
  simp only [List.headD_cons, Nat.unpair_pair, Nat.add_sub_cancel]
  rw [eq_of_len1 (a := [x.headD 0]) (b := x) rfl hx (by simp)]

theorem LInv.lvl_card {H : List RIA} (hL : LInv cl inds H S) (ℓ : Nat) :
    (S.created.filter fun v => v.length = 1 ∧ nlvl v = ℓ).card ≤
      inds.length * (cl.length * (atMostMax cl + 1)) ^ ℓ := by
  induction ℓ with
  | zero =>
      rw [pow_zero, Nat.mul_one]
      refine (Finset.card_le_card ?_).trans (List.toFinset_card_le (inds.map indPos)) |>.trans
        (by rw [List.length_map])
      intro v hv
      obtain ⟨hvc, hv1, hl⟩ := Finset.mem_filter.1 hv
      rcases hL.shape v hvc hv1 with ⟨i, hi, rfl⟩ | ⟨x, k, i, -, -, -, rfl⟩
      · exact List.mem_toFinset.2 (List.mem_map.2 ⟨i, hi, rfl⟩)
      · rw [nlvl_niPos] at hl; omega
  | succ ℓ ih =>
      have hmaps : ∀ v ∈ S.created.filter (fun v => v.length = 1 ∧ nlvl v = ℓ + 1),
          niParent v ∈ (S.created.filter fun v => v.length = 1 ∧ nlvl v = ℓ) ×ˢ
            Finset.range cl.length := by
        intro v hv
        obtain ⟨hvc, hv1, hl⟩ := Finset.mem_filter.1 hv
        rcases hL.shape v hvc hv1 with ⟨i, hi, rfl⟩ | ⟨x, k, i, hx, hx1, hk, rfl⟩
        · rw [nlvl_indPos] at hl; omega
        · rw [niParent_niPos hx1, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
          rw [nlvl_niPos] at hl
          refine ⟨⟨hx, hx1, ?_⟩, hk⟩
          show nlvl x = ℓ; omega
      have h := Finset.card_le_mul_card_image_of_maps_to hmaps (atMostMax cl + 1) (by
        intro b hb
        obtain ⟨hb1, -⟩ := Finset.mem_product.1 hb
        obtain ⟨-, hb1, -⟩ := Finset.mem_filter.1 hb1
        refine (Finset.card_le_card ?_).trans (hL.cntB b.1 hb1 b.2)
        intro v hv
        obtain ⟨hv', hf⟩ := Finset.mem_filter.1 hv
        obtain ⟨hvc, hv1, hl⟩ := Finset.mem_filter.1 hv'
        refine Finset.mem_filter.2 ⟨hvc, ?_⟩
        rcases hL.shape v hvc hv1 with ⟨i, hi, rfl⟩ | ⟨x, k, i, hx, hx1, hk, rfl⟩
        · rw [nlvl_indPos] at hl; omega
        · rw [niParent_niPos hx1] at hf
          exact ⟨i, by rw [← hf]⟩)
      rw [Finset.card_product, Finset.card_range] at h
      calc _ ≤ _ := h
        _ ≤ (atMostMax cl + 1) * (inds.length * (cl.length * (atMostMax cl + 1)) ^ ℓ *
              cl.length) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
        _ = _ := by rw [pow_succ]; ac_rfl

theorem LInv.nomC_le {H : List RIA} (hL : LInv cl inds H S) : nomC S ≤ nomBound cl inds := by
  set K := cl.length * (atMostMax cl + 1)
  have hsub : (S.created.filter fun v => v.length = 1) ⊆
      (Finset.range (nDepth cl + 1)).biUnion fun ℓ =>
        S.created.filter fun v => v.length = 1 ∧ nlvl v = ℓ := by
    intro v hv
    obtain ⟨hvc, hv1⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_biUnion.2 ⟨nlvl v, Finset.mem_range.2 (by have := hL.lvl v hvc hv1; omega),
      Finset.mem_filter.2 ⟨hvc, hv1, rfl⟩⟩
  unfold nomC nomBound
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have : ∀ ℓ ∈ Finset.range (nDepth cl + 1),
      (S.created.filter fun v => v.length = 1 ∧ nlvl v = ℓ).card ≤ inds.length * (K + 1) ^ nDepth cl := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    refine (hL.lvl_card ℓ).trans (Nat.mul_le_mul_left _ ?_)
    calc K ^ ℓ ≤ (K + 1) ^ ℓ := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (K + 1) ^ nDepth cl := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]

/-- **Every reachable state of the restricted search has at most
`nomBound cl inds + 1` created nominal positions.** -/
theorem rreach_nomC (hcl : NClosed T cl) (hI : NInv cl inds A (NS.init A inds)) {S : NS}
    (h : Relation.ReflTransGen (RNextC T cl) (NS.init A inds) S) :
    nomC S ≤ nomBound cl inds + 1 := by
  have hL0 := LInv.init (cl := cl) (inds := inds) (A := A) T.rias
  have hD0 := init_depthOK (cl := cl) inds A
  by_cases hnc : S.Clash T.rias
  · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨S1, h1, hn⟩
    · have := hL0.nomC_le; omega
    · obtain ⟨hnc1, Gs, hs, hm⟩ := hn
      have := (RReach.linv hcl hI hD0 hL0 h1 hnc1).2.2.nomC_le
      have := hs.nomC_le hm; omega
  · have := (RReach.linv hcl hI hD0 hL0 h hnc).2.2.nomC_le; omega

/-- **Termination of the restricted search** from the initial state of an
ABox. -/
theorem rnextC_acc_init (hcl : NClosed T cl) (hI : NInv cl inds A (NS.init A inds)) :
    Acc (fun S' S => RNextC T cl S S') (NS.init A inds) :=
  rnextC_acc_of_bound hcl hI (init_depthOK inds A) (fun _ h => rreach_nomC hcl hI h)

theorem Neq.symm' {a b : QNode} (h : S.Neq a b) : S.Neq b a := h.elim Or.inr Or.inl

end

end ContextCalculus.KoncludeHT
