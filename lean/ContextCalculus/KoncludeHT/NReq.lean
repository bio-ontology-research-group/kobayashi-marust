import ContextCalculus.KoncludeHT.NLoop

/-!
# The requirement invariant of the SHOIQ + Self search

A satisfied generating requirement (`Req`: `n` pairwise unequal counted
`R`-neighbours with the filler) and a satisfied NN requirement (`NReq`: `m`
pairwise unequal nominal `R`-neighbours with `C`) stay satisfied at every
node that survives a rule application, as long as the resulting state does
not clash (`NStep.req_keep`, `NStep.nreq_keep`).  Label rules, the
generating rule and the NN rule only extend the state (`NExt`); a merge of
`y` into `z` replaces `y` by `z` in the witness list: the edges of `y` are
moved to `z` (or become `Self` loops at the parent), and the inequalities
are redirected.  The one way to lose a requirement is a nominal merge of
two unequal nodes, which makes the target unequal to itself: a clash (the
run of `NLoop` uses exactly this).

The fired rules establish their requirement (`gen_req`, `nn_nreq`), so in a
clash-free run the generating rule fires at most once per node and
descriptor, and the NN rule at most once per nominal and `≤` descriptor.
-/

namespace ContextCalculus.KoncludeHT

open NS

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S : NS}

/-- `S'` extends `S` on the alive nodes of `S`. -/
structure NExt (S S' : NS) : Prop where
  alive : S.alive ⊆ S'.alive
  label : ∀ v ∈ S.alive, S.label v ⊆ S'.label v
  erole : ∀ v, S.erole v ⊆ S'.erole v
  lat : ∀ u v, S.lat u v ⊆ S'.lat u v
  neq : S.neq ⊆ S'.neq

namespace NExt

theorem refl (S : NS) : NExt S S := ⟨subset_rfl, fun _ _ => subset_rfl, fun _ => subset_rfl,
  fun _ _ => subset_rfl, subset_rfl⟩

theorem trans {S₁ S₂ S₃ : NS} (h₁ : NExt S₁ S₂) (h₂ : NExt S₂ S₃) : NExt S₁ S₃ :=
  ⟨h₁.alive.trans h₂.alive, fun v hv => (h₁.label v hv).trans (h₂.label v (h₁.alive hv)),
    fun v => (h₁.erole v).trans (h₂.erole v), fun u v => (h₁.lat u v).trans (h₂.lat u v),
    h₁.neq.trans h₂.neq⟩

theorem nbr {S S' : NS} (h : NExt S S') {H : List RIA} {x y : QNode} {r : Role}
    (hn : S.Nbr H x r y) : S'.Nbr H x r y := by
  obtain ⟨hx, hy, hc⟩ := hn
  refine ⟨h.alive hx, h.alive hy, ?_⟩
  rcases hc with ⟨k, rfl, r', hr', hs⟩ | ⟨k, rfl, r', hr', hs⟩ | ⟨r', hr', hs⟩ | ⟨rfl, r', hr', hs⟩
  · exact Or.inl ⟨k, rfl, r', h.erole _ hr', hs⟩
  · exact Or.inr (Or.inl ⟨k, rfl, r', h.erole _ hr', hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r', h.lat _ _ hr', hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', h.label _ hx hr', hs⟩))

theorem neqP {S S' : NS} (h : NExt S S') {a b : QNode} (hn : S.Neq a b) : S'.Neq a b :=
  hn.imp (fun h1 => h.neq h1) (fun h1 => h.neq h1)

theorem req {S S' : NS} (h : NExt S S') {H : List RIA} {x : QNode} {n : Nat} {r : Role} {f : XS}
    (hq : S.Req H x n r f) : S'.Req H x n r f := by
  obtain ⟨zs, hnd, hlen, hz, hpw⟩ := hq
  refine ⟨zs, hnd, hlen, fun z hz' => ?_, fun a ha b hb hab => h.neqP (hpw a ha b hb hab)⟩
  obtain ⟨⟨hn, hsh⟩, hf⟩ := hz z hz'
  exact ⟨⟨h.nbr hn, hsh⟩, h.label _ hn.2.1 hf⟩

theorem nreq {S S' : NS} (h : NExt S S') {H : List RIA} {x : QNode} {m : Nat} {r : Role}
    {c : XC} (hq : S.NReq H x m r c) : S'.NReq H x m r c := by
  obtain ⟨zs, hnd, hlen, hz, hpw⟩ := hq
  refine ⟨zs, hnd, hlen, fun z hz' => ?_, fun a ha b hb hab => h.neqP (hpw a ha b hb hab)⟩
  obtain ⟨hn, hf, hl⟩ := hz z hz'
  exact ⟨h.nbr hn, h.label _ hn.2.1 hf, hl⟩

theorem addLabel (S : NS) (x : QNode) (s : XS) : NExt S (S.addLabel x s) := by
  refine ⟨subset_rfl, fun v _ => ?_, fun _ => subset_rfl, fun _ _ => subset_rfl, subset_rfl⟩
  by_cases h : v = x
  · subst h; simp only [NS.addLabel, Function.update_self]; exact Finset.subset_insert _ _
  · simp only [NS.addLabel, Function.update_of_ne h]; exact subset_rfl

theorem addE (S : NS) (E : QNode → QNode → Finset Role) : NExt S (S.addE E) := by
  refine ⟨subset_rfl, fun _ _ => subset_rfl, fun v => ?_, fun u v => addE_lat_sub S E u v,
    subset_rfl⟩
  intro r hr; simp only [NS.addE, Finset.mem_union]; exact Or.inl (Or.inl hr)

theorem mk0 (S : NS) (fl : XS) {ps : List QNode} (hps : ∀ v ∈ ps, v ∉ S.alive) :
    NExt S (S.mk0 fl ps) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun _ => subset_rfl, fun _ _ => subset_rfl,
    fun p hp => ?_⟩
  · simp only [NS.mk0, Finset.mem_union]; exact Or.inl hv
  · have : v ∉ ps := fun h => hps v h hv
    simp only [NS.mk0, if_neg this]; exact subset_rfl
  · simp only [NS.mk0, Finset.mem_union]; exact Or.inl hp

theorem mkN (S : NS) (x : QNode) (r : Role) (fl : XS) {ps : List QNode}
    (hps : ∀ v ∈ ps, v ∉ S.alive) : NExt S (S.mkN x r fl ps) :=
  (mk0 S fl hps).trans (addE _ _)

end NExt

/-! ## Merges -/

theorem merge_erole_sup (S : NS) (y z v : QNode) : S.erole v ⊆ (S.merge y z).erole v := by
  intro r hr; simp only [NS.merge, NS.addE, NS.merge0, Finset.mem_union]; exact Or.inl (Or.inl hr)

theorem merge_lat_sup (S : NS) (y z u v : QNode) : S.lat u v ⊆ (S.merge y z).lat u v :=
  addE_lat_sub (S.merge0 y z) _ u v

theorem merge_label_sup (S : NS) (y z v : QNode) : S.label v ⊆ (S.merge y z).label v := by
  rw [merge_label]; split_ifs with h
  · subst h; intro s hs; simp [hs]
  · exact subset_rfl

/-- On the nodes that survive, a merge only adds neighbours. -/
theorem merge_nbr_keep {y z x w : QNode} {H : List RIA} {r : Role}
    (hx : x ∈ (S.merge y z).alive) (hw : w ∈ (S.merge y z).alive) (hn : S.Nbr H x r w) :
    (S.merge y z).Nbr H x r w := by
  obtain ⟨-, -, hc⟩ := hn
  refine ⟨hx, hw, ?_⟩
  rcases hc with ⟨k, rfl, r', hr', hs⟩ | ⟨k, rfl, r', hr', hs⟩ | ⟨r', hr', hs⟩ | ⟨rfl, r', hr', hs⟩
  · exact Or.inl ⟨k, rfl, r', merge_erole_sup S y z _ hr', hs⟩
  · exact Or.inr (Or.inl ⟨k, rfl, r', merge_erole_sup S y z _ hr', hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r', merge_lat_sup S y z _ _ hr', hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', merge_label_sup S y z _ hr', hs⟩))

/-- An edge filed by `addE` is a neighbour edge. -/
theorem addE_nbr {E : QNode → QNode → Finset Role} {H : List RIA} {u v : QNode} {r r' : Role}
    (hr : r' ∈ E u v) (hs : SubRole H r' r) (hu : u ∈ (S.addE E).alive)
    (hv : v ∈ (S.addE E).alive) : (S.addE E).Nbr H u r v := by
  refine ⟨hu, hv, ?_⟩
  by_cases ht : TreeRel u v
  · rcases ht with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · have hne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine Or.inl ⟨v.getLast hne, (List.dropLast_append_getLast hne).symm, r', ?_, hs⟩
      simp only [NS.addE, Finset.mem_union]; exact Or.inl (Or.inr hr)
    · have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine Or.inr (Or.inl ⟨u.getLast hne, (List.dropLast_append_getLast hne).symm,
        r'.inverse, ?_, by rwa [Role.inverse_inverse]⟩)
      simp only [NS.addE, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨r', hr, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨r', addE_E_sub ht hr, hs⟩))

/-- A neighbour `y` that is merged into `z` is replaced by `z`. -/
theorem merge_nbr_y (hI : NInv cl inds A S) {y z x : QNode} {H : List RIA} {r : Role}
    (hz : z ∈ S.alive) (hnp : ¬ y <+: z) (hx : x ∈ (S.merge y z).alive) (hn : S.Nbr H x r y) :
    (S.merge y z).Nbr H x r z := by
  have hz' : z ∈ (S.merge y z).alive := merge_alive.2 ⟨hz, hnp⟩
  obtain ⟨hxS, hxy⟩ := merge_alive.1 hx
  obtain ⟨-, -, hc⟩ := hn
  rcases hc with ⟨k, rfl, r', hr', hs⟩ | ⟨k, rfl, r', hr', hs⟩ | ⟨r', hr', hs⟩ | ⟨rfl, r', hr', hs⟩
  · have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hxS)
    have hlen : 2 ≤ (x ++ [k]).length := by
      have : x.length ≠ 0 := by simpa using hxn
      simp; omega
    by_cases hzx : z = x
    · subst hzx
      refine ⟨hx, hx, Or.inr (Or.inr (Or.inr ⟨rfl, r', ?_, Or.inl hs⟩))⟩
      rw [merge_label, if_pos rfl]
      simp only [Finset.mem_union]
      right
      simp only [NS.selfLoops, List.dropLast_concat, and_true]
      rw [if_pos hlen]
      exact Finset.mem_image.2 ⟨r', hr', rfl⟩
    · apply addE_nbr (r' := r') _ hs hx hz'
      simp only [NS.mergeE, Finset.mem_union]
      right
      rw [if_pos (by simp_all)]; exact hr'
  · exact absurd (List.prefix_append _ _) hxy
  · exact addE_nbr (mergeE_mem2 hr') hs hx hz'
  · exact absurd List.prefix_rfl hxy

theorem merge_neq {y z a b : QNode} (h : S.Neq a b) :
    (S.merge y z).Neq (redirect y z a) (redirect y z b) := by
  rcases h with h | h
  · left; simp only [NS.merge, NS.addE, NS.merge0, Finset.mem_image]; exact ⟨_, h, rfl⟩
  · right; simp only [NS.merge, NS.addE, NS.merge0, Finset.mem_image]; exact ⟨_, h, rfl⟩

theorem redirect_inj_on {y z : QNode} {zs : List QNode} (hyz : y ≠ z)
    (hpw : ∀ a ∈ zs, ∀ b ∈ zs, a ≠ b → S.Neq a b) (hneq : ¬ S.Neq y z) :
    ∀ a ∈ zs, ∀ b ∈ zs, redirect y z a = redirect y z b → a = b := by
  intro a ha b hb hab
  unfold redirect at hab
  split_ifs at hab with h1 h2 h2
  · rw [h1, h2]
  · subst h1; subst hab; exact absurd (hpw _ ha _ hb hyz) hneq
  · subst h2; subst hab; exact absurd (NS.neq_symm (hpw _ ha _ hb (Ne.symm hyz))) hneq
  · exact hab

/-- A merge without an inequality between the merged nodes keeps every
generating requirement of a surviving node. -/
theorem merge_req (hI : NInv cl inds A S) {y z : QNode} (hy : y ∈ S.alive) (hz : z ∈ S.alive)
    (hyz : y ≠ z) (hnp : ¬ y <+: z) (h1 : y.length = 1 → z.length = 1)
    (h2 : 2 ≤ y.length → z.length = 1 ∨ z = y.dropLast ∨ TreeRel y.dropLast z)
    (hneq : ¬ S.Neq y z) {H : List RIA} {x : QNode} {n : Nat} {r : Role} {f : XS}
    (hx : x ∈ (S.merge y z).alive) (hq : S.Req H x n r f) : (S.merge y z).Req H x n r f := by
  obtain ⟨zs, hnd, hlen, hzs, hpw⟩ := hq
  obtain ⟨hxS, hxy⟩ := merge_alive.1 hx
  have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
  refine ⟨zs.map (redirect y z), hnd.map_on (redirect_inj_on hyz hpw hneq), by simp [hlen],
    ?_, ?_⟩
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨⟨hn, hsh⟩, hf⟩ := hzs w hw
    by_cases hwy : w = y
    · subst hwy
      rw [show redirect w z w = z from if_pos rfl]
      refine ⟨⟨merge_nbr_y hI hz hnp hx hn, fun hx1 => ?_⟩, by rw [merge_label, if_pos rfl]; simp [hf]⟩
      rcases hsh hx1 with hl | hd
      · exact Or.inl (h1 hl)
      · have hl : w.length = 2 := by
          have := (List.length_dropLast : w.dropLast.length = w.length - 1); rw [hd, hx1] at this
          have : w.length ≠ 0 := by simpa using hyn
          omega
        rcases h2 (by omega) with h | h | h
        · exact Or.inl h
        · left; rw [h, hd]; exact hx1
        · rw [hd] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inr h.symm
          · omega
    · simp only [redirect, if_neg hwy]
      have hwS := hn.2.1
      have hnw : ¬ y <+: w := by
        intro hp
        obtain ⟨-, -, hc⟩ := hn
        rcases hc with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨r', hr', -⟩ | ⟨rfl, -⟩
        · rcases List.prefix_concat_iff.1 hp with h | h
          · exact hwy h.symm
          · exact hxy h
        · exact hxy (hp.trans (List.prefix_append _ _))
        · obtain ⟨hsh', htr⟩ := hI.latShape x hxS w hwS r' hr'
          rcases hsh' with hl | hl
          · rcases hsh hl with hl' | hd
            · exact hwy (prefix_short hyn hl' hp).symm
            · apply htr
              left
              refine ⟨?_, hd.symm⟩
              have := (List.length_dropLast : w.dropLast.length = w.length - 1); rw [hd, hl] at this; omega
          · exact hwy (prefix_short hyn hl hp).symm
        · exact hxy hp
      have hw' : w ∈ (S.merge y z).alive := merge_alive.2 ⟨hwS, hnw⟩
      exact ⟨⟨merge_nbr_keep hx hw' hn, hsh⟩, merge_label_sup S y z w hf⟩
  · intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact merge_neq (hpw a ha b hb fun h => hab (h ▸ rfl))

/-- The same for NN requirements. -/
theorem merge_nreq (hI : NInv cl inds A S) {y z : QNode} (hy : y ∈ S.alive) (hz : z ∈ S.alive)
    (hyz : y ≠ z) (hnp : ¬ y <+: z) (h1 : y.length = 1 → z.length = 1)
    (hneq : ¬ S.Neq y z) {H : List RIA} {x : QNode} {m : Nat} {r : Role} {c : XC}
    (hx : x ∈ (S.merge y z).alive) (hq : S.NReq H x m r c) : (S.merge y z).NReq H x m r c := by
  obtain ⟨zs, hnd, hlen, hzs, hpw⟩ := hq
  have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
  refine ⟨zs.map (redirect y z), hnd.map_on (redirect_inj_on hyz hpw hneq), by simp [hlen],
    ?_, ?_⟩
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨hn, hf, hl⟩ := hzs w hw
    by_cases hwy : w = y
    · subst hwy
      rw [show redirect w z w = z from if_pos rfl]
      refine ⟨merge_nbr_y hI hz hnp hx hn, ?_, h1 hl⟩
      rw [merge_label, if_pos rfl]; simp [hf]
    · simp only [redirect, if_neg hwy]
      have hw' : w ∈ (S.merge y z).alive :=
        merge_alive.2 ⟨hn.2.1, fun hp => hwy (prefix_short hyn hl hp).symm⟩
      exact ⟨merge_nbr_keep hx hw' hn, merge_label_sup S y z w hf, hl⟩
  · intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact merge_neq (hpw a ha b hb fun h => hab (h ▸ rfl))

/-- Merging two unequal nodes makes the target unequal to itself. -/
theorem merge_neq_clash {H : List RIA} {y z : QNode} (hz : z ∈ (S.merge y z).alive)
    (hyz : y ≠ z) (h : S.Neq y z) : (S.merge y z).Clash H := by
  have := merge_neq (y := y) (z := z) h
  rw [show redirect y z y = z from if_pos rfl,
    show redirect y z z = z from if_neg (Ne.symm hyz)] at this
  exact ⟨z, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (this.elim id id)))))⟩

/-! ## Every rule -/

/-- The merges of the search: the `≤` rule's merges and the nominal rule. -/
theorem NStep.merge_cases (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    {S' : NS} (hS' : S' ∈ Gs) :
    NExt S S' ∨ ∃ y z, S' = S.merge y z ∧ y ∈ S.alive ∧ z ∈ S.alive ∧ y ≠ z ∧ ¬ y <+: z ∧
      (y.length = 1 → z.length = 1) ∧
      (2 ≤ y.length → z.length = 1 ∨ z = y.dropLast ∨ TreeRel y.dropLast z) ∧
      (S.Neq y z → ¬ S'.Clash T.rias → False) := by
  cases h with
  | not => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | and => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | and₂ => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | or =>
      simp at hS'; rcases hS' with rfl | rfl <;> exact Or.inl (NExt.addLabel _ _ _)
  | all => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | allTrans => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | rule => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | domain => simp at hS'; subst hS'; exact Or.inl (NExt.addLabel _ _ _)
  | choose =>
      simp at hS'; rcases hS' with rfl | rfl <;> exact Or.inl (NExt.addLabel _ _ _)
  | gen g _ _ _ _ _ hfresh =>
      simp at hS'; subst hS'
      exact Or.inl (NExt.mkN _ _ _ _ fun v hv ha => hfresh v hv (hI.aliveC ha))
  | nn g _ _ _ _ _ _ _ _ _ hfresh =>
      obtain ⟨m, _, hmn, rfl⟩ := mem_nnAlts.1 hS'
      exact Or.inl ((NExt.mkN _ _ _ _ fun v hv ha =>
        hfresh v (nnPos_mono hmn hv) (hI.aliveC ha)).trans (NExt.addLabel _ _ _))
  | merge _ _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, hyz, hneq, hcan, rfl⟩ := honly S' hS'
      obtain ⟨h1, h2, h3⟩ := canMerge_ok hyz hcan
      exact Or.inr ⟨y, z, rfl, (hall y hy).1.2.1, (hall z hz).1.2.1, hyz, h1, h2, h3,
        fun h _ => hneq h⟩
  | @nom x i hx _ _ hi hne =>
      simp at hS'; subst hS'
      have hii : i ∈ inds := by
        by_contra h; rw [hI.indN i h] at hi; exact hI.nilA hi
      have hl := (hI.indA i hii).2.1
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hnp : ¬ x <+: S.ind i := fun hp => hne (prefix_short hxn hl hp)
      exact Or.inr ⟨x, S.ind i, rfl, hx, hi, hne, hnp, fun _ => hl, fun _ => Or.inl hl,
        fun h hnc => hnc (merge_neq_clash (merge_alive.2 ⟨hi, hnp⟩) hne h)⟩

/-- **Requirement invariant (generating rules).**  A satisfied generating
requirement of a node stays satisfied through every rule application after
which the node is alive and the state does not clash. -/
theorem NStep.req_keep (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    {S' : NS} (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) {x : QNode} (hx : x ∈ S'.alive)
    {H : List RIA} {n : Nat} {r : Role} {f : XS} (hq : S.Req H x n r f) :
    S'.Req H x n r f := by
  rcases h.merge_cases hI hS' with he | ⟨y, z, rfl, hy, hz, hyz, hnp, h1, h2, hcl⟩
  · exact he.req hq
  · exact merge_req hI hy hz hyz hnp h1 h2 (fun hn => hcl hn hnc) hx hq

/-- **Requirement invariant (NN rule).** -/
theorem NStep.nreq_keep (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    {S' : NS} (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) {x : QNode} (hx : x ∈ S'.alive)
    {H : List RIA} {m : Nat} {r : Role} {c : XC} (hq : S.NReq H x m r c) :
    S'.NReq H x m r c := by
  rcases h.merge_cases hI hS' with he | ⟨y, z, rfl, hy, hz, hyz, hnp, h1, -, hcl⟩
  · exact he.nreq hq
  · exact merge_nreq hI hy hz hyz hnp h1 (fun hn => hcl hn hnc) hx hq

/-- Labels of surviving nodes only grow. -/
theorem NStep.label_keep (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    {S' : NS} (hS' : S' ∈ Gs) {x : QNode} (hx : x ∈ S.alive) : S.label x ⊆ S'.label x := by
  rcases h.merge_cases hI hS' with he | ⟨y, z, rfl, -⟩
  · exact he.label x hx
  · exact merge_label_sup S y z x

/-! ## The fired rules establish their requirements -/

theorem genPosG_nodup (x : QNode) (k g n : Nat) : (genPosG x k g n).Nodup := by
  unfold genPosG
  refine (List.nodup_range).map_on ?_
  intro i _ j _ h
  have := List.append_cancel_left h
  simp only [List.cons.injEq, and_true] at this
  exact (Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 this).2).2

theorem nnPos_nodup (x : QNode) (k g m : Nat) : (nnPos x k g m).Nodup := by
  unfold nnPos
  refine (List.nodup_range).map_on ?_
  intro i _ j _ h
  simp only [List.cons.injEq, and_true] at h
  exact (Nat.pair_eq_pair.1 h).2

theorem mkN_alive {x v : QNode} {r : Role} {fl : XS} {ps : List QNode} :
    v ∈ (S.mkN x r fl ps).alive ↔ v ∈ S.alive ∨ v ∈ ps := by
  simp [NS.mkN, NS.addE, NS.mk0]

theorem mkN_label {x v : QNode} {r : Role} {fl : XS} {ps : List QNode} (hv : v ∈ ps) :
    (S.mkN x r fl ps).label v = {fl} := by
  simp [NS.mkN, NS.addE, NS.mk0, hv]

theorem mkN_neq {x a b : QNode} {r : Role} {fl : XS} {ps : List QNode} (ha : a ∈ ps)
    (hb : b ∈ ps) (hab : a ≠ b) : (S.mkN x r fl ps).Neq a b := by
  left; simp [NS.mkN, NS.addE, NS.mk0, ha, hb, hab]

/-- After the generating rule fires at `x`, its requirement holds. -/
theorem gen_req {x : QNode} (hx : x ∈ S.alive) {H : List RIA} {k g n : Nat} {r : Role}
    {f : XS} (hfresh : ∀ v ∈ genPosG x k g n, v ∉ S.alive) :
    (S.mkN x r f (genPosG x k g n)).Req H x n r f := by
  refine ⟨genPosG x k g n, genPosG_nodup _ _ _ _, genPosG_length _ _ _ _, fun p hp => ?_,
    fun a ha b hb hab => mkN_neq ha hb hab⟩
  obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp
  have hxN : x ∉ genPosG x k g n := fun h => hfresh x h hx
  refine ⟨⟨⟨mkN_alive.2 (Or.inl hx), mkN_alive.2 (Or.inr hp),
    Or.inl ⟨_, rfl, r, ?_, SubRole.refl r⟩⟩, fun _ => Or.inr (by simp)⟩, by rw [mkN_label hp]; simp⟩
  simp only [NS.mkN, NS.addE, Finset.mem_union]
  left; right
  simp [NS.newE, hp]

/-- After the NN rule fires at the nominal `x` with `m`, the NN
requirement holds and `≤m R.C` is in the label of `x`. -/
theorem nn_nreq {x : QNode} (hx : x ∈ S.alive) (hl : x.length = 1) {H : List RIA}
    {k g m : Nat} {r : Role} {c : XC} (hfresh : ∀ v ∈ nnPos x k g m, v ∉ S.alive) :
    let S' := (S.mkN x r ⟨c, false⟩ (nnPos x k g m)).addLabel x ⟨.atMost m r c, false⟩
    S'.NReq H x m r c ∧ (⟨.atMost m r c, false⟩ : XS) ∈ S'.label x := by
  intro S'
  refine ⟨(NExt.addLabel _ _ _).nreq ?_, by simp [S', NS.addLabel]⟩
  refine ⟨nnPos x k g m, nnPos_nodup _ _ _ _, nnPos_length _ _ _ _, fun p hp => ?_,
    fun a ha b hb hab => mkN_neq ha hb hab⟩
  have hpl := nnPos_shape hp
  have htr : ¬ TreeRel x p := by unfold TreeRel; omega
  refine ⟨⟨mkN_alive.2 (Or.inl hx), mkN_alive.2 (Or.inr hp),
    Or.inr (Or.inr (Or.inl ⟨r, ?_, SubRole.refl r⟩))⟩, by rw [mkN_label hp]; simp, hpl⟩
  apply addE_E_sub htr
  simp [NS.newE, hp]

end ContextCalculus.KoncludeHT

namespace ContextCalculus.KoncludeHT

open NS

variable {cl : List XS} {inds : List Nat} {A : XABox} {S : NS}

/-! ## The NN requirement moves with a merged nominal -/

/-- When a nominal `y` is merged into `z` (unequal-free), its NN requirement
holds at `z`. -/
theorem merge_nreq_target (hI : NInv cl inds A S) {y z : QNode} (hy : y ∈ S.alive)
    (hz : z ∈ S.alive) (hyz : y ≠ z) (hnp : ¬ y <+: z) (hyl : y.length = 1)
    (hzl : z.length = 1) (hneq : ¬ S.Neq y z) {H : List RIA} {m : Nat} {r : Role} {c : XC}
    (hq : S.NReq H y m r c) : (S.merge y z).NReq H z m r c := by
  obtain ⟨zs, hnd, hlen, hzs, hpw⟩ := hq
  have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
  have hz' : z ∈ (S.merge y z).alive := merge_alive.2 ⟨hz, hnp⟩
  have hlz : ∀ {s : XS}, s ∈ S.label y → s ∈ (S.merge y z).label z := by
    intro s hs; rw [merge_label, if_pos rfl]; simp [hs]
  refine ⟨zs.map (redirect y z), hnd.map_on (redirect_inj_on hyz hpw hneq), by simp [hlen],
    ?_, ?_⟩
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨hn, hf, hl⟩ := hzs w hw
    have hwS := hn.2.1
    -- the image of `w` is alive, nominal and carries `c`
    have hw'' : redirect y z w ∈ (S.merge y z).alive ∧ (redirect y z w).length = 1 ∧
        (⟨c, false⟩ : XS) ∈ (S.merge y z).label (redirect y z w) := by
      by_cases hwy : w = y
      · subst hwy; rw [show redirect w z w = z from if_pos rfl]; exact ⟨hz', hzl, hlz hf⟩
      · rw [show redirect y z w = w from if_neg hwy]
        exact ⟨merge_alive.2 ⟨hwS, fun hp => hwy (prefix_short hyn hl hp).symm⟩, hl,
          merge_label_sup S y z w hf⟩
    refine ⟨?_, hw''.2.2, hw''.2.1⟩
    obtain ⟨-, -, hc⟩ := hn
    rcases hc with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨r', hr', hs⟩ | ⟨rfl, r', hr', hs⟩
    · simp only [List.length_append, List.length_singleton] at hl; omega
    · simp at hyl; subst hyl; exact absurd hwS hI.nilA
    · by_cases hwy : w = y
      · subst hwy
        rw [show redirect w z w = z from if_pos rfl]
        exact addE_nbr (mergeE_mem3 hr') hs hz' hz'
      · rw [show redirect y z w = w from if_neg hwy]
        rw [show redirect y z w = w from if_neg hwy] at hw''
        exact addE_nbr (mergeE_mem1 hr') hs hz' hw''.1
    · rw [show redirect w z w = z from if_pos rfl]
      exact ⟨hz', hz', Or.inr (Or.inr (Or.inr ⟨rfl, r', hlz hr', hs⟩))⟩
  · intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact merge_neq (hpw a ha b hb fun h => hab (h ▸ rfl))

/-- **The NN requirement of a nominal survives every step into a clash-free
state**, at the nominal itself or, if it was merged, at its merge target,
together with its `≤m R.C`. -/
theorem NStep.nreq_moves {T : XTerm} (hI : NInv cl inds A S) {Gs : List NS}
    (h : NStep T cl S Gs) {S' : NS} (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) {x : QNode}
    (hx : x ∈ S.alive) (hxl : x.length = 1) {H : List RIA} {m : Nat} {r : Role} {c : XC}
    (hq : S.NReq H x m r c) (hm : (⟨.atMost m r c, false⟩ : XS) ∈ S.label x) :
    ∃ x' ∈ S'.alive, x'.length = 1 ∧ S'.NReq H x' m r c ∧
      (⟨.atMost m r c, false⟩ : XS) ∈ S'.label x' := by
  rcases h.merge_cases hI hS' with he | ⟨y, z, rfl, hy, hz, hyz, hnp, h1, -, hcl⟩
  · exact ⟨x, he.alive hx, hxl, he.nreq hq, he.label x hx hm⟩
  · have hneq : ¬ S.Neq y z := fun hn => hcl hn hnc
    by_cases hxa : x ∈ (S.merge y z).alive
    · exact ⟨x, hxa, hxl, merge_nreq hI hy hz hyz hnp h1 hneq hxa hq,
        merge_label_sup S y z x hm⟩
    · have hyx : y <+: x := by
        by_contra hp; exact hxa (merge_alive.2 ⟨hx, hp⟩)
      have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
      have hxy := prefix_short hyn hxl hyx
      subst hxy
      refine ⟨z, merge_alive.2 ⟨hz, hnp⟩, h1 hxl,
        merge_nreq_target hI hy hz hyz hnp hxl (h1 hxl) hneq hq, ?_⟩
      rw [merge_label, if_pos rfl]; simp [hm]

end ContextCalculus.KoncludeHT
