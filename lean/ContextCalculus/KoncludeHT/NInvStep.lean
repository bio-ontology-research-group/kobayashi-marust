import ContextCalculus.KoncludeHT.NDecide
import ContextCalculus.KoncludeHT.QTerm

/-!
# SHOIQ + Self: the state invariant holds in every reachable state

`NInv.init` and `NStep.ninv`: the initial state of an ABox satisfies
`NInv`, and every rule application keeps it, given the closure conditions
`NClosed` (the SHIQ conditions `XClosed`, the `≤m` concepts of the NN rule,
and the `Self` concepts of every role a rule can put on an edge).
-/

namespace ContextCalculus.KoncludeHT

open NS

structure NClosed (T : XTerm) (cl : List XS) : Prop extends XClosed T cl where
  nn : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → ∀ m, 1 ≤ m → m ≤ n →
    (⟨.atMost m r c, false⟩ : XS) ∈ cl
  selfGen : ∀ s ∈ cl, ∀ n r f, s.genPart = some (n, r, f) → SelfOK cl r
  selfAtMost : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → SelfOK cl r

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S : NS}

/-! ## Edges added through `addE` -/

theorem treeRel_symm {u v : QNode} : TreeRel u v ↔ TreeRel v u := by
  unfold TreeRel; tauto

theorem addE_lat_sub (S : NS) (E : QNode → QNode → Finset Role) (u v : QNode) :
    S.lat u v ⊆ (S.addE E).lat u v := by
  intro r hr; simp only [NS.addE]; split_ifs
  · exact hr
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)

theorem addE_E_sub {E : QNode → QNode → Finset Role} {u v : QNode} (h : ¬ TreeRel u v) :
    E u v ⊆ (S.addE E).lat u v := by
  intro r hr; simp only [NS.addE, if_neg h]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)

theorem addE_lat_cases {E : QNode → QNode → Finset Role} {u v : QNode} {r : Role}
    (hr : r ∈ (S.addE E).lat u v) :
    r ∈ S.lat u v ∨ (¬ TreeRel u v ∧ (r ∈ E u v ∨ r.inverse ∈ E v u)) := by
  simp only [NS.addE] at hr
  split_ifs at hr with h
  · exact Or.inl hr
  · simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with (hr | hr) | ⟨r', hr', rfl⟩
    · exact Or.inl hr
    · exact Or.inr ⟨h, Or.inl hr⟩
    · exact Or.inr ⟨h, Or.inr (by rw [Role.inverse_inverse]; exact hr')⟩

theorem addE_erole_cases {E : QNode → QNode → Finset Role} {v : QNode} {r : Role}
    (hr : r ∈ (S.addE E).erole v) :
    r ∈ S.erole v ∨ r ∈ E v.dropLast v ∨ r.inverse ∈ E v v.dropLast := by
  simp only [NS.addE, Finset.mem_union, Finset.mem_image] at hr
  rcases hr with (hr | hr) | ⟨r', hr', rfl⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (by rw [Role.inverse_inverse]; exact hr'))

theorem addE_latSym {E : QNode → QNode → Finset Role}
    (h : ∀ u v, ∀ r ∈ S.lat u v, r.inverse ∈ S.lat v u) :
    ∀ u v, ∀ r ∈ (S.addE E).lat u v, r.inverse ∈ (S.addE E).lat v u := by
  intro u v r hr
  rcases addE_lat_cases hr with hr | ⟨ht, hr | hr⟩
  · exact addE_lat_sub _ _ _ _ (h u v r hr)
  · have ht' : ¬ TreeRel v u := fun h' => ht (treeRel_symm.1 h')
    simp only [NS.addE, if_neg ht']
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
  · have ht' : ¬ TreeRel v u := fun h' => ht (treeRel_symm.1 h')
    simp only [NS.addE, if_neg ht']
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)

theorem selfOK_of_cases {E : QNode → QNode → Finset Role} {P : Role → Prop}
    (hP : ∀ r, P r → P r.inverse) (hE : ∀ u v, ∀ r ∈ E u v, P r)
    (hl : ∀ u v, ∀ r ∈ S.lat u v, P r) (he : ∀ v, ∀ r ∈ S.erole v, P r) :
    (∀ u v, ∀ r ∈ (S.addE E).lat u v, P r) ∧ (∀ v, ∀ r ∈ (S.addE E).erole v, P r) := by
  constructor
  · intro u v r hr
    rcases addE_lat_cases hr with hr | ⟨_, hr | hr⟩
    · exact hl u v r hr
    · exact hE u v r hr
    · have := hP _ (hE v u _ hr); rwa [Role.inverse_inverse] at this
  · intro v r hr
    rcases addE_erole_cases hr with hr | hr | hr
    · exact he v r hr
    · exact hE _ _ r hr
    · have := hP _ (hE _ _ _ hr); rwa [Role.inverse_inverse] at this

/-! ## Label additions -/

theorem NInv.addLabel (hI : NInv cl inds A S) {x : QNode} (hx : x ∈ S.alive) {s : XS}
    (hs : s ∈ cl) : NInv cl inds A (S.addLabel x s) := by
  have hsub : ∀ v, S.label v ⊆ (S.addLabel x s).label v := by
    intro v
    by_cases h : v = x
    · subst h; simp only [NS.addLabel, Function.update_self]; exact Finset.subset_insert _ _
    · simp only [NS.addLabel, Function.update_of_ne h]; exact Finset.Subset.refl _
  exact
    { toInv0 := hI.toInv0.addLabel (hI.aliveC hx) s
      nilA := hI.nilA
      tree := hI.tree
      latShape := hI.latShape
      latSym := hI.latSym
      indA := fun i hi => ⟨(hI.indA i hi).1, (hI.indA i hi).2.1, hsub _ (hI.indA i hi).2.2⟩
      indN := hI.indN
      labels := by
        intro v hv t ht
        by_cases h : v = x
        · subst h
          simp only [NS.addLabel, Function.update_self, Finset.mem_insert] at ht
          rcases ht with rfl | ht
          · exact hs
          · exact hI.labels v hv t ht
        · simp only [NS.addLabel, Function.update_of_ne h] at ht; exact hI.labels v hv t ht
      types := fun p hp hi => hsub _ (hI.types p hp hi)
      roles := hI.roles
      diff := hI.diff
      eroleR := hI.eroleR
      latR := hI.latR }

/-! ## New nodes -/

theorem NInv.mkN (hI : NInv cl inds A S) {x : QNode} (hx : x ∈ S.alive) {r : Role} {fl : XS}
    {ps : List QNode} (hfresh : ∀ v ∈ ps, v ∉ S.created) (hfl : fl ∈ cl) (hr : SelfOK cl r)
    (hps : ∀ v ∈ ps, (2 ≤ v.length ∧ v.dropLast = x) ∨ v.length = 1) :
    NInv cl inds A (S.mkN x r fl ps) := by
  classical
  have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
  have hpn : ∀ v ∈ ps, v ≠ [] := by
    intro v hv h; subst h; rcases hps _ hv with h | h <;> simp at h
  have hold : ∀ v, v ∈ (S.mkN x r fl ps).alive → v ∈ S.created → v ∈ S.alive := by
    intro v hv hc
    simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset] at hv
    exact hv.resolve_right (fun h => hfresh v h hc)
  have hlab : ∀ v, v ∉ ps → (S.mkN x r fl ps).label v = S.label v := by
    intro v hv; simp [NS.mkN, NS.addE, NS.mk0, hv]
  have hcr : ∀ v, v ∈ S.created → v ∉ ps := fun v hv h => hfresh v h hv
  have hlat0 : ∀ u v, (S.mk0 fl ps).lat u v = S.lat u v := fun _ _ => rfl
  have hE : ∀ u v, ∀ t ∈ NS.newE x r ps u v, u = x ∧ v ∈ ps ∧ t = r := by
    intro u v t ht
    simp only [NS.newE] at ht
    split_ifs at ht with h
    · exact ⟨h.1, h.2, Finset.mem_singleton.1 ht⟩
    · simp at ht
  have hshapeE : ∀ u v, ∀ t ∈ NS.newE x r ps u v, ¬ TreeRel u v → u.length = 1 ∨ v.length = 1 := by
    intro u v t ht htr
    obtain ⟨rfl, hv, -⟩ := hE u v t ht
    rcases hps v hv with h | h
    · exact absurd (Or.inl ⟨h.1, h.2.symm⟩) htr
    · exact Or.inr h
  obtain ⟨hlR, heR⟩ := selfOK_of_cases (S := S.mk0 fl ps) (E := NS.newE x r ps)
    (fun _ h => h.inv) (fun u v t ht => (hE u v t ht).2.2 ▸ hr) hI.latR hI.eroleR
  exact
    { toInv0 := hI.toInv0.mkN (hI.aliveC hx) r fl (by
        intro v hv q k hq hq'
        rcases hps v hv with h | h
        · rw [hq] at h; simp at h; rw [h.2]; exact hI.aliveC hx
        · rw [hq] at h; simp at h; exact absurd h hq')
      nilA := by
        simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hI.nilA, fun h => hpn _ h rfl⟩
      tree := by
        intro q k hv hq
        simp only [NS.mkN, NS.addE, NS.mk0, Finset.mem_union, List.mem_toFinset] at hv ⊢
        rcases hv with hv | hv
        · exact Or.inl (hI.tree q k hv hq)
        · rcases hps _ hv with h | h
          · simp at h; rw [h.2]; exact Or.inl hx
          · simp at h; exact absurd h hq
      latShape := by
        intro u hu v hv t ht
        rcases addE_lat_cases ht with ht | ⟨htr, ht | ht⟩
        · rw [hlat0] at ht
          obtain ⟨hu', hv'⟩ := hI.latC u v t ht
          exact hI.latShape u (hold u hu hu') v (hold v hv hv') t ht
        · exact ⟨hshapeE u v t ht htr, htr⟩
        · exact ⟨(hshapeE v u _ ht (fun h => htr (treeRel_symm.1 h))).symm, htr⟩
      latSym := addE_latSym (S := S.mk0 fl ps) (fun u v t ht => hI.latSym u v t ht)
      indA := by
        intro i hi
        obtain ⟨h1, h2, h3⟩ := hI.indA i hi
        refine ⟨?_, h2, ?_⟩
        · simp only [NS.mkN, NS.addE, NS.mk0]; exact Finset.mem_union_left _ h1
        · show _ ∈ (S.mkN x r fl ps).label (S.ind i)
          rw [hlab _ (hcr _ (hI.aliveC h1))]; exact h3
      indN := hI.indN
      labels := by
        intro v hv t ht
        by_cases hvp : v ∈ ps
        · simp only [NS.mkN, NS.addE, NS.mk0, if_pos hvp, Finset.mem_singleton] at ht
          rw [ht]; exact hfl
        · rw [hlab v hvp] at ht
          have hc : v ∈ S.created := by
            by_contra hc; rw [hI.emptyL v hc] at ht; simp at ht
          exact hI.labels v (hold v hv hc) t ht
      types := by
        intro p hp hi
        show _ ∈ (S.mkN x r fl ps).label (S.ind p.1)
        rw [hlab _ (hcr _ (hI.aliveC (hI.indA _ hi).1))]; exact hI.types p hp hi
      roles := fun p hp h1 h2 => addE_lat_sub _ _ _ _ (hI.roles p hp h1 h2)
      diff := fun p hp h1 h2 => by
        simp only [NS.mkN, NS.addE, NS.mk0]; exact Finset.mem_union_left _ (hI.diff p hp h1 h2)
      eroleR := heR
      latR := hlR }

/-! ## Merges -/

theorem mergeE_cases {y z u v : QNode} {t : Role} (ht : t ∈ S.mergeE y z u v) :
    (u = z ∧ t ∈ S.lat y v) ∨ (v = z ∧ t ∈ S.lat u y) ∨ (u = z ∧ v = z ∧ t ∈ S.lat y y) ∨
      (2 ≤ y.length ∧ u = y.dropLast ∧ v = z ∧ z ≠ y.dropLast ∧ t ∈ S.erole y) := by
  simp only [NS.mergeE, Finset.mem_union] at ht
  rcases ht with ((h | h) | h) | h
  · split_ifs at h with hc
    · exact Or.inl ⟨hc, h⟩
    · simp at h
  · split_ifs at h with hc
    · exact Or.inr (Or.inl ⟨hc, h⟩)
    · simp at h
  · split_ifs at h with hc
    · exact Or.inr (Or.inr (Or.inl ⟨hc.1, hc.2, h⟩))
    · simp at h
  · split_ifs at h with hc
    · exact Or.inr (Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩))
    · simp at h

theorem mergeE_mem1 {y z v : QNode} {t : Role} (h : t ∈ S.lat y v) : t ∈ S.mergeE y z z v := by
  simp only [NS.mergeE, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl h))

theorem mergeE_mem2 {y z u : QNode} {t : Role} (h : t ∈ S.lat u y) : t ∈ S.mergeE y z u z := by
  simp only [NS.mergeE, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h))

theorem mergeE_mem3 {y z : QNode} {t : Role} (h : t ∈ S.lat y y) : t ∈ S.mergeE y z z z := by
  simp only [NS.mergeE, Finset.mem_union]; exact Or.inl (Or.inr (by simp [h]))

theorem merge_alive {y z v : QNode} : v ∈ (S.merge y z).alive ↔ v ∈ S.alive ∧ ¬ y <+: v := by
  simp [NS.merge, NS.addE, NS.merge0]

theorem merge_label {y z v : QNode} : (S.merge y z).label v =
    if v = z then S.label z ∪ S.label y ∪ S.selfLoops y z else S.label v := by
  simp only [NS.merge, NS.addE, NS.merge0]
  split_ifs with h
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem prefix_short {y v : QNode} (hy : y ≠ []) (hv : v.length = 1) (h : y <+: v) : y = v := by
  apply h.eq_of_length
  have := h.length_le
  have : y.length ≠ 0 := by simpa using hy
  omega

theorem NInv.merge (hI : NInv cl inds A S) {y z : QNode} (hy : y ∈ S.alive) (hz : z ∈ S.alive)
    (hyz : ¬ y <+: z) (hok1 : y.length = 1 → z.length = 1)
    (hok2 : 2 ≤ y.length → z.length = 1 ∨ z = y.dropLast ∨ TreeRel y.dropLast z) :
    NInv cl inds A (S.merge y z) := by
  classical
  have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
  have hsub : ∀ v, S.label v ⊆ (S.merge y z).label v := by
    intro v t ht; rw [merge_label]; split_ifs with h
    · subst h; exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
    · exact ht
  have hsubz : S.label y ⊆ (S.merge y z).label z := by
    intro t ht; rw [merge_label, if_pos rfl]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)
  have hind : ∀ i, (S.merge y z).ind i = redirect y z (S.ind i) := fun _ => rfl
  have hlabind : ∀ i, S.label (S.ind i) ⊆ (S.merge y z).label ((S.merge y z).ind i) := by
    intro i
    rw [hind]; unfold redirect
    split_ifs with h
    · rw [h]; exact hsubz
    · exact hsub _
  have hza : z ∈ (S.merge y z).alive := merge_alive.2 ⟨hz, hyz⟩
  have hlat0 : ∀ u v, (S.merge0 y z).lat u v = S.lat u v := fun _ _ => rfl
  have hshapeE : ∀ u ∈ (S.merge y z).alive, ∀ v ∈ (S.merge y z).alive, ∀ t ∈ S.mergeE y z u v,
      ¬ TreeRel u v → u.length = 1 ∨ v.length = 1 := by
    intro u hu v hv t ht htr
    have hu' := (merge_alive.1 hu).1
    have hv' := (merge_alive.1 hv).1
    rcases mergeE_cases ht with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨hl, rfl, rfl, hne, _⟩
    · rcases (hI.latShape y hy v hv' t h).1 with h1 | h1
      · exact Or.inl (hok1 h1)
      · exact Or.inr h1
    · rcases (hI.latShape u hu' y hy t h).1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hok1 h1)
    · rcases (hI.latShape y hy y hy t h).1 with h1 | h1 <;> exact Or.inl (hok1 h1)
    · rcases hok2 hl with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd h1 hne
      · exact absurd h1 htr
  obtain ⟨hlR, heR⟩ := selfOK_of_cases (S := S.merge0 y z) (E := S.mergeE y z)
    (fun _ h => h.inv) (by
      intro u v t ht
      rcases mergeE_cases ht with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
      · exact hI.latR _ _ t h
      · exact hI.latR _ _ t h
      · exact hI.latR _ _ t h
      · exact hI.eroleR _ t h) hI.latR hI.eroleR
  have hnomz : ∀ i ∈ inds, (S.merge y z).ind i ∈ (S.merge y z).alive ∧
      ((S.merge y z).ind i).length = 1 := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := hI.indA i hi
    rw [hind]; unfold redirect
    split_ifs with h
    · rw [h] at h2; exact ⟨hza, hok1 h2⟩
    · exact ⟨merge_alive.2 ⟨h1, fun hp => h (prefix_short hyn h2 hp).symm⟩, h2⟩
  exact
    { toInv0 := hI.toInv0.merge (hI.aliveC hy) (hI.aliveC hz)
      nilA := fun h => hI.nilA (merge_alive.1 h).1
      tree := by
        intro q k hv hq
        obtain ⟨hv, hn⟩ := merge_alive.1 hv
        exact merge_alive.2 ⟨hI.tree q k hv hq, fun h => hn (h.trans (List.prefix_append _ _))⟩
      latShape := by
        intro u hu v hv t ht
        rcases addE_lat_cases ht with ht | ⟨htr, ht | ht⟩
        · rw [hlat0] at ht
          exact hI.latShape u (merge_alive.1 hu).1 v (merge_alive.1 hv).1 t ht
        · exact ⟨hshapeE u hu v hv t ht htr, htr⟩
        · exact ⟨(hshapeE v hv u hu _ ht (fun h => htr (treeRel_symm.1 h))).symm, htr⟩
      latSym := addE_latSym (S := S.merge0 y z) (fun u v t ht => hI.latSym u v t ht)
      indA := fun i hi => ⟨(hnomz i hi).1, (hnomz i hi).2, hlabind i (hI.indA i hi).2.2⟩
      indN := by
        intro i hi
        rw [hind, hI.indN i hi]; unfold redirect
        rw [if_neg (fun h => hyn h.symm)]
      labels := by
        intro v hv t ht
        rw [merge_label] at ht
        split_ifs at ht with h
        · subst h
          simp only [Finset.mem_union] at ht
          rcases ht with (ht | ht) | ht
          · exact hI.labels _ hz t ht
          · exact hI.labels _ hy t ht
          · simp only [NS.selfLoops] at ht
            split_ifs at ht
            · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 ht
              exact (hI.eroleR y r' hr').1
            · simp at ht
        · exact hI.labels v (merge_alive.1 hv).1 t ht
      types := fun p hp hi => hlabind _ (hI.types p hp hi)
      roles := by
        intro p hp ha hb
        have hr := hI.roles p hp ha hb
        have hnt : ¬ TreeRel ((S.merge y z).ind p.2.1) ((S.merge y z).ind p.2.2) := by
          have := (hnomz _ ha).2; have := (hnomz _ hb).2; unfold TreeRel; omega
        rw [hind, hind] at hnt ⊢
        unfold redirect at hnt ⊢
        split_ifs at hnt ⊢ with h1 h2 h2
        · rw [h1, h2] at hr; exact addE_E_sub hnt (mergeE_mem3 hr)
        · rw [h1] at hr; exact addE_E_sub hnt (mergeE_mem1 hr)
        · rw [h2] at hr; exact addE_E_sub hnt (mergeE_mem2 hr)
        · exact addE_lat_sub _ _ _ _ hr
      diff := by
        intro p hp ha hb
        show _ ∈ (S.neq.image fun q => (redirect y z q.1, redirect y z q.2))
        exact Finset.mem_image_of_mem _ (hI.diff p hp ha hb)
      eroleR := heR
      latR := hlR }

/-! ## Every rule keeps the invariant -/

theorem canMerge_ok {x y z : QNode} (hne : y ≠ z) (hc : CanMerge x y z) :
    ¬ y <+: z ∧ (y.length = 1 → z.length = 1) ∧
      (2 ≤ y.length → z.length = 1 ∨ z = y.dropLast ∨ TreeRel y.dropLast z) := by
  have hd : ∀ v : QNode, v.dropLast.length = v.length - 1 := fun v => List.length_dropLast
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨fun hp => hne (hp.eq_of_length (by omega)), fun _ => h2, fun h => by omega⟩
  · exact ⟨fun hp => by have := hp.length_le; omega, fun h => by omega, fun _ => Or.inl h2⟩
  · refine ⟨fun hp => by have := hp.length_le; have := hd y; rw [← h2] at this; omega,
      fun h => by omega, fun _ => Or.inr (Or.inl h2)⟩
  · have hy := hd y; rw [h3] at hy
    refine ⟨fun hp => ?_, fun h => by omega, fun _ => Or.inr (Or.inr ?_)⟩
    · rcases h4 with h4 | h4
      · have hz := hd z; rw [h4] at hz
        exact hne (hp.eq_of_length (by omega))
      · have hx := hd x; rw [h4] at hx
        have := hp.length_le; omega
    · rw [h3]
      rcases h4 with h4 | h4
      · exact Or.inl ⟨h2, h4.symm⟩
      · have hx := hd x; rw [h4] at hx
        exact Or.inr ⟨by omega, h4.symm⟩

theorem NStep.ninv (hcl : NClosed T cl) {Gs : List NS} (h : NStep T cl S Gs)
    (hI : NInv cl inds A S) : ∀ S' ∈ Gs, NInv cl inds A S' := by
  intro S' hS'
  have hc := hcl.toXClosed
  have lab : ∀ {x s}, x ∈ S.alive → s ∈ S.label x → s ∈ cl := fun hx hs => hI.labels _ hx _ hs
  cases h with
  | not hx _ hs hp =>
      simp at hS'; subst hS'; exact hI.addLabel hx (hc.not _ (lab hx hs) _ hp)
  | and hx _ hs hp =>
      simp at hS'; subst hS'; exact hI.addLabel hx (hc.and _ (lab hx hs) _ _ hp).1
  | and₂ hx _ hs hp =>
      simp at hS'; subst hS'; exact hI.addLabel hx (hc.and _ (lab hx hs) _ _ hp).2
  | or hx _ hs hp =>
      simp at hS'
      rcases hS' with rfl | rfl
      · exact hI.addLabel hx (hc.or _ (lab hx hs) _ _ hp).1
      · exact hI.addLabel hx (hc.or _ (lab hx hs) _ _ hp).2
  | all hx _ hs hf hn =>
      simp at hS'; subst hS'; exact hI.addLabel hn.2.1 (hc.all _ (lab hx hs) _ _ hf)
  | allTrans hx _ hs hf htr _ hn =>
      simp at hS'; subst hS'; exact hI.addLabel hn.2.1 (hc.trans _ (lab hx hs) _ _ hf _ htr)
  | rule hx _ hρ =>
      simp at hS'; subst hS'; exact hI.addLabel hx (hc.rule _ hρ)
  | domain hx _ hδ =>
      simp at hS'; subst hS'; exact hI.addLabel hx (hc.domain _ hδ)
  | choose hx _ hs hp hn =>
      simp at hS'
      rcases hS' with rfl | rfl
      · exact hI.addLabel hn.2.1 (hc.choose _ (lab hx hs) _ _ _ hp).1
      · exact hI.addLabel hn.2.1 (hc.choose _ (lab hx hs) _ _ _ hp).2
  | @gen x s n r f g hx _ hs hp _ hfresh =>
      simp at hS'; subst hS'
      refine hI.mkN hx hfresh (hc.gen _ (lab hx hs) _ _ _ hp) (hcl.selfGen _ (lab hx hs) _ _ _ hp) ?_
      intro v hv
      obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hv
      have : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have : x.length ≠ 0 := by simpa using this
      exact Or.inl ⟨by simp; omega, by simp⟩
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, hyz, _, hcan, rfl⟩ := honly S' hS'
      obtain ⟨h1, h2, h3⟩ := canMerge_ok hyz hcan
      exact hI.merge (hall y hy).1.2.1 (hall z hz).1.2.1 h1 h2 h3
  | @nom x i hx _ _ hi hne =>
      simp at hS'; subst hS'
      have hii : i ∈ inds := by
        by_contra h; rw [hI.indN i h] at hi; exact hI.nilA hi
      have hl := (hI.indA i hii).2.1
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      exact hI.merge hx hi (fun hp => hne (prefix_short hxn hl hp)) (fun _ => hl)
        (fun _ => Or.inl hl)
  | @nn x y s n r c g hx _ hs hp _ _ _ _ _ hfresh =>
      obtain ⟨m, hm1, hmn, rfl⟩ := mem_nnAlts.1 hS'
      have hI' := hI.mkN (r := r) (fl := ⟨c, false⟩) (ps := nnPos x (cl.idxOf s) g m) hx
        (fun v hv => hfresh v (nnPos_mono hmn hv)) (hc.choose _ (lab hx hs) _ _ _ hp).1
        (hcl.selfAtMost _ (lab hx hs) _ _ _ hp) (fun v hv => Or.inr (nnPos_shape hv))
      refine hI'.addLabel ?_ (hcl.nn _ (lab hx hs) _ _ _ hp m hm1 hmn)
      simp only [NS.mkN, NS.addE, NS.mk0]; exact Finset.mem_union_left _ hx

/-! ## The initial state -/

theorem init_alive {A : XABox} {inds : List Nat} {v : QNode} :
    v ∈ (NS.init A inds).alive ↔ ∃ i ∈ inds, indPos i = v := by
  simp [NS.init]

theorem NInv.init (hAt : ∀ p ∈ A.types, p.1 ∈ inds → (⟨p.2, false⟩ : XS) ∈ cl)
    (hNom : ∀ i ∈ inds, (⟨.nom i, false⟩ : XS) ∈ cl) (hAr : ∀ p ∈ A.roles, SelfOK cl p.1) :
    NInv cl inds A (NS.init A inds) := by
  classical
  have hlen : ∀ v, v ∈ (NS.init A inds).alive → v.length = 1 := by
    intro v hv; obtain ⟨i, _, rfl⟩ := init_alive.1 hv; rfl
  have hind : ∀ i ∈ inds, (NS.init A inds).ind i = indPos i := by
    intro i hi; simp [NS.init, hi]
  have hmemA : ∀ i ∈ inds, indPos i ∈ (NS.init A inds).alive := fun i hi => init_alive.2 ⟨i, hi, rfl⟩
  exact
    { toInv0 := NS.Inv0.init A inds
      nilA := fun h => by have := hlen _ h; simp at this
      tree := by
        intro q k hv hq
        have := hlen _ hv; simp at this; exact absurd this hq
      latShape := by
        intro u hu v hv _ _
        refine ⟨Or.inl (hlen u hu), ?_⟩
        have := hlen u hu; have := hlen v hv; unfold TreeRel; omega
      latSym := by
        intro u v t ht
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at ht ⊢
        rcases ht with ⟨p, ⟨hp, h1, h2, rfl, rfl⟩, rfl⟩ | ⟨p, ⟨hp, h1, h2, rfl, rfl⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨hp, h1, h2, rfl, rfl⟩, rfl⟩
        · exact Or.inl ⟨p, ⟨hp, h1, h2, rfl, rfl⟩, by simp⟩
      indA := by
        intro i hi
        rw [hind i hi]
        refine ⟨hmemA i hi, rfl, ?_⟩
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inl ⟨i, ⟨hi, rfl⟩, rfl⟩
      indN := by intro i hi; simp [NS.init, hi]
      labels := by
        intro v _ t ht
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at ht
        rcases ht with ⟨i, ⟨hi, _⟩, rfl⟩ | ⟨p, ⟨hp, hi, _⟩, rfl⟩
        · exact hNom i hi
        · exact hAt p hp hi
      types := by
        intro p hp hi
        rw [hind _ hi]
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr ⟨p, ⟨hp, hi, rfl⟩, rfl⟩
      roles := by
        intro p hp ha hb
        rw [hind _ ha, hind _ hb]
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inl ⟨p, ⟨hp, ha, hb, rfl, rfl⟩, rfl⟩
      diff := by
        intro p hp ha hb
        rw [hind _ ha, hind _ hb]
        simp only [NS.init, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨p, ⟨hp, ha, hb⟩, rfl⟩
      eroleR := by intro v t ht; simp [NS.init] at ht
      latR := by
        intro u v t ht
        simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at ht
        rcases ht with ⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩
        · exact hAr p hp
        · exact (hAr p hp).inv }

/-! ## Reachable states -/

def NNext (T : XTerm) (cl : List XS) (S S' : NS) : Prop := ∃ Gs, NStep T cl S Gs ∧ S' ∈ Gs

theorem NReach.ninv (hcl : NClosed T cl) {S S' : NS} (h : Relation.ReflTransGen (NNext T cl) S S')
    (hI : NInv cl inds A S) : NInv cl inds A S' := by
  induction h with
  | refl => exact hI
  | tail _ hn ih => obtain ⟨Gs, hs, hm⟩ := hn; exact hs.ninv hcl ih _ hm

/-- **Completeness of a finished search.**  If a state reachable from the
initial state of an ABox is complete and clash-free, TBox and ABox have a
model (in which every unblocked node's label holds). -/
theorem n_consistent_of_complete {O : XTBox} (hcl : NClosed T cl) {S : NS}
    (hreach : Relation.ReflTransGen (NNext T cl) (NS.init A inds) S)
    (hcomp : NComplete T cl S) (hnc : ¬ S.Clash T.rias) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds)
    (hnomCl : ∀ i ∈ inds, (⟨.nom i, false⟩ : XS) ∈ cl) (hch : T.chains = [])
    (hpos : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hAt : ∀ p ∈ A.types, p.1 ∈ inds ∧ (⟨p.2, false⟩ : XS) ∈ cl)
    (hAr : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds ∧ SelfOK cl p.1)
    (hAd : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∀ x ∈ S.alive, ¬ S.Blk x → ∃ d : D, (∀ s ∈ S.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ S.label x := by
  have hI0 : NInv cl inds A (NS.init A inds) :=
    NInv.init (fun p hp _ => (hAt p hp).2) hnomCl (fun p hp => (hAr p hp).2.2)
  exact nmodel_of_complete (NReach.ninv hcl hreach hI0) hcomp hnc hi₀ hnoW hselfS hsimple hnom hch
    hpos (fun p hp => (hAt p hp).1) (fun p hp => ⟨(hAr p hp).1, (hAr p hp).2.1⟩) hAd

end ContextCalculus.KoncludeHT
