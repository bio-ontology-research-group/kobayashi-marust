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

end ContextCalculus.KoncludeHT
