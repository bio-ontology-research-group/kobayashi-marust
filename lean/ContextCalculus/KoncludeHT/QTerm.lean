import ContextCalculus.KoncludeHT.QSearch

/-!
# Termination of the SHIQ search

Every fact of a state only grows: created positions, dead positions
(`created \ alive`: merged or pruned nodes never come back because
positions are never reused), labels, incoming edge roles, inequalities.
Every rule adds a new fact, and all facts live in a finite universe: labels
in the closure `cl`, roles in `Ru cl`, positions in `QU cl` (bounded
alphabet; bounded depth by pairwise blocking, `q_depth`).  Hence every run
is finite (`qnext_wellFounded`), under every strategy.
-/

namespace ContextCalculus.KoncludeHT

open QS

/-- Closure conditions for the SHIQ rules. -/
structure XClosed (T : XTerm) (cl : List XS) : Prop where
  not : ∀ s ∈ cl, ∀ p, s.notPart = some p → p ∈ cl
  and : ∀ s ∈ cl, ∀ p q, s.andParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  or : ∀ s ∈ cl, ∀ p q, s.orParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  all : ∀ s ∈ cl, ∀ r f, s.allFiller = some (r, f) → f ∈ cl
  trans : ∀ s ∈ cl, ∀ S f, s.allFiller = some (S, f) → ∀ R : Role, R.name ∈ T.trans →
    s.retarget R ∈ cl
  rule : ∀ ρ ∈ T.rules, ρ.cons ∈ cl
  domain : ∀ δ ∈ T.domains, δ.cons ∈ cl
  choose : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) →
    (⟨c, false⟩ : XS) ∈ cl ∧ (⟨c, true⟩ : XS) ∈ cl
  gen : ∀ s ∈ cl, ∀ n r f, s.genPart = some (n, r, f) → f ∈ cl

def roleNames (cl : List XS) : List Nat := cl.filterMap fun s => s.genPart.map (·.2.1.name)

def Ru (cl : List XS) : Finset Role :=
  ((roleNames cl).flatMap fun n => [⟨n, false⟩, ⟨n, true⟩]).toFinset

def slotBound (cl : List XS) : Nat := (cl.map fun s => (s.genPart.map (·.1)).getD 0).sum + 1

def alphaBound (cl : List XS) : Nat := Nat.pair cl.length (slotBound cl)

def depthBound (cl : List XS) : Nat := (2 ^ cl.length) ^ 2 * 2 ^ (Ru cl).card + 1

def QU (cl : List XS) : Finset QNode := paths (alphaBound cl) (depthBound cl)

/-- The full invariant. -/
structure QInv (cl : List XS) (S : QS) : Prop extends S.Inv0 where
  labels : ∀ v, ∀ s ∈ S.label v, s ∈ cl
  eroles : ∀ v, ∀ r ∈ S.erole v, r ∈ Ru cl
  univ : S.created ⊆ QU cl

theorem mem_Ru {cl : List XS} {s : XS} (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS}
    (h : s.genPart = some (n, r, f)) (b : Bool) : (⟨r.name, b⟩ : Role) ∈ Ru cl := by
  simp only [Ru, List.mem_toFinset, List.mem_flatMap, roleNames, List.mem_filterMap]
  refine ⟨r.name, ⟨s, hs, by simp [h]⟩, ?_⟩
  cases b <;> simp

theorem role_mem_Ru {cl : List XS} {s : XS} (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS}
    (h : s.genPart = some (n, r, f)) : r ∈ Ru cl := by
  have := mem_Ru hs h r.inv
  simpa using this

theorem Ru_inverse {cl : List XS} {r : Role} (h : r ∈ Ru cl) : r.inverse ∈ Ru cl := by
  simp only [Ru, List.mem_toFinset, List.mem_flatMap] at h ⊢
  obtain ⟨n, hn, hr⟩ := h
  refine ⟨n, hn, ?_⟩
  simp at hr
  rcases hr with rfl | rfl <;> simp [Role.inverse]

theorem slot_lt {cl : List XS} {s : XS} (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS}
    (h : s.genPart = some (n, r, f)) : n < slotBound cl := by
  have : n ∈ cl.map fun s => (s.genPart.map (·.1)).getD 0 :=
    List.mem_map.2 ⟨s, hs, by simp [h]⟩
  have := List.le_sum_of_mem this
  unfold slotBound; omega

variable {T : XTerm} {cl : List XS} {S : QS}

/-! ## Depth bound by pairwise blocking -/

theorem q_depth (hI : QInv cl S) {x : QNode} (hb : ¬ S.Blk T x) :
    x.length + 1 ≤ depthBound cl := by
  classical
  let τ : Nat → Finset XS × Finset XS × Finset Role := fun i =>
    (S.label (x.take (i + 1)).dropLast, S.label (x.take (i + 1)), S.erole (x.take (i + 1)))
  have hmaps : ∀ i ∈ Finset.range x.length,
      τ i ∈ cl.toFinset.powerset ×ˢ cl.toFinset.powerset ×ˢ (Ru cl).powerset := by
    intro i _
    simp only [τ, Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun s hs => List.mem_toFinset.2 (hI.labels _ s hs),
      fun s hs => List.mem_toFinset.2 (hI.labels _ s hs), fun r hr => hI.eroles _ r hr⟩
  have hinj : Set.InjOn τ (Finset.range x.length : Set Nat) := by
    have key : ∀ i' j', i' < j' → j' < x.length → τ i' ≠ τ j' := by
      intro i' j' hij' hj' heq
      simp only [τ, Prod.mk.injEq] at heq
      set i := i' + 1 with hi'
      set j := j' + 1 with hj''
      have hi : 1 ≤ i := by omega
      have hij : i < j := by omega
      have hj : j ≤ x.length := by omega
      apply hb
      refine ⟨x.take j, List.take_prefix j x, x.take i, ?_, ?_, ?_, Or.inl ⟨heq.2.1, heq.1, heq.2.2⟩⟩
      · have hd : (x.take j).dropLast = x.take (j - 1) := by
          rw [List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega
        rw [hd]
        have : (x.take (j - 1)).take i = x.take i := by rw [List.take_take]; congr 1; omega
        rw [← this]; exact List.take_prefix _ _
      · intro h
        rcases List.take_eq_nil_iff.1 h with h | h
        · omega
        · rw [h] at hj; simp at hj
      · intro h
        rcases List.take_eq_nil_iff.1 h with h | h
        · omega
        · rw [h] at hj; simp at hj
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h hj)
    · exact h
    · exact absurd hij.symm (key j i h hi)
  have h1 := Finset.card_le_card_of_injOn τ hmaps hinj
  simp only [Finset.card_range, Finset.card_product, Finset.card_powerset] at h1
  have hc : cl.toFinset.card ≤ cl.length := List.toFinset_card_le cl
  have h2 : 2 ^ cl.toFinset.card ≤ 2 ^ cl.length := Nat.pow_le_pow_right (by decide) hc
  have h3 : 2 ^ cl.toFinset.card * (2 ^ cl.toFinset.card * 2 ^ (Ru cl).card) ≤
      (2 ^ cl.length) ^ 2 * 2 ^ (Ru cl).card := by
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul h2 h2) le_rfl
  unfold depthBound
  omega

/-! ## Invariant preservation -/

theorem QInv.addLabel (hI : QInv cl S) {x : QNode} (hx : x ∈ S.alive) {s : XS} (hs : s ∈ cl) :
    QInv cl (S.addLabel x s) :=
  { toInv0 := hI.toInv0.addLabel hx s
    labels := by
      intro v t ht
      by_cases h : v = x
      · subst h
        simp only [QS.addLabel, Function.update_self, Finset.mem_insert] at ht
        rcases ht with rfl | ht
        · exact hs
        · exact hI.labels _ t ht
      · simp only [QS.addLabel, Function.update_of_ne h] at ht; exact hI.labels _ t ht
    eroles := hI.eroles
    univ := hI.univ }

theorem genPos_univ (hI : QInv cl S) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ S.Blk T x) {s : XS}
    (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS} (hp : s.genPart = some (n, r, f)) :
    ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∈ QU cl := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := QS.genPos_mem.1 hv
  have hxu := mem_paths.1 (hI.univ (hI.aliveC hx))
  apply mem_paths.2
  refine ⟨by simpa using q_depth hI hb, ?_⟩
  intro k hk
  rcases List.mem_append.1 hk with hk | hk
  · exact hxu.2 k hk
  · simp at hk; subst hk
    have h1 : cl.idxOf s < cl.length := List.idxOf_lt_length_iff.2 hs
    have h2 : i < slotBound cl := lt_trans hi (slot_lt hs hp)
    exact lt_trans (Nat.pair_lt_pair_left i h1) (Nat.pair_lt_pair_right _ h2)

theorem QInv.gen (hI : QInv cl S) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ S.Blk T x) {s : XS}
    (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS} (hp : s.genPart = some (n, r, f))
    (hfc : f ∈ cl) : QInv cl (S.gen x (cl.idxOf s) n r f) :=
  { toInv0 := hI.toInv0.gen hx _ _ _ _
    labels := by
      intro v t ht
      simp only [QS.gen] at ht
      split_ifs at ht
      · simp at ht; subst ht; exact hfc
      · exact hI.labels _ t ht
    eroles := by
      intro v t ht
      simp only [QS.gen] at ht
      split_ifs at ht
      · simp at ht; subst ht; exact role_mem_Ru hs hp
      · exact hI.eroles _ t ht
    univ := by
      intro v hv
      simp only [QS.gen, Finset.mem_union, List.mem_toFinset] at hv
      rcases hv with hv | hv
      · exact hI.univ hv
      · exact genPos_univ hI hx hb hs hp v hv }

theorem QInv.merge (hI : QInv cl S) {w y z : QNode} {j : Nat} (hyw : y = w ++ [j])
    (hza : z ∈ S.alive) (hwa : w ∈ S.alive) : QInv cl (S.merge w y z) :=
  { toInv0 := hI.toInv0.merge hyw hza hwa
    labels := by
      intro v t ht
      simp only [QS.merge] at ht
      by_cases h : v = z
      · subst h; simp only [Function.update_self, Finset.mem_union] at ht
        rcases ht with ht | ht <;> exact hI.labels _ t ht
      · rw [Function.update_of_ne h] at ht; exact hI.labels _ t ht
    eroles := by
      intro v t ht
      simp only [QS.merge] at ht
      split_ifs at ht
      · by_cases h : v = z
        · subst h; simp only [Function.update_self, Finset.mem_union] at ht
          rcases ht with ht | ht <;> exact hI.eroles _ t ht
        · rw [Function.update_of_ne h] at ht; exact hI.eroles _ t ht
      · by_cases h : v = w
        · subst h; simp only [Function.update_self, Finset.mem_union, Finset.mem_image] at ht
          rcases ht with ht | ⟨t', ht', rfl⟩
          · exact hI.eroles _ t ht
          · exact Ru_inverse (hI.eroles _ t' ht')
        · rw [Function.update_of_ne h] at ht; exact hI.eroles _ t ht
    univ := hI.univ }

/-! ## The measure -/

def qdead (S : QS) : Finset QNode := S.created.filter (· ∉ S.alive)

def qμ (cl : List XS) (S : QS) : Nat :=
  (QU cl \ S.created).card + (QU cl \ qdead S).card +
    (∑ v ∈ QU cl, ((cl.toFinset \ S.label v).card + (Ru cl \ S.erole v).card)) +
    ((QU cl ×ˢ QU cl) \ S.neq).card

theorem sdiff_card_le {α : Type} [DecidableEq α] {U A B : Finset α} (h : A ⊆ B) :
    (U \ B).card ≤ (U \ A).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h)

theorem sdiff_card_lt {α : Type} [DecidableEq α] {U A B : Finset α} (h : A ⊆ B) {v : α}
    (hv : v ∈ U) (hA : v ∉ A) (hB : v ∈ B) : (U \ B).card < (U \ A).card := by
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h, fun hsub => ?_⟩
  have := hsub (Finset.mem_sdiff.2 ⟨hv, hA⟩)
  exact (Finset.mem_sdiff.1 this).2 hB

theorem qμ_lt {S S' : QS} (hc : S.created ⊆ S'.created) (hd : qdead S ⊆ qdead S')
    (hl : ∀ v, S.label v ⊆ S'.label v) (he : ∀ v, S.erole v ⊆ S'.erole v)
    (hn : S.neq ⊆ S'.neq)
    (hs : (∃ v ∈ QU cl, v ∉ S.created ∧ v ∈ S'.created) ∨
      (∃ v ∈ QU cl, v ∉ qdead S ∧ v ∈ qdead S') ∨
      (∃ v ∈ QU cl, ∃ t ∈ cl, t ∉ S.label v ∧ t ∈ S'.label v)) :
    qμ cl S' < qμ cl S := by
  classical
  have e1 := sdiff_card_le (U := QU cl) hc
  have e2 := sdiff_card_le (U := QU cl) hd
  have e4 := sdiff_card_le (U := QU cl ×ˢ QU cl) hn
  have e3 : (∑ v ∈ QU cl, ((cl.toFinset \ S'.label v).card + (Ru cl \ S'.erole v).card)) ≤
      ∑ v ∈ QU cl, ((cl.toFinset \ S.label v).card + (Ru cl \ S.erole v).card) :=
    Finset.sum_le_sum fun v _ => Nat.add_le_add (sdiff_card_le (hl v)) (sdiff_card_le (he v))
  unfold qμ
  rcases hs with ⟨v, hv, h1, h2⟩ | ⟨v, hv, h1, h2⟩ | ⟨v, hv, t, ht, h1, h2⟩
  · have := sdiff_card_lt hc hv h1 h2; omega
  · have := sdiff_card_lt hd hv h1 h2; omega
  · have e3' : (∑ v ∈ QU cl, ((cl.toFinset \ S'.label v).card + (Ru cl \ S'.erole v).card)) <
        ∑ v ∈ QU cl, ((cl.toFinset \ S.label v).card + (Ru cl \ S.erole v).card) := by
      apply Finset.sum_lt_sum
      · exact fun v _ => Nat.add_le_add (sdiff_card_le (hl v)) (sdiff_card_le (he v))
      · exact ⟨v, hv, Nat.add_lt_add_of_lt_of_le
          (sdiff_card_lt (hl v) (List.mem_toFinset.2 ht) h1 h2) (sdiff_card_le (he v))⟩
    omega

theorem qμ_addLabel (hI : QInv cl S) {x : QNode} (hx : x ∈ S.alive) {s : XS} (hs : s ∈ cl)
    (hn : s ∉ S.label x) : qμ cl (S.addLabel x s) < qμ cl S := by
  refine qμ_lt (S' := S.addLabel x s) (fun _ h => h) (fun _ h => h) ?_
    (fun _ => Finset.Subset.refl _) (fun _ h => h) ?_
  rotate_left
  · exact Or.inr (Or.inr ⟨x, hI.univ (hI.aliveC hx), s, hs, hn, by
      simp [QS.addLabel]⟩)
  · intro v
    by_cases h : v = x
    · subst h; simp only [QS.addLabel, Function.update_self]; exact Finset.subset_insert _ _
    · simp only [QS.addLabel, Function.update_of_ne h]; exact Finset.Subset.refl _

theorem Req_zero (H : List RIA) (S : QS) (x : QNode) (r : Role) (f : XS) : S.Req H x 0 r f :=
  ⟨[], by simp, rfl, by simp, by simp⟩

theorem qμ_gen (hI : QInv cl S) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ S.Blk T x) {s : XS}
    (hs : s ∈ cl) {n : Nat} {r : Role} {f : XS} (hp : s.genPart = some (n, r, f)) (hn : 0 < n)
    (hfresh : ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) :
    qμ cl (S.gen x (cl.idxOf s) n r f) < qμ cl S := by
  classical
  have hv0 : x ++ [Nat.pair (cl.idxOf s) 0] ∈ QS.genPos x (cl.idxOf s) n :=
    QS.genPos_mem.2 ⟨0, hn, rfl⟩
  apply qμ_lt
  · intro v hv; simp only [QS.gen]; exact Finset.mem_union_left _ hv
  · intro v hv
    simp only [qdead, Finset.mem_filter, QS.gen, Finset.mem_union, List.mem_toFinset] at hv ⊢
    exact ⟨Or.inl hv.1, fun h => h.elim hv.2 (fun h => hfresh v h hv.1)⟩
  · intro v
    simp only [QS.gen]
    split_ifs with h
    · rw [hI.emptyL v (hfresh v h)]; exact Finset.empty_subset _
    · exact Finset.Subset.refl _
  · intro v
    simp only [QS.gen]
    split_ifs with h
    · rw [hI.emptyE v (hfresh v h)]; exact Finset.empty_subset _
    · exact Finset.Subset.refl _
  · intro p hp; simp only [QS.gen]; exact Finset.mem_union_left _ hp
  · left
    refine ⟨_, genPos_univ hI hx hb hs hp _ hv0, hfresh _ hv0, ?_⟩
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset]; exact Or.inr hv0

theorem qμ_merge (hI : QInv cl S) {w y z : QNode} (hya : y ∈ S.alive) :
    qμ cl (S.merge w y z) < qμ cl S := by
  classical
  apply qμ_lt
  · intro v hv; exact hv
  · intro v hv
    simp only [qdead, Finset.mem_filter, QS.merge] at hv ⊢
    exact ⟨hv.1, fun h => hv.2 h.1⟩
  · intro v
    simp only [QS.merge]
    by_cases h : v = z
    · subst h; simp only [Function.update_self]; exact Finset.subset_union_left
    · rw [Function.update_of_ne h]
  · intro v
    simp only [QS.merge]
    split_ifs
    · by_cases h : v = z
      · subst h; simp only [Function.update_self]; exact Finset.subset_union_left
      · rw [Function.update_of_ne h]
    · by_cases h : v = w
      · subst h; simp only [Function.update_self]; exact Finset.subset_union_left
      · rw [Function.update_of_ne h]
  · intro p hp; simp only [QS.merge]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  · right; left
    refine ⟨y, hI.univ (hI.aliveC hya), ?_, ?_⟩
    · simp [qdead, hya]
    · simp only [qdead, QS.merge, Finset.mem_filter]
      exact ⟨hI.aliveC hya, fun h => h.2 (List.prefix_refl _)⟩

theorem QStep.qinv_measure (hcl : XClosed T cl) {Gs : List QS} (h : QStep T cl S Gs)
    (hI : QInv cl S) : ∀ S' ∈ Gs, QInv cl S' ∧ qμ cl S' < qμ cl S := by
  intro S' hS'
  have L := fun v s (h : s ∈ S.label v) => hI.labels v s h
  cases h with
  | not hx _ hs hp hn =>
      simp at hS'; subst hS'
      have := hcl.not _ (L _ _ hs) _ hp
      exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this hn⟩
  | and hx _ hs hp hn =>
      simp at hS'; subst hS'
      have := (hcl.and _ (L _ _ hs) _ _ hp).1
      exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this hn⟩
  | and₂ hx _ hs hp hn =>
      simp at hS'; subst hS'
      have := (hcl.and _ (L _ _ hs) _ _ hp).2
      exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this hn⟩
  | or hx _ hs hp h1 h2 =>
      simp at hS'
      rcases hS' with rfl | rfl
      · have := (hcl.or _ (L _ _ hs) _ _ hp).1
        exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this h1⟩
      · have := (hcl.or _ (L _ _ hs) _ _ hp).2
        exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this h2⟩
  | all hx _ hs hf hnb hn =>
      simp at hS'; subst hS'
      have := hcl.all _ (L _ _ hs) _ _ hf
      exact ⟨hI.addLabel hnb.2.1 this, qμ_addLabel hI hnb.2.1 this hn⟩
  | allTrans hx _ hs hf htr _ hnb hn =>
      simp at hS'; subst hS'
      have := hcl.trans _ (L _ _ hs) _ _ hf _ htr
      exact ⟨hI.addLabel hnb.2.1 this, qμ_addLabel hI hnb.2.1 this hn⟩
  | rule hx _ hρ _ hn =>
      simp at hS'; subst hS'
      have := hcl.rule _ hρ
      exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this hn⟩
  | domain hx _ hδ _ hn =>
      simp at hS'; subst hS'
      have := hcl.domain _ hδ
      exact ⟨hI.addLabel hx this, qμ_addLabel hI hx this hn⟩
  | choose hx _ hs hp hnb h1 h2 =>
      simp at hS'
      have hc := hcl.choose _ (L _ _ hs) _ _ _ hp
      rcases hS' with rfl | rfl
      · exact ⟨hI.addLabel hnb.2.1 hc.1, qμ_addLabel hI hnb.2.1 hc.1 h1⟩
      · exact ⟨hI.addLabel hnb.2.1 hc.2, qμ_addLabel hI hnb.2.1 hc.2 h2⟩
  | @gen x s n r f hx hb hs hp hreq hfresh =>
      simp at hS'; subst hS'
      have hsc := L _ _ hs
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact absurd (Req_zero _ _ _ _ _) hreq
        · exact h
      exact ⟨hI.gen hx hb hsc hp (hcl.gen _ hsc _ _ _ hp), qμ_gen hI hx hb hsc hp hn hfresh⟩
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, _, _, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact ⟨hI.merge hk (hall z hz).1.2.1 hx, qμ_merge hI (hall y hy).1.2.1⟩

def QNext (T : XTerm) (cl : List XS) (S S' : QS) : Prop := ∃ Gs, QStep T cl S Gs ∧ S' ∈ Gs

/-- **Termination of the SHIQ search** (with merging and pruning), for every
strategy and every choice of alternatives. -/
theorem qnext_wellFounded (hcl : XClosed T cl) :
    WellFounded (fun S' S => QInv cl S ∧ QNext T cl S S') := by
  apply Subrelation.wf (r := InvImage (· < ·) (qμ cl))
  · intro S' S ⟨hI, Gs, hs, hS'⟩
    exact (hs.qinv_measure hcl hI S' hS').2
  · exact InvImage.wf _ wellFounded_lt

end ContextCalculus.KoncludeHT
