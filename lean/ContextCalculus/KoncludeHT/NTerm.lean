import ContextCalculus.KoncludeHT.NExact
import ContextCalculus.KoncludeHT.NSubsume

/-!
# Termination of the clash-free SHOIQ + Self search, given a nominal bound

The measure of a state is a pair: the number of nominal positions created
so far (it only grows, and only the NN rule makes it grow), and a weighted
sum over the alive nodes,

  `nμ S = Σ_{x alive} wt x · M ^ (D - |x|)`

where `wt x` counts the closure descriptors missing from the label of `x`
(times a factor larger than the closure) plus the generating descriptors of
`x` whose requirement is not yet met, `D` bounds the depth of every alive
node (pairwise blocking, `n_depth`), and the base `M` exceeds the weight
of all nodes one generating rule can create.

Every step into a clash-free state either creates a nominal (the NN rule)
or keeps the created nominals and lowers `nμ`: a label rule adds a missing
descriptor, a merge (`≤` rule or nominal rule) removes the merged node and
never lowers the weight of a survivor (requirements survive merges,
`NStep.req_keep`), the generating rule meets one requirement of `x` and
adds at most `slotBound cl` nodes of weight `≤ wMax` one level deeper.

Hence the clash-free search terminates along every run that creates at
most `B` nominal positions (`nnextB_acc`, `nnextC_acc_of_bound`).  Without
`≤` descriptors in the closure the NN rule never fires and the bound holds
with the initial nominals (`nnextC_acc_noAtMost`): the search over a TBox
and ABox without `≤` (SHOI with qualified `≥`, nominals, `Self`, ABox)
terminates under every strategy.  What remains for full SHOIQ is the bound
on the nominals the NN rule creates (Horrocks–Sattler's nominal levels
under their rule priorities).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S S' : NS}

/-! ## Depth bound -/

/-- The roles with a `Self` concept in the closure (every edge role is one,
`NInv.eroleR`). -/
def selfRole : XS → Option Role
  | ⟨.self r, false⟩ => some r
  | _ => none

def selfRoles (cl : List XS) : Finset Role := (cl.filterMap selfRole).toFinset

def nDepth (cl : List XS) : Nat :=
  2 ^ cl.toFinset.card * 2 ^ cl.toFinset.card * 2 ^ (selfRoles cl).card + 2

/-- An alive node that is not blocked has bounded depth (two blockable
prefixes with the same label pair and edge roles would block it). -/
theorem n_depth (hI : NInv cl inds A S) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ S.Blk x) :
    x.length + 1 ≤ nDepth cl := by
  let τ : Nat → Finset XS × Finset XS × Finset Role := fun i =>
    (S.label (x.take (i + 1)).dropLast, S.label (x.take (i + 1)), S.erole (x.take (i + 1)))
  have halive : ∀ j, 1 ≤ j → j ≤ x.length → x.take j ∈ S.alive := by
    intro j hj hjx
    refine hI.alive_prefix hx (List.take_prefix j x) ?_
    intro h; rcases List.take_eq_nil_iff.1 h with h | h
    · omega
    · rw [h] at hjx; simp at hjx; omega
  have hdl : ∀ j, j + 1 ≤ x.length → (x.take (j + 1)).dropLast = x.take j := by
    intro j hj
    rw [List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega
  have hmaps : ∀ i ∈ (Finset.range x.length).filter (1 ≤ ·),
      τ i ∈ cl.toFinset.powerset ×ˢ cl.toFinset.powerset ×ˢ (selfRoles cl).powerset := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    replace hi : 1 ≤ i ∧ i < x.length := ⟨hi.2, hi.1⟩
    simp only [τ, Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun r hr => ?_⟩
    · rw [hdl i (by omega)] at hs
      exact List.mem_toFinset.2 (hI.labels _ (halive i (by omega) (by omega)) s hs)
    · exact List.mem_toFinset.2 (hI.labels _ (halive (i + 1) (by omega) (by omega)) s hs)
    · simp only [selfRoles, List.mem_toFinset, List.mem_filterMap]
      exact ⟨_, (hI.eroleR _ r hr).1, rfl⟩
  have hinj : Set.InjOn τ ((Finset.range x.length).filter (1 ≤ ·) : Set Nat) := by
    have key : ∀ i j, 1 ≤ i → i < j → j < x.length → τ i ≠ τ j := by
      intro i j hi hij hj heq
      simp only [τ, Prod.mk.injEq] at heq
      apply hb
      refine ⟨x.take (j + 1), List.take_prefix _ x, x.take (i + 1), ?_, ?_, heq.2.1, heq.1,
        heq.2.2⟩
      · rw [hdl j (by omega)]
        have : (x.take j).take (i + 1) = x.take (i + 1) := by
          rw [List.take_take]; congr 1; omega
        rw [← this]; exact List.take_prefix _ _
      · rw [List.length_take]; omega
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
    replace hi : 1 ≤ i ∧ i < x.length := ⟨hi.2, hi.1⟩
    replace hj : 1 ≤ j ∧ j < x.length := ⟨hj.2, hj.1⟩
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j hi.1 h hj.2)
    · exact h
    · exact absurd hij.symm (key j i hj.1 h hi.2)
  have h1 := Finset.card_le_card_of_injOn τ hmaps hinj
  have hcard : x.length - 1 ≤ ((Finset.range x.length).filter (1 ≤ ·)).card := by
    have : (Finset.range x.length).filter (fun i => ¬ 1 ≤ i) ⊆ {0} := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp; omega
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range x.length)
      (fun i => 1 ≤ i)
    have h3 := Finset.card_le_card this
    simp only [Finset.card_range, Finset.card_singleton] at h2 h3
    omega
  simp only [Finset.card_product, Finset.card_powerset] at h1
  unfold nDepth
  rw [← Nat.mul_assoc] at h1
  omega

/-- Every alive node has depth at most `nDepth cl`. -/
def NDepthOK (cl : List XS) (S : NS) : Prop := ∀ x ∈ S.alive, x.length ≤ nDepth cl

/-! ## Weights -/

/-- The generating descriptors of `x` whose requirement is not met. -/
def unsat (H : List RIA) (S : NS) (x : QNode) : Finset XS :=
  (S.label x).filter fun s => ∃ n r f, s.genPart = some (n, r, f) ∧ ¬ S.Req H x n r f

def wt (cl : List XS) (H : List RIA) (S : NS) (x : QNode) : Nat :=
  (cl.toFinset.card + 2) * (cl.toFinset.card - (S.label x).card) + (unsat H S x).card + 1

def wMax (cl : List XS) : Nat :=
  (cl.toFinset.card + 2) * cl.toFinset.card + cl.toFinset.card + 1

def mBase (cl : List XS) : Nat := slotBound cl * wMax cl + 1

def nμ (cl : List XS) (H : List RIA) (S : NS) : Nat :=
  ∑ x ∈ S.alive, wt cl H S x * mBase cl ^ (nDepth cl - x.length)

/-- The number of nominal positions created so far. -/
def nomC (S : NS) : Nat := (S.created.filter fun v => v.length = 1).card

theorem wt_le_max {H : List RIA} {x : QNode} (hL : S.label x ⊆ cl.toFinset) :
    wt cl H S x ≤ wMax cl := by
  have h1 : (unsat H S x).card ≤ cl.toFinset.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hL)
  have h2 : (cl.toFinset.card + 2) * (cl.toFinset.card - (S.label x).card) ≤
      (cl.toFinset.card + 2) * cl.toFinset.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold wt wMax; omega

/-- Arithmetic core of the weight comparison. -/
theorem wt_arith {c a b u u' k : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hu : u' + k ≤ u + (b - a)) :
    (c + 2) * (c - b) + u' + 1 + (k + (b - a)) ≤ (c + 2) * (c - a) + u + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have h1 : a + d + e - (a + d) = e := by omega
  have h2 : a + d + e - a = e + d := by omega
  have h3 : a + d - a = d := by omega
  rw [h1, h2] at *; rw [h3] at hu ⊢
  rw [Nat.mul_add]
  have : d ≤ (a + d + e + 2) * d := Nat.le_mul_of_pos_left d (by omega)
  have h4 : 2 * d ≤ (a + d + e + 2) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- The weight of a surviving node does not grow, and drops by one for every
new label descriptor and every newly met requirement. -/
theorem wt_le {H : List RIA} {x : QNode} (hsub : S.label x ⊆ S'.label x)
    (hcl : S'.label x ⊆ cl.toFinset)
    (hreq : ∀ n r f, S.Req H x n r f → S'.Req H x n r f) {G : Finset XS} (hG : G ⊆ unsat H S x)
    (hmet : ∀ s ∈ G, s ∉ unsat H S' x) :
    wt cl H S' x + (G.card + ((S'.label x).card - (S.label x).card)) ≤ wt cl H S x := by
  have hF : unsat H S' x ⊆ ((unsat H S x) \ G) ∪ (S'.label x \ S.label x) := by
    intro s hs
    have hs' := hs
    simp only [unsat, Finset.mem_filter] at hs
    obtain ⟨hsL, n, r, f, hg, hnr⟩ := hs
    by_cases hL : s ∈ S.label x
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, fun hg' => hmet s hg' hs'⟩)
      simp only [unsat, Finset.mem_filter]
      exact ⟨hL, n, r, f, hg, fun h => hnr (hreq n r f h)⟩
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hsL, hL⟩)
  have hc := (Finset.card_le_card hF).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hG, Finset.card_sdiff_of_subset hsub] at hc
  have hGc := Finset.card_le_card hG
  have hab := Finset.card_le_card hsub
  have hbc : (S'.label x).card ≤ cl.toFinset.card := Finset.card_le_card hcl
  have := wt_arith (c := cl.toFinset.card) (u := (unsat H S x).card)
    (u' := (unsat H S' x).card) (k := G.card) hab hbc (by omega)
  unfold wt; omega

/-! ## The measure drops -/

theorem mBase_pos : 0 < mBase cl := by unfold mBase; omega

theorem nμ_lt_shrink {H : List RIA} (hal : S'.alive ⊆ S.alive)
    (hw : ∀ u ∈ S'.alive, wt cl H S' u ≤ wt cl H S u)
    (hstr : (∃ u ∈ S'.alive, wt cl H S' u < wt cl H S u) ∨ ∃ u ∈ S.alive, u ∉ S'.alive) :
    nμ cl H S' < nμ cl H S := by
  unfold nμ
  have hp : ∀ u : QNode, 0 < mBase cl ^ (nDepth cl - u.length) := fun _ => Nat.pow_pos mBase_pos
  rcases hstr with ⟨u, hu, hlt⟩ | ⟨u, hu, hnu⟩
  · calc ∑ x ∈ S'.alive, wt cl H S' x * mBase cl ^ (nDepth cl - x.length)
        < ∑ x ∈ S'.alive, wt cl H S x * mBase cl ^ (nDepth cl - x.length) :=
          Finset.sum_lt_sum (fun x hx => Nat.mul_le_mul_right _ (hw x hx))
            ⟨u, hu, Nat.mul_lt_mul_of_pos_right hlt (hp u)⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset hal
  · calc ∑ x ∈ S'.alive, wt cl H S' x * mBase cl ^ (nDepth cl - x.length)
        ≤ ∑ x ∈ S'.alive, wt cl H S x * mBase cl ^ (nDepth cl - x.length) :=
          Finset.sum_le_sum (fun x hx => Nat.mul_le_mul_right _ (hw x hx))
      _ < _ := Finset.sum_lt_sum_of_subset hal hu hnu
          (Nat.mul_pos (by unfold wt; omega) (hp u)) (fun _ _ _ => Nat.zero_le _)

theorem nμ_lt_gen {H : List RIA} {x : QNode} {ps : List QNode}
    (hal : S'.alive = S.alive ∪ ps.toFinset) (hdisj : ∀ p ∈ ps, p ∉ S.alive) (hx : x ∈ S.alive)
    (hw : ∀ u ∈ S.alive, wt cl H S' u ≤ wt cl H S u) (hwx : wt cl H S' x < wt cl H S x)
    (hps : ∀ p ∈ ps, p.length = x.length + 1) (hpw : ∀ p ∈ ps, wt cl H S' p ≤ wMax cl)
    (hn : ps.length < slotBound cl) (hD : x.length + 1 ≤ nDepth cl) :
    nμ cl H S' < nμ cl H S := by
  unfold nμ
  set M := mBase cl
  set f : QNode → Nat := fun u => M ^ (nDepth cl - u.length)
  have hdj : Disjoint S.alive ps.toFinset := by
    rw [Finset.disjoint_left]; intro a ha hb; exact hdisj a (List.mem_toFinset.1 hb) ha
  rw [hal, Finset.sum_union hdj]
  obtain ⟨e, he⟩ : ∃ e, nDepth cl - x.length = e + 1 := ⟨nDepth cl - x.length - 1, by omega⟩
  have hfx : f x = M ^ (e + 1) := by simp only [f]; rw [he]
  have hfp : ∀ p ∈ ps, f p = M ^ e := by
    intro p hp; simp only [f]; rw [hps p hp]; congr 1; omega
  -- the old part drops by at least `f x`
  have hold : ∑ u ∈ S.alive, wt cl H S' u * f u + f x ≤ ∑ u ∈ S.alive, wt cl H S u * f u := by
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx]
    have h1 : ∑ u ∈ S.alive.erase x, wt cl H S' u * f u ≤ ∑ u ∈ S.alive.erase x, wt cl H S u * f u :=
      Finset.sum_le_sum fun u hu => Nat.mul_le_mul_right _ (hw u (Finset.mem_of_mem_erase hu))
    have h2 : wt cl H S' x * f x + f x ≤ wt cl H S x * f x := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hwx
    omega
  -- the new part is below `f x`
  have hnew : ∑ u ∈ ps.toFinset, wt cl H S' u * f u < f x := by
    calc ∑ u ∈ ps.toFinset, wt cl H S' u * f u ≤ ∑ _u ∈ ps.toFinset, wMax cl * M ^ e :=
          Finset.sum_le_sum fun u hu => by
            rw [hfp u (List.mem_toFinset.1 hu)]
            exact Nat.mul_le_mul_right _ (hpw u (List.mem_toFinset.1 hu))
      _ = ps.toFinset.card * (wMax cl * M ^ e) := Finset.sum_const_nat fun _ _ => rfl
      _ ≤ (slotBound cl - 1) * (wMax cl * M ^ e) :=
          Nat.mul_le_mul_right _ ((List.toFinset_card_le ps).trans (by omega))
      _ < M * M ^ e := by
          rw [← Nat.mul_assoc]
          refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos mBase_pos)
          have : (slotBound cl - 1) * wMax cl ≤ slotBound cl * wMax cl :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          simp only [M, mBase]; omega
      _ = f x := by rw [hfx, pow_succ, Nat.mul_comm]
  exact (Nat.add_lt_add_left hnew _).trans_le hold

/-! ## Every clash-free step lowers the measure -/

/-- Steps that only add labels or merge: the measure drops if a label grows
or a node dies. -/
theorem nμ_lt_of_step (hcl : NClosed T cl) (hI : NInv cl inds A S) {Gs : List NS}
    (h : NStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) (hal : S'.alive ⊆ S.alive)
    (hstr : (∃ u ∈ S'.alive, S.label u ≠ S'.label u) ∨ ∃ u ∈ S.alive, u ∉ S'.alive) :
    nμ cl T.rias S' < nμ cl T.rias S := by
  have hI' := h.ninv hcl hI S' hS'
  have key : ∀ u ∈ S'.alive, wt cl T.rias S' u + ((S'.label u).card - (S.label u).card) ≤
      wt cl T.rias S u ∧ S.label u ⊆ S'.label u := by
    intro u hu
    have hsub := h.label_keep hI hS' (hal hu)
    have := wt_le (cl := cl) (H := T.rias) hsub
      (fun s hs => List.mem_toFinset.2 (hI'.labels u hu s hs))
      (fun n r f hq => h.req_keep hI hS' hnc hu hq) (Finset.empty_subset _) (by simp)
    simp only [Finset.card_empty, Nat.zero_add] at this
    exact ⟨this, hsub⟩
  refine nμ_lt_shrink hal (fun u hu => (Nat.le_add_right _ _).trans (key u hu).1) ?_
  rcases hstr with ⟨u, hu, hne⟩ | h2
  · left
    refine ⟨u, hu, ?_⟩
    obtain ⟨h1, hsub⟩ := key u hu
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    omega
  · exact Or.inr h2

theorem label_case (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    {Gs : List NS} (h : NStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) {v : QNode}
    {p : XS} (heq : S' = S.addLabel v p) (hv : v ∈ S.alive) (hp : p ∉ S.label v) :
    NDepthOK cl S' ∧ nμ cl T.rias S' < nμ cl T.rias S := by
  subst heq
  refine ⟨hD, nμ_lt_of_step hcl hI h hS' hnc subset_rfl (Or.inl ⟨v, hv, ?_⟩)⟩
  intro he
  apply hp
  rw [he]; simp [NS.addLabel]

theorem merge_case (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    {Gs : List NS} (h : NStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) {y z : QNode}
    (heq : S' = S.merge y z) (hy : y ∈ S.alive) :
    NDepthOK cl S' ∧ nμ cl T.rias S' < nμ cl T.rias S := by
  have hal : S'.alive ⊆ S.alive := by
    intro v hv; rw [heq] at hv; exact (merge_alive.1 hv).1
  refine ⟨fun v hv => hD v (hal hv), nμ_lt_of_step hcl hI h hS' hnc hal (Or.inr ⟨y, hy, ?_⟩)⟩
  intro hy'; rw [heq] at hy'; exact (merge_alive.1 hy').2 (List.prefix_refl y)

theorem nomC_union {ps : List QNode} (hps : ∀ p ∈ ps, p.length ≠ 1) (C : Finset QNode) :
    ((C ∪ ps.toFinset).filter fun v => v.length = 1) = C.filter fun v => v.length = 1 := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨h | h, hl⟩
    · exact ⟨h, hl⟩
    · exact absurd hl (hps v h)
  · rintro ⟨h, hl⟩; exact ⟨Or.inl h, hl⟩

theorem nn_nomC_lt {x : QNode} {k g m n : Nat} {r : Role} {c : XC} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hfresh : ∀ v ∈ nnPos x k g n, v ∉ S.created) :
    nomC S < nomC ((S.mkN x r ⟨c, false⟩ (nnPos x k g m)).addLabel x ⟨.atMost m r c, false⟩) := by
  unfold nomC
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ nnPos x k g m := ⟨_, nnPos_mem.2 ⟨0, hm1, rfl⟩⟩
  constructor
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨by simp [NS.addLabel, NS.mkN, NS.addE, NS.mk0, hv.1], hv.2⟩
  · intro he
    have hin : p ∈ ((S.mkN x r ⟨c, false⟩ (nnPos x k g m)).addLabel x
        ⟨.atMost m r c, false⟩).created.filter fun v => v.length = 1 := by
      simp only [Finset.mem_filter]
      exact ⟨by simp [NS.addLabel, NS.mkN, NS.addE, NS.mk0, hp], nnPos_shape hp⟩
    rw [← he] at hin
    exact hfresh p (nnPos_mono hmn hp) (Finset.mem_filter.1 hin).1

/-- The created nominal positions stay the same, except for the NN rule,
which needs a `≤` descriptor in some label and creates new ones. -/
theorem NStep.nomC_cases (hI : NInv cl inds A S) {Gs : List NS} (h : NStep T cl S Gs)
    (hS' : S' ∈ Gs) :
    nomC S' = nomC S ∨ (nomC S < nomC S' ∧
      ∃ x ∈ S.alive, ∃ s ∈ S.label x, ∃ n r c, s.atMostPart = some (n, r, c)) := by
  cases h with
  | not => simp at hS'; subst hS'; exact Or.inl rfl
  | and => simp at hS'; subst hS'; exact Or.inl rfl
  | and₂ => simp at hS'; subst hS'; exact Or.inl rfl
  | or => simp at hS'; rcases hS' with rfl | rfl <;> exact Or.inl rfl
  | all => simp at hS'; subst hS'; exact Or.inl rfl
  | allTrans => simp at hS'; subst hS'; exact Or.inl rfl
  | rule => simp at hS'; subst hS'; exact Or.inl rfl
  | domain => simp at hS'; subst hS'; exact Or.inl rfl
  | choose => simp at hS'; rcases hS' with rfl | rfl <;> exact Or.inl rfl
  | @gen x s n r f g hx _ _ _ _ _ =>
      simp at hS'; subst hS'
      left
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hlen : ∀ p ∈ genPosG x (cl.idxOf s) g n, p.length ≠ 1 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp
        have := List.length_pos_of_ne_nil hxn
        simp; omega
      exact congrArg Finset.card (nomC_union hlen S.created)
  | merge _ _ _ _ _ _ _ _ _ honly =>
      obtain ⟨y, -, z, -, -, -, -, rfl⟩ := honly S' hS'
      exact Or.inl rfl
  | nom => simp at hS'; subst hS'; exact Or.inl rfl
  | @nn x y s n r c g hx _ hs hp _ _ _ _ _ hfresh =>
      obtain ⟨m, hm1, hmn, rfl⟩ := mem_nnAlts.1 hS'
      exact Or.inr ⟨nn_nomC_lt hm1 hmn hfresh, x, hx, s, hs, n, r, c, hp⟩

/-- **Measure.**  A step into a clash-free state keeps the depth bound, and
lowers `nμ` unless it creates nominals. -/
theorem NStep.measure (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    {Gs : List NS} (h : NStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) :
    NDepthOK cl S' ∧ (nomC S' = nomC S → nμ cl T.rias S' < nμ cl T.rias S) := by
  have h0 := h
  have hI' := h.ninv hcl hI S' hS'
  have lc := fun {v p} heq hv hp =>
    (label_case (v := v) (p := p) hcl hI hD h0 hS' hnc heq hv hp)
  cases h with
  | not hx _ _ _ hnot =>
      simp at hS'; exact (lc hS' hx hnot).imp_right fun h _ => h
  | and hx _ _ _ hnot =>
      simp at hS'; exact (lc hS' hx hnot).imp_right fun h _ => h
  | and₂ hx _ _ _ hnot =>
      simp at hS'; exact (lc hS' hx hnot).imp_right fun h _ => h
  | or hx _ _ _ hp hq =>
      simp at hS'
      rcases hS' with e | e
      · exact (lc e hx hp).imp_right fun h _ => h
      · exact (lc e hx hq).imp_right fun h _ => h
  | all _ _ _ _ hnb hf =>
      simp at hS'; exact (lc hS' hnb.2.1 hf).imp_right fun h _ => h
  | allTrans _ _ _ _ _ _ hnb hf =>
      simp at hS'; exact (lc hS' hnb.2.1 hf).imp_right fun h _ => h
  | rule hx _ _ _ hc =>
      simp at hS'; exact (lc hS' hx hc).imp_right fun h _ => h
  | domain hx _ _ _ hc =>
      simp at hS'; exact (lc hS' hx hc).imp_right fun h _ => h
  | choose _ _ _ _ hnb h1 h2 =>
      simp at hS'
      rcases hS' with e | e
      · exact (lc e hnb.2.1 h1).imp_right fun h _ => h
      · exact (lc e hnb.2.1 h2).imp_right fun h _ => h
  | merge _ _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, -, -, -, -, heq⟩ := honly S' hS'
      exact (merge_case hcl hI hD h0 hS' hnc heq (hall y hy).1.2.1).imp_right fun h _ => h
  | nom hx _ _ _ _ =>
      exact (merge_case hcl hI hD h0 hS' hnc (by simpa using hS') hx).imp_right fun h _ => h
  | @gen x s n r f g hx hb hs hg hnr hfresh =>
      simp at hS'; subst hS'
      set ps := genPosG x (cl.idxOf s) g n
      have hdis : ∀ v ∈ ps, v ∉ S.alive := fun v hv ha => hfresh v hv (hI.aliveC ha)
      have hE := NExt.mkN S x r f hdis
      have hdep := n_depth hI hx hb
      have hlen : ∀ p ∈ ps, p.length = x.length + 1 := by
        intro p hp; obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp; simp
      refine ⟨fun v hv => ?_, fun _ => ?_⟩
      · rcases mkN_alive.1 hv with hv | hv
        · exact hD v hv
        · rw [hlen v hv]; exact hdep
      have hlab : ∀ u ∈ (S.mkN x r f ps).alive, (S.mkN x r f ps).label u ⊆ cl.toFinset :=
        fun u hu t ht => List.mem_toFinset.2 (hI'.labels u hu t ht)
      have hw0 : ∀ u ∈ S.alive, ∀ G ⊆ unsat T.rias S u, (∀ t ∈ G, t ∉ unsat T.rias
          (S.mkN x r f ps) u) → wt cl T.rias (S.mkN x r f ps) u + G.card ≤ wt cl T.rias S u := by
        intro u hu G hG hmet
        have := wt_le (cl := cl) (hE.label u hu) (hlab u (hE.alive hu))
          (fun n r f hq => hE.req hq) hG hmet
        omega
      refine nμ_lt_gen (x := x) (ps := ps) ?_ hdis hx
        (fun u hu => (Nat.le_add_right _ _).trans (hw0 u hu ∅ (Finset.empty_subset _) (by simp)))
        ?_ hlen (fun p hp => wt_le_max (hlab p (mkN_alive.2 (Or.inr hp)))) ?_ hdep
      · ext v; simp [mkN_alive]
      · have hsU : s ∈ unsat T.rias S x := by
          simp only [unsat, Finset.mem_filter]; exact ⟨hs, n, r, f, hg, hnr⟩
        have := hw0 x hx {s} (by simpa using hsU) (by
          intro t ht
          simp only [Finset.mem_singleton] at ht; subst ht
          simp only [unsat, Finset.mem_filter, not_and, not_exists, not_not]
          intro _ n' r' f' hg'
          rw [hg] at hg'; simp only [Option.some.injEq, Prod.mk.injEq] at hg'
          obtain ⟨rfl, rfl, rfl⟩ := hg'
          exact gen_req hx hdis)
        simp at this; omega
      · rw [genPosG_length]; exact slot_lt (hI.labels x hx s hs) hg
  | @nn x y s n r c g hx hl _ _ _ _ _ _ _ hfresh =>
      obtain ⟨m, hm1, hmn, rfl⟩ := mem_nnAlts.1 hS'
      refine ⟨fun v hv => ?_, fun he => ?_⟩
      · simp only [NS.addLabel] at hv
        rcases mkN_alive.1 hv with hv | hv
        · exact hD v hv
        · rw [nnPos_shape hv]; unfold nDepth; omega
      · have := nn_nomC_lt (r := r) (c := c) hm1 hmn hfresh
        omega

/-! ## Termination -/

/-- A clash-free step that keeps at most `B` created nominal positions. -/
def NNextB (T : XTerm) (cl : List XS) (B : Nat) (S S' : NS) : Prop :=
  NNextC T cl S S' ∧ nomC S' ≤ B

theorem nnextB_acc_aux (hcl : NClosed T cl) (B : Nat) :
    ∀ k μ S, B - nomC S = k → nμ cl T.rias S = μ → NInv cl inds A S → NDepthOK cl S →
      Acc (fun S' S => NNextB T cl B S S') S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ihμ =>
  intro S hk hμ hI hD
  refine Acc.intro S fun S' hS' => ?_
  obtain ⟨⟨-, Gs, hs, hmem⟩, hB⟩ := hS'
  by_cases hnc : S'.Clash T.rias
  · exact Acc.intro S' fun S'' h => absurd hnc h.1.1
  obtain ⟨hD', hlt⟩ := hs.measure hcl hI hD hmem hnc
  have hI' := hs.ninv hcl hI S' hmem
  rcases hs.nomC_cases hI hmem with he | ⟨hgt, -⟩
  · exact ihμ _ (hμ ▸ hlt he) S' (by omega) rfl hI' hD'
  · exact ihk _ (by omega) _ S' rfl rfl hI' hD'

/-- **Termination given a nominal budget.**  From every state meeting the
invariant, the clash-free search terminates as long as no run creates
more than `B` nominal positions. -/
theorem nnextB_acc (hcl : NClosed T cl) (B : Nat) (hI : NInv cl inds A S)
    (hD : NDepthOK cl S) : Acc (fun S' S => NNextB T cl B S S') S :=
  nnextB_acc_aux hcl B _ _ S rfl rfl hI hD

theorem init_depthOK (inds : List Nat) (A : XABox) : NDepthOK cl (NS.init A inds) := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := init_alive.1 hv
  show 1 ≤ nDepth cl
  unfold nDepth; omega

/-- **Termination of the clash-free search, given a nominal bound on the
reachable states.** -/
theorem nnextC_acc_of_bound (hcl : NClosed T cl) {S₀ : NS} (hI : NInv cl inds A S₀)
    (hD : NDepthOK cl S₀) {B : Nat}
    (hB : ∀ S, Relation.ReflTransGen (NNextC T cl) S₀ S → nomC S ≤ B) :
    Acc (fun S' S => NNextC T cl S S') S₀ := by
  suffices ∀ S, Acc (fun S' S => NNextB T cl B S S') S →
      Relation.ReflTransGen (NNextC T cl) S₀ S → Acc (fun S' S => NNextC T cl S S') S from
    this S₀ (nnextB_acc hcl B hI hD) Relation.ReflTransGen.refl
  intro S hacc
  induction hacc with
  | intro S _ ih =>
      intro hr
      refine Acc.intro S fun S' hS' => ?_
      have hr' := hr.tail hS'
      exact ih S' ⟨hS', hB S' hr'⟩ hr'

/-- Without `≤` descriptors in the closure the NN rule never fires: the
created nominal positions stay those of the start state. -/
theorem nomC_reach_noAtMost (hcl : NClosed T cl)
    (hno : ∀ s ∈ cl, s.atMostPart = none) {S₀ S : NS} (hI : NInv cl inds A S₀)
    (hr : Relation.ReflTransGen (NNextC T cl) S₀ S) : nomC S = nomC S₀ ∧ NInv cl inds A S := by
  induction hr with
  | refl => exact ⟨rfl, hI⟩
  | tail _ hst ih =>
      obtain ⟨-, Gs, hs, hmem⟩ := hst
      refine ⟨?_, hs.ninv hcl ih.2 _ hmem⟩
      rcases hs.nomC_cases ih.2 hmem with he | ⟨-, x, hx, s, hs', n, r, c, hp⟩
      · exact he.trans ih.1
      · rw [hno s (ih.2.labels x hx s hs')] at hp; cases hp

/-- **Termination without `≤`.**  If no closure descriptor is a `≤`, the
clash-free search terminates from every state meeting the invariant, under
every strategy. -/
theorem nnextC_acc_noAtMost (hcl : NClosed T cl) (hno : ∀ s ∈ cl, s.atMostPart = none)
    {S₀ : NS} (hI : NInv cl inds A S₀) (hD : NDepthOK cl S₀) :
    Acc (fun S' S => NNextC T cl S S') S₀ :=
  nnextC_acc_of_bound hcl hI hD (B := nomC S₀) fun _ hr =>
    (nomC_reach_noAtMost hcl hno hI hr).1.le

/-- From the initial state of an ABox. -/
theorem init_acc_noAtMost {cl : List XS} (hside : NSide T cl inds A)
    (hno : ∀ s ∈ cl, s.atMostPart = none) :
    Acc (fun S' S => NNextC T cl S S') (NS.init A inds) :=
  nnextC_acc_noAtMost hside.closed hno
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
    (init_depthOK inds A)

/-! ## The fragment without number restrictions -/

/-- No number restriction. -/
def XC.NoCount : XC → Prop
  | .atMost _ _ _ => False
  | .atLeast _ _ _ => False
  | _ => True

theorem atMostPart_none {s : XS} (h : s.c.NoCount) : s.atMostPart = none := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp_all [XS.atMostPart, XC.NoCount]

theorem nextra_atMostPart {t s : XS} (ht : t.atMostPart = none) (hs : s ∈ nextra t) :
    s.atMostPart = none := by
  simp only [nextra, ht, List.nil_append] at hs
  split at hs
  · simp only [selfPair, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rfl
  · simp at hs

/-- Without number restrictions in the TBox, the ABox types and the extra
concepts, the closure of the fragment has no `≤` descriptor. -/
theorem nclFrag_noAtMost {O : XTBox} {E : List XC}
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.NoCount) :
    ∀ s ∈ nclFrag O A inds E, s.atMostPart = none := by
  have hcl : ∀ s ∈ xcl (xtop O) (nE A inds E), s.atMostPart = none := by
    intro s hs
    apply atMostPart_none
    obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
    have htr : (xtop O).trans = O.trans := rfl
    rw [htr] at hse
    simp only [xbase, nE, xtop, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      false_and, exists_false, or_false] at he
    rcases he with ((rfl | (⟨i, hi, rfl⟩ | h) | h) | ⟨ρ, ⟨g, hg, rfl⟩, rfl⟩)
    · simp [XC.xsubs] at hse; rw [hse]; trivial
    · simp [XC.xsubs] at hse; rw [hse]; trivial
    · obtain ⟨p, hp, rfl⟩ := h
      exact hnoE _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)) _ hse
    · exact hnoE _ (List.mem_append_right _ h) _ hse
    · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hse
      rcases hse with h | (h | h) | h
      · rw [h]; trivial
      · rw [h]; trivial
      · exact hnoO g hg _ (List.mem_append_left _ h)
      · exact hnoO g hg _ (List.mem_append_right _ h)
  intro s hs
  simp only [nclFrag, nclOf, List.mem_append, List.mem_flatMap] at hs
  rcases hs with (hs | ⟨t, ht, hs⟩) | ⟨r, _, hs⟩
  · exact hcl s hs
  · exact nextra_atMostPart (hcl t ht) hs
  · simp only [selfPair, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rfl

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exact OWL consistency without number restrictions, unconditionally.**
For a TBox in the fragment and an ABox, with no `≤`/`≥` anywhere (SHOI with
nominals, `Self` and ABox), the clash-free search terminates and closes
exactly when TBox plus ABox are OWL-inconsistent. -/
theorem owl_frag_exact_noCount {O : XTBox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.NoCount)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) :
    (Acc (fun S' S => NNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds)) ∧
    (NCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have hacc := init_acc_noAtMost (nside_frag hO hE htypes hroles hdiff)
    (nclFrag_noAtMost hnoO hnoE)
  exact ⟨hacc, owl_frag_exact hcn hrn hinm hO hE htypes hroles hdiff hi₀ hacc⟩

end ToOWL

/-- **Exact subsumption without number restrictions, unconditionally**:
the search on `(A ⊓ ¬B)(j)` terminates and closes exactly when every model
of the TBox satisfies `A ⊑ B`. -/
theorem n_subsumption_exact_noCount {O : XTBox} {j a b : Nat} {E : List XC}
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hEf : ∀ e ∈ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ E, ∀ d ∈ e.xsubs O.trans, d.NoCount) :
    NCloses (xtop O) (nclFrag O (aTest j (.and (.atom a) (.not (.atom b)))) inds E)
        (NS.init (aTest j (.and (.atom a) (.not (.atom b)))) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.atom a x → I.atom b x := by
  have hab : ∀ d ∈ (XC.and (.atom a) (.not (.atom b))).xsubs O.trans, d.ShoiqOK (xtop O) inds ∧
      d.NoCount := by
    intro d hd
    simp only [XC.xsubs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩
  have hE : ∀ e ∈ (aTest j (.and (.atom a) (.not (.atom b)))).types.map (·.2) ++ E,
      ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds := by
    intro e he d hd
    simp only [aTest, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons] at he
    rcases he with rfl | he
    · exact (hab d hd).1
    · exact hEf e he d hd
  have hacc := init_acc_noAtMost
    (nside_frag hO hE (by simp [aTest, hjn]) (by simp [aTest]) (by simp [aTest]))
    (nclFrag_noAtMost hnoO (by
      intro e he d hd
      simp only [aTest, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons] at he
      rcases he with rfl | he
      · exact (hab d hd).2
      · exact hnoE e he d hd))
  exact n_subsumption_exact hO hjn hfresh hEf hacc

end

end ContextCalculus.KoncludeHT
