import ContextCalculus.KoncludeHT.Soundness
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Termination of the Konclude-port calculus

Every rule application preserves the structural invariant `Inv` and strictly
decreases a natural-number measure.  The measure counts, over the finite set
of all paths of length at most `2 ^ |cl|` over the alphabet `[0, |cl|)`, the
missing nodes and the missing closure descriptors of each label.

The depth bound is the blocking argument: SOME is applied only at unblocked
nodes, whose ancestors carry pairwise distinct labels; there are at most
`2 ^ |cl|` labels.
-/

namespace ContextCalculus.KoncludeHT

open Graph

/-- The closure the labels live in: closed under the descriptor parts each
rule adds, and containing every terminology consequent. -/
structure ClosedCl (T : Terminology) (cl : List SC) : Prop where
  not : ∀ s ∈ cl, ∀ p, s.notPart = some p → p ∈ cl
  and : ∀ s ∈ cl, ∀ p q, s.andParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  or : ∀ s ∈ cl, ∀ p q, s.orParts = some (p, q) → p ∈ cl ∧ q ∈ cl
  ex : ∀ s ∈ cl, ∀ r f, s.exFiller = some (r, f) → f ∈ cl
  all : ∀ s ∈ cl, ∀ r f, s.allFiller = some (r, f) → f ∈ cl
  trans : ∀ s ∈ cl, ∀ S f, s.allFiller = some (S, f) → ∀ R : Role, R.name ∈ T.trans →
    s.retarget R ∈ cl
  rule : ∀ ρ ∈ T.rules, ρ.cons ∈ cl
  domain : ∀ δ ∈ T.domains, δ.cons ∈ cl

variable {bm : BlockMode} {bk : Blocking} {T : Terminology} {cl : List SC} {G : Graph}

/-- A blocking status that blocks at least every node an ancestor with an
equal label blocks.  This is all termination needs. -/
def Blocking.AtLeastEqual (bk : Blocking) : Prop := ∀ G x, ¬ bk.blk G x → ¬ G.Blocked .equal x

theorem Blocking.anc_atLeastEqual (bm : BlockMode) : (Blocking.anc bm).AtLeastEqual := by
  intro G x hx ⟨z, hz, a, ha, hne, heq⟩
  exact hx ⟨z, hz, a, ha, hne, bm.blocks_of_eq heq⟩

theorem inv_init {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) : Inv cl (Graph.init S) where
  tree := init_tree S
  labels := by
    intro x hx s hs
    simp [Graph.init] at hx; subst hx
    simp [Graph.init] at hs
    exact hS s hs
  empty := by
    intro x hx
    simp [Graph.init] at hx ⊢
    intro h; exact absurd h hx
  gen := by
    intro x k hx
    simp [Graph.init] at hx
  depth := by
    intro x hx
    simp [Graph.init] at hx; subst hx; simp

/-! ## Depth bound -/

theorem depth_bound (hT : G.Tree) (hl : ∀ x ∈ G.nodes, ∀ s ∈ G.label x, s ∈ cl)
    {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.Blocked bm x) :
    x.length + 1 ≤ 2 ^ cl.length := by
  classical
  let g : Nat → Finset SC := fun i => G.label (x.take i)
  have hmaps : ∀ i ∈ Finset.range (x.length + 1), g i ∈ cl.toFinset.powerset := by
    intro i _
    rw [Finset.mem_powerset]
    intro s hs
    rw [List.mem_toFinset]
    exact hl _ (hT.prefix hx (List.take_prefix i x)) s hs
  have hinj : Set.InjOn g (Finset.range (x.length + 1) : Set Nat) := by
    have key : ∀ i j, i < j → j ≤ x.length → g i ≠ g j := by
      intro i j hij hj heq
      apply hb
      refine ⟨x.take j, List.take_prefix j x, x.take i, ?_, ?_, ?_⟩
      · have : (x.take j).take i = x.take i := by
          rw [List.take_take]; congr 1; omega
        rw [← this]; exact List.take_prefix _ _
      · intro h
        have := congrArg List.length h
        simp [List.length_take] at this
        omega
      · exact bm.blocks_of_eq heq.symm
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h (by omega))
    · exact h
    · exact absurd hij.symm (key j i h (by omega))
  have := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_range, Finset.card_powerset] at this
  calc x.length + 1 ≤ 2 ^ cl.toFinset.card := this
    _ ≤ 2 ^ cl.length := Nat.pow_le_pow_right (by decide) (List.toFinset_card_le cl)

/-! ## Invariant preservation -/

theorem InvBase.addLabel (hI : InvBase cl G) {x : Node} (hx : x ∈ G.nodes) {s : SC}
    (hs : s ∈ cl) : InvBase cl (G.addLabel x s) where
  tree := hI.tree
  labels := by
    intro y hy t ht
    rw [addLabel_label] at ht
    split_ifs at ht with h
    · subst h
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hs
      · exact hI.labels y hy t ht
    · exact hI.labels y hy t ht
  empty := by
    intro y hy
    have hy' : y ∉ G.nodes := hy
    have hne : y ≠ x := fun h => hy' (h ▸ hx)
    rw [addLabel_label, if_neg hne]
    exact hI.empty y hy'
  gen := by
    intro z k hz
    rcases hI.gen z k hz with ⟨s', r, f, h1, h2, h3, h4⟩
    exact ⟨s', r, f, h1, h2, label_subset_addLabel _ _ _ _ h3, h4⟩

theorem Inv.addLabel (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes) {s : SC} (hs : s ∈ cl) :
    Inv cl (G.addLabel x s) :=
  { toInvBase := hI.toInvBase.addLabel hx hs, depth := hI.depth }

theorem InvBase.newChild (hI : InvBase cl G) {x : Node} (hx : x ∈ G.nodes)
    {s f : SC} {r : Role} (hs : s ∈ G.label x) (hf : s.exFiller = some (r, f)) (hfc : f ∈ cl) :
    InvBase cl (G.newChild x (cl.idxOf s) r f) where
  tree := Graph.newChild_tree hI.tree hx _ _ _
  labels := by
    intro y hy t ht
    simp only [Graph.newChild, Finset.mem_insert] at hy ht
    by_cases hyc : y = x ++ [cl.idxOf s]
    · subst hyc; simp at ht; subst ht; exact hfc
    · rw [Function.update_of_ne hyc] at ht
      exact hI.labels y (hy.resolve_left hyc) t ht
  empty := by
    intro y hy
    simp only [Graph.newChild, Finset.mem_insert, not_or] at hy ⊢
    rw [Function.update_of_ne hy.1]
    exact hI.empty y hy.2
  gen := by
    intro z j hz
    simp only [Graph.newChild, Finset.mem_insert] at hz ⊢
    by_cases hzc : z ++ [j] = x ++ [cl.idxOf s]
    · have hj : j = cl.idxOf s := by
        have := (List.append_inj' hzc rfl).2; simpa using this
      subst hj
      refine ⟨s, r, f, List.getElem?_idxOf (hI.labels x hx s hs), hf, ?_, ?_⟩
      · rw [hzc]; simp
      · rw [hzc]; simp
    · rw [Function.update_of_ne hzc, Function.update_of_ne hzc]
      exact hI.gen z j (hz.resolve_left hzc)

theorem Inv.newChild' (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes)
    (hd : x.length + 1 ≤ 2 ^ cl.length)
    {s f : SC} {r : Role} (hs : s ∈ G.label x) (hf : s.exFiller = some (r, f)) (hfc : f ∈ cl) :
    Inv cl (G.newChild x (cl.idxOf s) r f) :=
  { toInvBase := hI.toInvBase.newChild hx hs hf hfc
    depth := by
      intro y hy
      simp only [Graph.newChild, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · simpa using hd
      · exact hI.depth y hy }

theorem Inv.newChild (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.Blocked .equal x)
    {s f : SC} {r : Role} (hs : s ∈ G.label x) (hf : s.exFiller = some (r, f)) (hfc : f ∈ cl) :
    Inv cl (G.newChild x (cl.idxOf s) r f) :=
  hI.newChild' hx (depth_bound hI.tree hI.labels hx hb) hs hf hfc

/-- The depth side condition of a rule application: a generating step is
only taken at a node of depth below `2 ^ |cl|`. -/
def DepthOK (bk : Blocking) (cl : List SC) (G : Graph) (Gs : List Graph) : Prop :=
  ∀ x ∈ G.nodes, ¬ bk.blk G x → (∃ G' ∈ Gs, G'.nodes ≠ G.nodes) → x.length + 1 ≤ 2 ^ cl.length

theorem DepthOK.of_atLeastEqual (hbk : bk.AtLeastEqual) (hI : Inv cl G) (Gs : List Graph) :
    DepthOK bk cl G Gs :=
  fun _ hx hb _ => depth_bound hI.tree hI.labels hx (hbk _ _ hb)

theorem newChild_nodes_ne {x : Node} {k : Nat} {r : Role} {f : SC} (hfresh : x ++ [k] ∉ G.nodes) :
    (G.newChild x k r f).nodes ≠ G.nodes :=
  fun h => hfresh (h ▸ Finset.mem_insert_self _ _)

/-- Every rule application, under every blocking status, preserves the base
invariant. -/
theorem Step.invBase (hcl : ClosedCl T cl) {Gs : List Graph} (h : Step bk T cl G Gs)
    (hI : InvBase cl G) : ∀ G' ∈ Gs, InvBase cl G' := by
  intro G' hG'
  cases h with
  | not hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.not _ (hI.labels _ hx _ hs) _ hp)
  | and hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).1
  | and₂ hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).2
  | or hx _ hs hp _ _ =>
      simp at hG'
      rcases hG' with rfl | rfl
      · exact hI.addLabel hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).1
      · exact hI.addLabel hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).2
  | some hx _ hs hf _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.newChild hx hs hf (hcl.ex _ (hI.labels _ hx _ hs) _ _ hf)
  | all hx _ hs hf hn _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hn.2.1 (hcl.all _ (hI.labels _ hx _ hs) _ _ hf)
  | rule hx _ hρ _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.rule _ hρ)
  | allTrans hx _ hs hf htr _ hn _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hn.2.1 (hcl.trans _ (hI.labels _ hx _ hs) _ _ hf _ htr)
  | domain hx _ hδ _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.domain _ hδ)

theorem Step.inv' (hcl : ClosedCl T cl) {Gs : List Graph}
    (h : Step bk T cl G Gs) (hI : Inv cl G) (hd : DepthOK bk cl G Gs) :
    ∀ G' ∈ Gs, Inv cl G' := by
  intro G' hG'
  cases h with
  | not hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.not _ (hI.labels _ hx _ hs) _ hp)
  | and hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).1
  | and₂ hx _ hs hp _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).2
  | or hx _ hs hp _ _ =>
      simp at hG'
      rcases hG' with rfl | rfl
      · exact hI.addLabel hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).1
      · exact hI.addLabel hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).2
  | some hx hb hs hf _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.newChild' hx (hd _ hx hb ⟨_, List.mem_singleton_self _, newChild_nodes_ne ‹_›⟩)
        hs hf (hcl.ex _ (hI.labels _ hx _ hs) _ _ hf)
  | all hx _ hs hf hn _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hn.2.1 (hcl.all _ (hI.labels _ hx _ hs) _ _ hf)
  | rule hx _ hρ _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.rule _ hρ)
  | allTrans hx _ hs hf htr _ hn _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hn.2.1 (hcl.trans _ (hI.labels _ hx _ hs) _ _ hf _ htr)
  | domain hx _ hδ _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact hI.addLabel hx (hcl.domain _ hδ)

/-! ## The measure -/

/-- All paths of length at most `N` over the alphabet `[0, n)`. -/
def paths (n : Nat) : Nat → Finset (List Nat)
  | 0 => {[]}
  | N + 1 => insert [] ((Finset.range n ×ˢ paths n N).image (fun p => p.1 :: p.2))

theorem mem_paths {n : Nat} : ∀ {N : Nat} {x : List Nat},
    x ∈ paths n N ↔ x.length ≤ N ∧ ∀ k ∈ x, k < n
  | 0, x => by cases x <;> simp [paths]
  | N + 1, [] => by simp [paths]
  | N + 1, k :: t => by
      simp only [paths, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, Prod.exists, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
        have := (mem_paths.1 hb)
        exact ⟨by omega, ha, this.2⟩
      · rintro ⟨hl, hk, ht⟩
        exact ⟨k, t, ⟨hk, mem_paths.2 ⟨by omega, ht⟩⟩, rfl, rfl⟩

theorem Inv.entries (hI : Inv cl G) : ∀ {x : Node}, x ∈ G.nodes → ∀ k ∈ x, k < cl.length := by
  intro x
  induction x using List.reverseRecOn with
  | nil => intro _ k hk; simp at hk
  | append_singleton x j ih =>
      intro hx k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact ih (hI.tree.2 x j hx) k hk
      · simp at hk; subst hk
        rcases hI.gen x _ hx with ⟨s, _, _, hs, _⟩
        exact (List.getElem?_eq_some_iff.1 hs).1

/-- The universe of nodes. -/
def univPaths (cl : List SC) : Finset Node := paths cl.length (2 ^ cl.length)

theorem Inv.nodes_univ (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes) : x ∈ univPaths cl :=
  mem_paths.2 ⟨hI.depth x hx, hI.entries hx⟩

/-- The termination measure. -/
def measure (cl : List SC) (G : Graph) : Nat :=
  ∑ p ∈ univPaths cl, ((if p ∈ G.nodes then 0 else 1) + (cl.toFinset \ G.label p).card)

theorem ite_nodes_le {G G' : Graph} (hn : G.nodes ⊆ G'.nodes) (q : Node) :
    (if q ∈ G'.nodes then 0 else 1) ≤ (if q ∈ G.nodes then 0 else 1) := by
  by_cases h1 : q ∈ G.nodes
  · simp [h1, hn h1]
  · by_cases h2 : q ∈ G'.nodes <;> simp [h1, h2]

theorem measure_lt {G G' : Graph} (hn : G.nodes ⊆ G'.nodes) (hl : ∀ p, G.label p ⊆ G'.label p)
    {p : Node} (hp : p ∈ univPaths cl)
    (hgrow : (p ∉ G.nodes ∧ p ∈ G'.nodes) ∨ ∃ s ∈ cl, s ∉ G.label p ∧ s ∈ G'.label p) :
    measure cl G' < measure cl G := by
  classical
  unfold measure
  apply Finset.sum_lt_sum
  · intro q _
    apply Nat.add_le_add
    · exact ite_nodes_le hn q
    · exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (hl q))
  · refine ⟨p, hp, ?_⟩
    rcases hgrow with ⟨h1, h2⟩ | ⟨s, hs, h1, h2⟩
    · have := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl cl.toFinset) (hl p))
      simp only [h1, h2, if_true, if_false]
      omega
    · apply Nat.add_lt_add_of_le_of_lt
      · exact ite_nodes_le hn p
      · apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (hl p), ?_⟩
        intro hsub
        have : s ∈ cl.toFinset \ G.label p := Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hs, h1⟩
        exact (Finset.mem_sdiff.1 (hsub this)).2 h2

theorem measure_addLabel (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes) {s : SC} (hs : s ∈ cl)
    (hnot : s ∉ G.label x) : measure cl (G.addLabel x s) < measure cl G :=
  measure_lt (fun _ h => h) (label_subset_addLabel G x s) (hI.nodes_univ hx)
    (Or.inr ⟨s, hs, hnot, mem_addLabel_self G x s⟩)

theorem Step.measure' (hcl : ClosedCl T cl) {Gs : List Graph}
    (h : Step bk T cl G Gs) (hI : Inv cl G) (hd : DepthOK bk cl G Gs) :
    ∀ G' ∈ Gs, KoncludeHT.measure cl G' < KoncludeHT.measure cl G := by
  intro G' hG'
  cases h with
  | not hx _ hs hp hq =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hx (hcl.not _ (hI.labels _ hx _ hs) _ hp) hq
  | and hx _ hs hp hq =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).1 hq
  | and₂ hx _ hs hp hq =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hx (hcl.and _ (hI.labels _ hx _ hs) _ _ hp).2 hq
  | or hx _ hs hp h1 h2 =>
      simp at hG'
      rcases hG' with rfl | rfl
      · exact measure_addLabel hI hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).1 h1
      · exact measure_addLabel hI hx (hcl.or _ (hI.labels _ hx _ hs) _ _ hp).2 h2
  | some hx hb hs hf _ hfresh =>
      rename_i x s f r _
      simp only [List.mem_singleton] at hG'; subst hG'
      have hI' := hI.newChild' hx (hd _ hx hb ⟨_, List.mem_singleton_self _,
        newChild_nodes_ne hfresh⟩) hs hf (hcl.ex _ (hI.labels _ hx _ hs) _ _ hf)
      refine measure_lt (fun _ h => Finset.mem_insert_of_mem h) ?_
        (hI'.nodes_univ (Finset.mem_insert_self _ _)) (Or.inl ⟨hfresh, Finset.mem_insert_self _ _⟩)
      intro p
      by_cases hp : p = x ++ [cl.idxOf s]
      · subst hp
        rw [hI.empty _ hfresh]; exact Finset.empty_subset _
      · simp only [Graph.newChild]
        rw [Function.update_of_ne hp]
  | all hx _ hs hf hn hnot =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hn.2.1 (hcl.all _ (hI.labels _ hx _ hs) _ _ hf) hnot
  | rule hx _ hρ _ hnot =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hx (hcl.rule _ hρ) hnot
  | allTrans hx _ hs hf htr _ hn hnot =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hn.2.1 (hcl.trans _ (hI.labels _ hx _ hs) _ _ hf _ htr) hnot
  | domain hx _ hδ _ hnot =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact measure_addLabel hI hx (hcl.domain _ hδ) hnot

theorem Step.inv (hcl : ClosedCl T cl) (hbk : bk.AtLeastEqual) {Gs : List Graph}
    (h : Step bk T cl G Gs) (hI : Inv cl G) : ∀ G' ∈ Gs, Inv cl G' :=
  h.inv' hcl hI (DepthOK.of_atLeastEqual hbk hI Gs)

theorem Step.measure (hcl : ClosedCl T cl) (hbk : bk.AtLeastEqual) {Gs : List Graph}
    (h : Step bk T cl G Gs) (hI : Inv cl G) :
    ∀ G' ∈ Gs, KoncludeHT.measure cl G' < KoncludeHT.measure cl G :=
  h.measure' hcl hI (DepthOK.of_atLeastEqual hbk hI Gs)

/-- **Termination.**  The rule relation, restricted to graphs satisfying the
invariant, is well founded: every run of the algorithm, under every rule
application strategy and every choice of OR alternatives, is finite. -/
theorem next_wellFounded (hcl : ClosedCl T cl) (hbk : bk.AtLeastEqual) :
    WellFounded (fun G' G => Inv cl G ∧ Next bk T cl G G') := by
  apply Subrelation.wf (r := InvImage (· < ·) (KoncludeHT.measure cl))
  · intro G' G ⟨hI, Gs, hs, hG'⟩
    exact hs.measure hcl hbk hI G' hG'
  · exact InvImage.wf _ wellFounded_lt

theorem Next.inv (hcl : ClosedCl T cl) (hbk : bk.AtLeastEqual) {G G' : Graph}
    (h : Next bk T cl G G') (hI : Inv cl G) : Inv cl G' := by
  rcases h with ⟨Gs, hs, hG'⟩
  exact hs.inv hcl hbk hI G' hG'

end ContextCalculus.KoncludeHT
