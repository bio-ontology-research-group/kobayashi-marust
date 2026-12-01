import ContextCalculus.KoncludeHT.Certified

/-!
# Termination and decision for optimized blocking under the port's priorities

The port does not block on mere label equality with an ancestor: it uses
optimized subset blocking (label subset plus the backward-propagation checks
`BackOK`) with an anywhere blocker search.  Termination then needs the
port's rule priorities: the generating rule (SOME) of Konclude has the lowest
processing priority, so it is applied only when no other rule is applicable
(`FairNext`).

Under that strategy, every blocking status that covers *optimized ancestor
blocking* (`Blocking.CoversOpt`) terminates (`fairNext_wellFounded`), the
fair exhaustive search is total (`fair_decide`), and, given `FoldSpec` on
completed graphs, it decides satisfiability exactly (`fair_closes_iff_unsat`).
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bk : Blocking} {T : Terminology} {cl : List SC} {G : Graph}

/-- Every applicable rule is generating (adds a node). -/
def NGSat (bk : Blocking) (T : Terminology) (cl : List SC) (G : Graph) : Prop :=
  ∀ Gs, Step bk T cl G Gs → ∀ G' ∈ Gs, G'.nodes ≠ G.nodes

/-- A fair rule application: a generating step only when no other rule is
applicable. -/
def FairNext (bk : Blocking) (T : Terminology) (cl : List SC) (G G' : Graph) : Prop :=
  Next bk T cl G G' ∧ (G'.nodes ≠ G.nodes → NGSat bk T cl G)

/-- The blocking status covers optimized ancestor blocking: it is inherited
by descendants, indirect blocking comes from a blocked proper ancestor, and
every child with an unblocked ancestor whose label contains its own and
satisfies the backward condition is blocked. -/
structure Blocking.CoversOpt (bk : Blocking) (T : Terminology) : Prop where
  down : ∀ G x k, bk.blk G x → bk.blk G (x ++ [k])
  ind : ∀ G y, bk.ind G y → ∃ z, z <+: y ∧ z ≠ y ∧ bk.blk G z
  opt : ∀ G p k a, a <+: p → ¬ bk.blk G a → G.label (p ++ [k]) ⊆ G.label a →
    BackOK T G p (p ++ [k]) a → bk.blk G (p ++ [k])

theorem Blocking.CoversOpt.blk_of_prefix (hc : bk.CoversOpt T) {b : Node} :
    ∀ {x : Node}, b <+: x → bk.blk G b → bk.blk G x := by
  intro x
  induction x using List.reverseRecOn with
  | nil => intro h hb; rw [List.prefix_nil] at h; subst h; exact hb
  | append_singleton y k ih =>
      intro h hb
      rcases (List.prefix_concat_iff).1 h with h | h
      · subst h; exact hb
      · exact hc.down G y k (ih h hb)

theorem Step.nodes_eq_or_single {Gs : List Graph} (h : Step bk T cl G Gs) :
    (∀ G' ∈ Gs, G'.nodes = G.nodes) ∨ ∃ G', Gs = [G'] := by
  cases h with
  | some => exact Or.inr ⟨_, rfl⟩
  | or => left; intro G' hG'; simp at hG'; rcases hG' with rfl | rfl <;> rfl
  | _ => left; intro G' hG'; simp at hG'; subst hG'; rfl

theorem depth_bound_opt (hc : bk.CoversOpt T) (hT : G.Tree)
    (hl : ∀ x ∈ G.nodes, ∀ s ∈ G.label x, s ∈ cl) (hng : NGSat bk T cl G)
    {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.blk G x) : x.length + 1 ≤ 2 ^ cl.length := by
  classical
  let g : Nat → Finset SC := fun i => G.label (x.take i)
  have hmaps : ∀ i ∈ Finset.range (x.length + 1), g i ∈ cl.toFinset.powerset := by
    intro i _
    rw [Finset.mem_powerset]
    intro s hs
    rw [List.mem_toFinset]
    exact hl _ (hT.prefix hx (List.take_prefix i x)) s hs
  have key : ∀ i j, i < j + 1 → j + 1 ≤ x.length → g i ≠ g (j + 1) := by
    intro i j hij hj heq
    have hjx : j < x.length := by omega
    set p := x.take j with hp
    set k := x[j]'hjx with hk
    have hb_eq : x.take (j + 1) = p ++ [k] := by
      rw [hp, hk, List.take_succ_eq_append_getElem hjx]
    set a := x.take i with ha
    have hap : a <+: p := by
      have : p.take i = a := by rw [hp, ha, List.take_take]; congr 1; omega
      rw [← this]; exact List.take_prefix _ _
    have hbx : p ++ [k] <+: x := hb_eq ▸ List.take_prefix _ _
    have hbn : p ++ [k] ∈ G.nodes := hT.prefix hx hbx
    have hpn : p ∈ G.nodes := hT.2 p k hbn
    have hab : ¬ bk.blk G a := fun h =>
      hb (hc.blk_of_prefix (hap.trans ((List.prefix_append p [k]).trans hbx)) h)
    have hlab : G.label (p ++ [k]) = G.label a := by
      have := heq.symm; simp only [g] at this; rw [hb_eq] at this; exact this
    have hnind : ¬ bk.ind G (p ++ [k]) := by
      intro hi
      obtain ⟨z, hz, _, hzb⟩ := hc.ind G _ hi
      exact hb (hc.blk_of_prefix (hz.trans hbx) hzb)
    apply hb
    apply hc.blk_of_prefix hbx
    apply hc.opt G p k a hap hab (hlab ▸ Finset.Subset.refl _)
    intro s hs S f hf r hrS ⟨r', hr', hsub⟩
    have hs' : s ∈ G.label (p ++ [k]) := hlab ▸ hs
    have hn : G.Nbr T.rias (p ++ [k]) r p := ⟨hbn, hpn, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
    have hn' : G.Nbr T.rias (p ++ [k]) S p := by
      rcases hn with ⟨h1, h2, h3⟩
      rcases h3 with ⟨k', h4, r'', h5, h6⟩ | ⟨k', h4, r'', h5, h6⟩
      · exact ⟨h1, h2, Or.inl ⟨k', h4, r'', h5, h6.trans hrS⟩⟩
      · exact ⟨h1, h2, Or.inr ⟨k', h4, r'', h5, h6.trans hrS⟩⟩
    constructor
    · by_contra hnot
      exact hng _ (.all hbn hnind hs' hf hn' hnot) _ (List.mem_singleton_self _) rfl
    · intro htr
      by_contra hnot
      exact hng _ (.allTrans hbn hnind hs' hf htr hrS hn hnot) _ (List.mem_singleton_self _) rfl
  have hinj : Set.InjOn g (Finset.range (x.length + 1) : Set Nat) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact absurd hij (key i j' h (by omega))
    · exact h
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact absurd hij.symm (key j i' h (by omega))
  have := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_range, Finset.card_powerset] at this
  calc x.length + 1 ≤ 2 ^ cl.toFinset.card := this
    _ ≤ 2 ^ cl.length := Nat.pow_le_pow_right (by decide) (List.toFinset_card_le cl)

theorem FairNext.depthOK (hc : bk.CoversOpt T) (hI : Inv cl G) {Gs : List Graph} {G' : Graph}
    (hs : Step bk T cl G Gs) (hG' : G' ∈ Gs) (hfair : G'.nodes ≠ G.nodes → NGSat bk T cl G) :
    DepthOK bk cl G Gs := by
  intro x hx hb ⟨G'', hG'', hne⟩
  rcases hs.nodes_eq_or_single with h | ⟨G₀, rfl⟩
  · exact absurd (h G'' hG'') hne
  · simp at hG' hG''
    subst hG' hG''
    exact depth_bound_opt hc hI.tree hI.labels (hfair hne) hx hb

theorem FairNext.inv (hcl : ClosedCl T cl) (hc : bk.CoversOpt T) {G' : Graph}
    (h : FairNext bk T cl G G') (hI : Inv cl G) : Inv cl G' := by
  obtain ⟨⟨Gs, hs, hG'⟩, hfair⟩ := h
  exact hs.inv' hcl hI (FairNext.depthOK hc hI hs hG' hfair) G' hG'

/-- **Termination under the port's priorities.** -/
theorem fairNext_wellFounded (hcl : ClosedCl T cl) (hc : bk.CoversOpt T) :
    WellFounded (fun G' G => Inv cl G ∧ FairNext bk T cl G G') := by
  apply Subrelation.wf (r := InvImage (· < ·) (KoncludeHT.measure cl))
  · intro G' G ⟨hI, ⟨Gs, hs, hG'⟩, hfair⟩
    exact hs.measure' hcl hI (FairNext.depthOK hc hI hs hG' hfair) G' hG'
  · exact InvImage.wf _ wellFounded_lt

/-- A complete clash-free graph is reachable by fair steps. -/
def FairOpens (bk : Blocking) (T : Terminology) (cl : List SC) (G : Graph) : Prop :=
  ∃ G', Relation.ReflTransGen (FairNext bk T cl) G G' ∧ Complete bk T cl G' ∧ ¬ G'.Clash

/-- **Totality of the fair search.** -/
theorem fair_decide (hcl : ClosedCl T cl) (hc : bk.CoversOpt T) (hI : Inv cl G) :
    Closes bk T cl G ∨ FairOpens bk T cl G := by
  induction G using (fairNext_wellFounded hcl hc).induction with
  | _ G ih =>
    by_cases hcl' : G.Clash
    · exact Or.inl (.clash hcl')
    by_cases hcomp : Complete bk T cl G
    · exact Or.inr ⟨G, .refl, hcomp, hcl'⟩
    simp only [Complete, not_not] at hcomp
    -- choose a non-generating step if there is one
    have hpick : ∃ Gs, Step bk T cl G Gs ∧ ∀ G' ∈ Gs, FairNext bk T cl G G' := by
      by_cases hng : NGSat bk T cl G
      · obtain ⟨Gs, hs⟩ := hcomp
        exact ⟨Gs, hs, fun G' hG' => ⟨⟨Gs, hs, hG'⟩, fun _ => hng⟩⟩
      · simp only [NGSat, not_forall, not_not] at hng
        obtain ⟨Gs, hs, G₀, hG₀, heq⟩ := hng
        refine ⟨Gs, hs, fun G' hG' => ⟨⟨Gs, hs, hG'⟩, fun hne => absurd ?_ hne⟩⟩
        rcases hs.nodes_eq_or_single with h | ⟨G₁, rfl⟩
        · exact h G' hG'
        · simp at hG' hG₀; subst hG' hG₀; exact heq
    obtain ⟨Gs, hs, hfair⟩ := hpick
    by_cases hall : ∀ G' ∈ Gs, Closes bk T cl G'
    · exact Or.inl (.step hs hall)
    push Not at hall
    obtain ⟨G', hG', hnc⟩ := hall
    rcases ih G' ⟨hI, hfair G' hG'⟩ ((hfair G' hG').inv hcl hc hI) with h | ⟨G'', hr, hc'', hcl''⟩
    · exact absurd h hnc
    · exact Or.inr ⟨G'', .head (hfair G' hG') hr, hc'', hcl''⟩

theorem FairReach.reach {G G' : Graph}
    (h : Relation.ReflTransGen (FairNext bk T cl) G G') : Reach bk T cl G G' := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact .tail ih hn.1

/-- **Exact decision under the port's blocking and priorities.**  If the
blocking status covers optimized ancestor blocking and satisfies `FoldSpec`
on every complete graph, the fair search closes exactly on unsatisfiable
root labels. -/
theorem fair_closes_iff_unsat {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hc : bk.CoversOpt T) (hfold : ∀ G, Complete bk T cl G → ¬ G.Clash → FoldSpec bk T G)
    {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) :
    Closes bk T cl (Graph.init S) ↔
      ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ S, I.satSC t x := by
  constructor
  · exact unsat_of_closes hF
  · intro hunsat
    rcases fair_decide hcl hc (inv_init hS) with h | ⟨G, hr, hcomp, hcG⟩
    · exact h
    · obtain ⟨D, I, hO, x, hx, _⟩ :=
        OpenWitness.model hF hcl hS (FairReach.reach hr) hcomp hcG (hfold G hcomp hcG)
      exact absurd ⟨D, I, hO, x, hx⟩ hunsat

/-! ## Optimized ancestor blocking -/

/-- `z` has an ancestor whose label contains `L(z)` and that satisfies the
backward condition: Konclude's optimized subset blocking test
(`is_label_concept_optimized_blocking`) restricted to ancestor blockers. -/
def OptRepeat (T : Terminology) (G : Graph) (z : Node) : Prop :=
  ∃ p k a, z = p ++ [k] ∧ a <+: p ∧ G.label z ⊆ G.label a ∧ BackOK T G p z a

/-- Optimized subset blocking with ancestor blockers. -/
def Blocking.optAnc (T : Terminology) : Blocking :=
  ⟨fun G y => ∃ z, z <+: y ∧ OptRepeat T G z,
   fun G y => ∃ z, z <+: y ∧ z ≠ y ∧ OptRepeat T G z⟩

theorem Blocking.optAnc_coversOpt : (Blocking.optAnc T).CoversOpt T where
  down := fun _ _ _ ⟨z, hz, h⟩ => ⟨z, hz.trans (List.prefix_append _ _), h⟩
  ind := fun _ _ ⟨z, hz, hne, h⟩ => ⟨z, hz, hne, z, List.prefix_refl _, h⟩
  opt := fun _ p k a hap _ hsub hback =>
    ⟨p ++ [k], List.prefix_refl _, p, k, a, rfl, hap, hsub, hback⟩

theorem optAnc_blk_child {x : Node} {k : Nat} (hx : ¬ (Blocking.optAnc T).blk G x)
    (h : (Blocking.optAnc T).blk G (x ++ [k])) : OptRepeat T G (x ++ [k]) := by
  obtain ⟨z, hz, hr⟩ := h
  rcases (List.prefix_concat_iff).1 hz with hz | hz
  · subst hz; exact hr
  · exact absurd ⟨z, hz, hr⟩ hx

/-- **Optimized ancestor blocking satisfies the folding specification** on
every tree-shaped graph. -/
theorem foldSpec_optAnc (hT : G.Tree) : FoldSpec (Blocking.optAnc T) T G where
  root := by
    rintro ⟨z, hz, p, k, a, rfl, _⟩
    rw [List.prefix_nil] at hz
    simp at hz
  down := fun _ _ ⟨z, hz, h⟩ => ⟨z, hz.trans (List.prefix_append _ _), h⟩
  ind := fun _ hb ⟨z, hz, _, h⟩ => hb ⟨z, hz, h⟩
  child := by
    intro x k hx ⟨z, hz, hne, h⟩
    rcases (List.prefix_concat_iff).1 hz with hz | hz
    · exact hne hz
    · exact hx ⟨z, hz, h⟩
  blocker := by
    intro x k hxn hx hy hb
    obtain ⟨p, k', a, hpk, hap, hsub, hback⟩ := optAnc_blk_child hx hb
    have hpx : p = x := (List.append_inj' hpk.symm rfl).1
    subst hpx
    have hk : k' = k := by have := (List.append_inj' hpk.symm rfl).2; simpa using this
    subst hk
    refine ⟨a, hT.prefix hxn hap, fun ha => hx ?_, hsub, hback⟩
    obtain ⟨z, hz, hr⟩ := ha
    exact ⟨z, hz.trans hap, hr⟩

/-- **Exact decision for optimized ancestor blocking under the port's
priorities.**  The fair search with Konclude-style optimized subset blocking
(ancestor blockers) terminates and closes exactly on unsatisfiable root
labels, for every terminology and every closed closure. -/
theorem optAnc_closes_iff_unsat {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) :
    Closes (Blocking.optAnc T) T cl (Graph.init S) ↔
      ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ S, I.satSC t x := by
  constructor
  · exact unsat_of_closes hF
  · intro hunsat
    rcases fair_decide hcl Blocking.optAnc_coversOpt (inv_init hS) with h | ⟨G, hr, hcomp, hcG⟩
    · exact h
    · have hI := (FairReach.reach hr).invBase hcl (inv_init hS).toInvBase
      obtain ⟨D, I, hO, x, hx, _⟩ :=
        OpenWitness.model hF hcl hS (FairReach.reach hr) hcomp hcG (foldSpec_optAnc hI.tree)
      exact absurd ⟨D, I, hO, x, hx⟩ hunsat

end ContextCalculus.KoncludeHT
