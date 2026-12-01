import ContextCalculus.KoncludeHT.KLoop
import ContextCalculus.KoncludeHT.XClosure

/-!
# The test-only search under the port's priorities terminates and is exact

`KLoop.lean` shows that blocking only by Konclude's optimized test
(`KTest`) does not terminate under every strategy.  Here the search keeps
the same blocking (an ancestor candidate passing `KTest`, nothing else) and
adds the port's priorities as guards of the generating rules (`KPStep.gen`):

* the state is clash-free (a branch stops at its first clash);
* every proper ancestor of the node is quiet (`Quiet`: its `∀`, transitive
  `∀`, choose and `≤` rules are saturated and no generating rule is
  applicable there).

This is the port's scheduler as the refinement found it: the shallowest node
with pending work is processed first, so a node generates only when its
ancestors have no pending work; the node itself, its siblings and deeper
nodes may still have pending rules, and within one node the qualified and
`n ≥ 2` `≤` merges (priority 3) may run after `∃` (4) and `≥` (5).  (The
eighth pass used stronger guards, no non-generating rule anywhere;
`KPStep.gen_old` shows they imply these.)

Under these guards a node that pairwise ancestor blocking blocks also passes
`KTest` against the same ancestor, by the a-path (`ktest_of_pw`): only the
blocker, a proper ancestor of the generating node, is used — its `∀`,
transitive `∀`, choose and merge rules on its parent (whose label equals the
label of the blocked node's parent) give B2 and B3a, and its generating rules
give B4.  So every
generating step is a step of the pairwise search `QStep` (`pnot_blk`), the
measure of `QTerm` decreases (`pnext_wellFounded`), and a final clash-free
state is complete for `QStep` (`pcomplete_of_final`), so `qmodel_of_complete`
gives a model.  Results: `p_closes_iff_unsat`, `p_subsumption_exact` and,
against OWL for every SHIQ TBox, `kprio_subsumption_owl` (termination and
exactness, no hypothesis on final states).

The order `≥` before `∃` at one node is not needed: the ancestor-first
guard already excludes the run of `KLoop.lean` (there `≥2 R.C` stays
applicable at the parent).
-/

namespace ContextCalculus.KoncludeHT

open QS

/-- Blocking from a direct-blocking predicate `B` (`B S y`: `y` is directly
blocked in `S`): a node is blocked when a prefix is directly blocked. -/
def BBlk (B : QS → QNode → Prop) (S : QS) (y : QNode) : Prop := ∃ z, z <+: y ∧ B S z

/-- Indirect blocking: a proper prefix is directly blocked. -/
def BInd (B : QS → QNode → Prop) (S : QS) (y : QNode) : Prop := ∃ z, z <+: y ∧ z ≠ y ∧ B S z

/-- Direct blocking by Konclude's test against a proper ancestor. -/
def kB (T : XTerm) : QS → QNode → Prop := fun S y => S.KDBlk T y

/-- The non-generating rules of the test-only search, for the direct blocking
`B` (ancestor candidates: `kB T`; the port's anywhere candidates: a larger
`B`). -/
inductive PLStep (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) (S : QS) : List QS → Prop
  | not {x s p} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x → s.notPart = some p →
      p ∉ S.label x → PLStep B T cl S [S.addLabel x p]
  | and {x s p q} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x → s.andParts = some (p, q) →
      p ∉ S.label x → PLStep B T cl S [S.addLabel x p]
  | and₂ {x s p q} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x → s.andParts = some (p, q) →
      q ∉ S.label x → PLStep B T cl S [S.addLabel x q]
  | or {x s p q} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x → s.orParts = some (p, q) →
      p ∉ S.label x → q ∉ S.label x → PLStep B T cl S [S.addLabel x p, S.addLabel x q]
  | all {x y s f r} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x → s.allFiller = some (r, f) →
      S.Nbr T.rias x r y → f ∉ S.label y → PLStep B T cl S [S.addLabel y f]
  | allTrans {x y s f R Q} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x →
      s.allFiller = some (Q, f) → R.name ∈ T.trans → SubRole T.rias R Q → S.Nbr T.rias x R y →
      s.retarget R ∉ S.label y → PLStep B T cl S [S.addLabel y (s.retarget R)]
  | rule {x} {ρ : XLRule} : x ∈ S.alive → ¬ BInd B S x → ρ ∈ T.rules →
      (∀ t ∈ ρ.trig, t ∈ S.label x) → ρ.cons ∉ S.label x → PLStep B T cl S [S.addLabel x ρ.cons]
  | domain {x y} {δ : XDomainRule} : x ∈ S.alive → ¬ BInd B S x → δ ∈ T.domains →
      S.Nbr T.rias x δ.role y → δ.cons ∉ S.label x → PLStep B T cl S [S.addLabel x δ.cons]
  | choose {x y s n r c} : x ∈ S.alive → ¬ BInd B S x → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∉ S.label y →
      (⟨c, true⟩ : XS) ∉ S.label y →
      PLStep B T cl S [S.addLabel y ⟨c, false⟩, S.addLabel y ⟨c, true⟩]
  | merge {x s n r c} {ys : List QNode} {Gs : List QS} : x ∈ S.alive → ¬ BInd B S x →
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z → (∃ k, y = x ++ [k]) →
        S.merge x y z ∈ Gs) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ (∃ k, y = x ++ [k]) ∧
        S' = S.merge x y z) →
      PLStep B T cl S Gs

/-- A generating rule is applicable at `x` (test-only blocking). -/
def GenApp (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) (S : QS) (x : QNode) : Prop :=
  x ∈ S.alive ∧ ¬ BBlk B S x ∧ ∃ s ∈ S.label x, ∃ n r f, s.genPart = some (n, r, f) ∧
    ¬ S.Req T.rias x n r f ∧ ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created

/-- `v` has no pending work of the kinds the blocking test reads: its `∀`,
transitive `∀`, choose and `≤` rules are saturated and no generating rule
is applicable at `v`.  This is what the port's scheduler guarantees for the
ancestors of a node when that node generates (shallowest node with pending
work first); it says nothing about the node itself, its siblings or deeper
nodes. -/
structure Quiet (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) (S : QS) (v : QNode) : Prop where
  all : ∀ s ∈ S.label v, ∀ R f, s.allFiller = some (R, f) → ∀ u, S.Nbr T.rias v R u →
    f ∈ S.label u
  trans : ∀ s ∈ S.label v, ∀ Q f, s.allFiller = some (Q, f) → ∀ R : Role, R.name ∈ T.trans →
    SubRole T.rias R Q → ∀ u, S.Nbr T.rias v R u → s.retarget R ∈ S.label u
  choose : ∀ s ∈ S.label v, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ u, S.Nbr T.rias v R u →
    (⟨c, false⟩ : XS) ∈ S.label u ∨ (⟨c, true⟩ : XS) ∈ S.label u
  merge : ∀ s ∈ S.label v, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ ys : List QNode,
    ys.Nodup → ys.length = n + 1 → (∀ u ∈ ys, S.Nbr T.rias v R u ∧ (⟨c, false⟩ : XS) ∈ S.label u) →
    ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → S.Neq y z
  gen : ¬ GenApp B T cl S v

/-- **The test-only search under the port's priorities.** -/
inductive KPStep (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) (S : QS) : List QS → Prop
  | lab {Gs} : PLStep B T cl S Gs → KPStep B T cl S Gs
  | gen {x s n r f} : ¬ S.Clash T.rias →
      (∀ v, v <+: x → v ≠ x → v ∈ S.alive → Quiet B T cl S v) →
      x ∈ S.alive → ¬ BBlk B S x → s ∈ S.label x → s.genPart = some (n, r, f) →
      ¬ S.Req T.rias x n r f → (∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) →
      KPStep B T cl S [S.gen x (cl.idxOf s) n r f]

/-- `B` blocks at least what Konclude's test against an ancestor blocks. -/
def BAnc (B : QS → QNode → Prop) (T : XTerm) : Prop := ∀ S y w, QS.KBlockedBy S T y w → B S y

/-- `B` blocks only by an ancestor (pairwise or `KTest`). -/
def BSub (B : QS → QNode → Prop) (T : XTerm) : Prop := ∀ S y, B S y → S.DBlk T y

theorem kB_anc (T : XTerm) : BAnc (kB T) T := fun _ _ w h => ⟨w, h⟩

theorem kB_sub (T : XTerm) : BSub (kB T) T := fun _ _ ⟨w, h1, h2, h3, h4⟩ => ⟨w, h1, h2, h3, Or.inr h4⟩

def KPNext (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) (S S' : QS) : Prop :=
  ∃ Gs, KPStep B T cl S Gs ∧ S' ∈ Gs

inductive KPCloses (B : QS → QNode → Prop) (T : XTerm) (cl : List XS) : QS → Prop
  | clash {S : QS} : S.Clash T.rias → KPCloses B T cl S
  | step {S : QS} {Gs : List QS} : KPStep B T cl S Gs → (∀ S' ∈ Gs, KPCloses B T cl S') →
      KPCloses B T cl S

variable {B : QS → QNode → Prop} {T : XTerm} {cl : List XS} {S : QS}

/-! ## The non-generating rules keep the invariants (as in `QStep`) -/

theorem PLStep.inv0 {Gs : List QS} (h : PLStep B T cl S Gs) (h0 : S.Inv0) :
    ∀ S' ∈ Gs, S'.Inv0 := by
  intro S' hS'
  cases h with
  | or hx => simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel hx _
  | choose _ _ _ _ hn => simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel hn.2.1 _
  | all _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel hn.2.1 _
  | allTrans _ _ _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel hn.2.1 _
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, _, _, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact h0.merge hk (hall z hz).1.2.1 hx
  | not hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | and hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | and₂ hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | rule hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | domain hx => simp at hS'; subst hS'; exact h0.addLabel hx _

theorem PLStep.sound {D : Type} {Gs : List QS} (h : PLStep B T cl S Gs) (I : XInterp D)
    (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' ∧ f' [] = f [] := by
  have hH := hI.2.2.1
  cases h with
  | not hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.notPart_sound I hp (hR.1 _ hx _ hs)), rfl⟩
  | and hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).1, rfl⟩
  | and₂ hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).2, rfl⟩
  | or hx _ hs hp =>
      rcases XS.orParts_sound I hp (hR.1 _ hx _ hs) with h | h
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
  | all hx _ hs hf hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.allFiller_sound I hf (hR.1 _ hx _ hs) (hR.nbr hH hn)), rfl⟩
  | allTrans hx _ hs hf htr hsub hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.retarget_sound I hH hf (hI.2.2.2.1 _ htr) hsub (hR.1 _ hx _ hs) (hR.nbr hH hn)), rfl⟩
  | rule hx _ hρ htrig => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.1 _ hρ _ fun t ht => hR.1 _ hx _ (htrig t ht)), rfl⟩
  | domain hx _ hδ hn => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.2.1 _ hδ _ _ (hR.nbr hH hn)), rfl⟩
  | @choose x y s n r c hx _ _ _ hn _ _ =>
      by_cases h : I.sat c (f y)
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, false⟩) ((XInterp.satS_pos I c _).2 h), rfl⟩
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, true⟩) ((XInterp.satS_neg I c _).2 h), rfl⟩
  | @merge x s n r c ys Gs hx _ hs hp hys hlen hall _ hcover _ =>
      have hbound := XS.atMostPart_sound I hp (hR.1 _ hx _ hs)
      have hnd : ¬ (ys.map f).Nodup := by
        intro hnd
        have := hbound (ys.map f) hnd (by
          intro w hw
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
          exact ⟨hR.nbr hH (hall y hy).1, by simpa using hR.1 _ (hall y hy).1.2.1 _ (hall y hy).2⟩)
        simp [hlen] at this
      rw [List.nodup_map_iff_inj_on hys] at hnd
      push Not at hnd
      obtain ⟨y, hy, z, hz, hfyz, hne⟩ := hnd
      have hya := (hall y hy).1.2.1
      have hza := (hall z hz).1.2.1
      have hnq : ∀ a b, (a = y ∧ b = z ∨ a = z ∧ b = y) → ¬ S.Neq a b := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h | h)
        · exact hR.2.2 _ h hya hza hfyz
        · exact hR.2.2 _ h hza hya hfyz.symm
        · exact hR.2.2 _ h hza hya hfyz.symm
        · exact hR.2.2 _ h hya hza hfyz
      rcases (hall y hy).1.shape with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm := hcover y hy z hz hne (hnq y z (Or.inl ⟨rfl, rfl⟩)) ⟨k, hk⟩
        refine ⟨_, hm, f, hR.merge hk ?_ hya hza hx hfyz, rfl⟩
        rcases (hall z hz).1.shape with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · exact Or.inl ⟨k', hk'⟩
        · exact Or.inr ⟨k', hk'⟩
      · rcases (hall z hz).1.shape with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · have hm := hcover z hz y hy (Ne.symm hne) (hnq z y (Or.inr ⟨rfl, rfl⟩)) ⟨k', hk'⟩
          exact ⟨_, hm, f, hR.merge hk' (Or.inr ⟨k, hk⟩) hza hya hx hfyz.symm, rfl⟩
        · exfalso; apply hne
          rw [hk] at hk'; exact (List.append_inj' hk' rfl).1

theorem PLStep.qinv_measure (hcl : XClosed T cl) {Gs : List QS} (h : PLStep B T cl S Gs)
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
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, _, _, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact ⟨hI.merge hk (hall z hz).1.2.1 hx, qμ_merge hI (hall y hy).1.2.1⟩

theorem PLStep.qall (hcl : XClosed T cl) {Gs : List QS} (hs : PLStep B T cl S Gs) (h : QAll T cl S) :
    ∀ S' ∈ Gs, QAll T cl S' := by
  intro S' hS'
  have hinv := (hs.qinv_measure hcl h.inv S' hS').1
  cases hs with
  | or => simp at hS'; rcases hS' with rfl | rfl <;> exact h.addLabel hinv
  | choose => simp at hS'; rcases hS' with rfl | rfl <;> exact h.addLabel hinv
  | @merge x s n r c ys Gs hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, hyz, hnq, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact ⟨hinv, h.cinv.merge x y z, h.req.merge h.inv h.cinv hk hyz hnq (hall z hz).1⟩
  | not => simp at hS'; subst hS'; exact h.addLabel hinv
  | and => simp at hS'; subst hS'; exact h.addLabel hinv
  | and₂ => simp at hS'; subst hS'; exact h.addLabel hinv
  | all => simp at hS'; subst hS'; exact h.addLabel hinv
  | allTrans => simp at hS'; subst hS'; exact h.addLabel hinv
  | rule => simp at hS'; subst hS'; exact h.addLabel hinv
  | domain => simp at hS'; subst hS'; exact h.addLabel hinv

theorem PLStep.root_label {Gs : List QS} (hs : PLStep B T cl S Gs) :
    ∀ S' ∈ Gs, S.label [] ⊆ S'.label [] := by
  intro S' hS'
  cases hs with
  | merge _ _ _ _ _ _ _ _ _ honly =>
      obtain ⟨y, _, z, _, _, _, _, rfl⟩ := honly S' hS'
      exact merge_label_sub S _ _ _ _
  | or => simp at hS'; rcases hS' with rfl | rfl <;> exact addLabel_sub S _ _ _
  | choose => simp at hS'; rcases hS' with rfl | rfl <;> exact addLabel_sub S _ _ _
  | _ => simp at hS'; subst hS'; exact addLabel_sub S _ _ _

open Classical in
theorem plmerge_applicable {x : QNode} (hx : x ∈ S.alive) (hi : ¬ BInd B S x) {s : XS}
    (hs : s ∈ S.label x) {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c))
    {ys : List QNode} (hnd : ys.Nodup) (hlen : ys.length = n + 1)
    (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)
    (hpair : ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) : ∃ Gs, PLStep B T cl S Gs := by
  refine ⟨mergeAlts S x ys, .merge hx hi hs hp hnd hlen hall hpair ?_ ?_⟩
  · intro y hy z hz hyz hnq hk
    simp only [mergeAlts, List.mem_flatMap, List.mem_filterMap]
    exact ⟨y, hy, z, hz, by rw [if_pos ⟨hyz, hnq, hk⟩]⟩
  · intro S' hS'
    simp only [mergeAlts, List.mem_flatMap, List.mem_filterMap] at hS'
    obtain ⟨y, hy, z, hz, hif⟩ := hS'
    split_ifs at hif with hc
    · cases hif; exact ⟨y, hy, z, hz, hc.1, hc.2.1, hc.2.2, rfl⟩

/-! ## Under the guards, pairwise blocking implies Konclude's test -/

/-- **The key lemma.**  If the blocker `w' ++ [j]` of a pairwise-blocked
node `x' ++ [k]` is quiet and not blocked, and the state is clash-free, the
node passes `KTest` against the blocker (a-path).  B2 and B3a come from the
rules at the blocker on its parent (whose label is the label of the parent
of the blocked node), B4 from the blocker's generating rules. -/
theorem ktest_of_pw (hq : QAll T cl S) (hnc : ¬ S.Clash T.rias)
    {x' w' : QNode} {k j : Nat} (hwa : w' ++ [j] ∈ S.alive)
    (hwq : Quiet B T cl S (w' ++ [j])) (hKBw : ¬ BBlk B S (w' ++ [j]))
    (hl : S.label (w' ++ [j]) = S.label (x' ++ [k])) (hlp : S.label w' = S.label x')
    (he : S.erole (w' ++ [j]) = S.erole (x' ++ [k])) :
    KTest T S.toQG0 x' k (w' ++ [j]) := by
  have h0 := hq.inv.toInv0
  have hwa' : w' ∈ S.alive := h0.tree w' j hwa
  have nbrW : ∀ (R : Role), ∀ r' ∈ S.erole (x' ++ [k]), SubRole T.rias r'.inverse R →
      S.Nbr T.rias (w' ++ [j]) R w' := fun R r' hr' hsub =>
    ⟨hwa, hwa', Or.inr ⟨j, rfl, r', he ▸ hr', hsub⟩⟩
  have hlen_ne : ∀ (v : QNode) (k' : Nat), w' ≠ w' ++ [j] ++ [k'] := by
    intro v k' h; have := congrArg List.length h; simp at this
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · show S.label (x' ++ [k]) ⊆ S.label (w' ++ [j]); rw [hl]
  · intro s hs S' f hf r' hr'
    show (_ → f ∈ S.label x') ∧ ∀ R, _ → _ → _ → s.retarget R ∈ S.label x'
    rw [← hlp]
    exact ⟨fun hsub => hwq.all s hs S' f hf w' (nbrW S' r' hr' hsub),
      fun R htr h1 h2 => hwq.trans s hs S' f hf R htr h2 w' (nbrW R r' hr' h1)⟩
  · intro s hs n S' c hp r' hr' hsub
    by_cases hc1 : (⟨c, true⟩ : XS) ∈ S.label x'
    · exact Or.inl hc1
    right
    have hc0 : (⟨c, false⟩ : XS) ∈ S.label x' := by
      rcases hwq.choose s hs n S' c hp w' (nbrW S' r' hr' hsub) with h | h
      · exact hlp ▸ h
      · exact absurd (hlp ▸ h) hc1
    intro ys hnd hall
    by_contra hlen; push Not at hlen
    set ys' := w' :: ys.take n
    have hnot : w' ∉ ys.take n := by
      intro hm
      obtain ⟨⟨-, k', hk', -⟩, -⟩ := hall w' (List.mem_of_mem_take hm)
      exact hlen_ne w' k' hk'
    have hnd' : ys'.Nodup := List.nodup_cons.2 ⟨hnot, hnd.sublist (List.take_sublist _ _)⟩
    have hlen' : ys'.length = n + 1 := by simp [ys']; omega
    have hall' : ∀ y ∈ ys', S.Nbr T.rias (w' ++ [j]) S' y ∧ (⟨c, false⟩ : XS) ∈ S.label y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨nbrW S' r' hr' hsub, hlp ▸ hc0⟩
      · obtain ⟨⟨hzn, k'', hk'', r'', h1, h2⟩, hzc⟩ := hall y (List.mem_of_mem_take hy)
        exact ⟨⟨hwa, hzn, Or.inl ⟨k'', hk'', r'', h1, h2⟩⟩, hzc⟩
    exact hnc ⟨_, hwa, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨s, hs, n, S', c, hp, ys', hnd', hlen', hwq.merge s hs n S' c hp ys' hnd' hlen' hall',
        hall'⟩))))⟩
  · intro s hs n S' f hg
    have hreq : S.Req T.rias (w' ++ [j]) n S' f := by
      by_contra hreq
      by_cases hc : ∃ v ∈ QS.genPos (w' ++ [j]) (cl.idxOf s) n, v ∈ S.created
      · exact hreq (hq.req _ hwa s hs n S' f hg hc)
      · push Not at hc
        exact hwq.gen ⟨hwa, hKBw, s, hs, n, S', f, hg, hreq, hc⟩
    obtain ⟨zs, hnd, hlen, hall, -⟩ := hreq
    by_cases hu : w' ∈ zs
    · left
      obtain ⟨⟨-, -, ⟨k', hk', -⟩ | ⟨j', -, r'', h2, h3⟩⟩, hfu⟩ := hall w' hu
      · exact absurd hk' (hlen_ne w' k')
      · exact ⟨r'', (he ▸ h2 : r'' ∈ S.erole (x' ++ [k])), h3, (hlp ▸ hfu : f ∈ S.label x')⟩
    · right
      refine ⟨zs, hnd, hlen, fun z hz => ?_⟩
      obtain ⟨⟨-, hzn, ⟨k', hk', r'', h2, h3⟩ | ⟨j', hj', -⟩⟩, hfz⟩ := hall z hz
      · exact ⟨⟨hzn, k', hk', r'', h2, h3⟩, hfz⟩
      · exfalso; apply hu
        have : z = w' := ((List.append_inj' hj' rfl).1).symm
        exact this ▸ hz

/-- Saturation and no applicable generating rule give quietness. -/
theorem quiet_of (hpl : ¬ ∃ Gs, PLStep B T cl S Gs) {v : QNode} (hv : v ∈ S.alive)
    (hi : ¬ BInd B S v) (hg : ¬ GenApp B T cl S v) : Quiet B T cl S v where
  all s hs R f hf u hu := by
    by_contra hn; exact hpl ⟨_, .all hv hi hs hf hu hn⟩
  trans s hs Q f hf R htr hsub u hu := by
    by_contra hn; exact hpl ⟨_, .allTrans hv hi hs hf htr hsub hu hn⟩
  choose s hs n R c hp u hu := by
    by_contra hn; push Not at hn; exact hpl ⟨_, .choose hv hi hs hp hu hn.1 hn.2⟩
  merge s hs n R c hp ys hnd hlen hall := by
    by_contra hn; push Not at hn
    obtain ⟨y, hy, z, hz, hyz, hq⟩ := hn
    exact hpl (plmerge_applicable hv hi hs hp hnd hlen hall ⟨y, hy, z, hz, hyz, hq⟩)
  gen := hg

/-- The generating step under the stronger guards of the eighth pass (no
non-generating rule anywhere, no generating rule at a proper ancestor). -/
theorem KPStep.gen_old {x s n r f} (hnc : ¬ S.Clash T.rias) (hpl : ¬ ∃ Gs, PLStep B T cl S Gs)
    (hpre : ∀ v, v <+: x → v ≠ x → ¬ GenApp B T cl S v)
    (hx : x ∈ S.alive) (hkb : ¬ BBlk B S x) (hs : s ∈ S.label x) (hp : s.genPart = some (n, r, f))
    (hreq : ¬ S.Req T.rias x n r f) (hfresh : ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) :
    KPStep B T cl S [S.gen x (cl.idxOf s) n r f] :=
  .gen hnc (fun v hv hne hva => quiet_of hpl hva
    (fun h => hkb (by obtain ⟨u, hu, -, hd⟩ := h; exact ⟨u, hu.trans hv, hd⟩)) (hpre v hv hne))
    hx hkb hs hp hreq hfresh

theorem kind_prefix {v x : QNode} (hv : v <+: x) (h : BInd B S v) : BBlk B S x := by
  obtain ⟨u, hu, -, hd⟩ := h; exact ⟨u, hu.trans hv, hd⟩

theorem kblk_prefix {v x : QNode} (hv : v <+: x) (h : BBlk B S v) : BBlk B S x := by
  obtain ⟨u, hu, hd⟩ := h; exact ⟨u, hu.trans hv, hd⟩

/-- **Under the guards, the generating step is a step of the pairwise
search**: a node not blocked by Konclude's test is not blocked by pairwise
blocking or by the test (`QS.Blk`). -/
theorem pnot_blk (hB : BAnc B T) (hq : QAll T cl S) (hnc : ¬ S.Clash T.rias)
    {x : QNode} (hx : x ∈ S.alive) (hpre : ∀ v, v <+: x → v ≠ x → v ∈ S.alive → Quiet B T cl S v)
    (hkb : ¬ BBlk B S x) : ¬ S.Blk T x := by
  have h0 := hq.inv.toInv0
  rintro ⟨z, hzx, w, hwz, hw0, hz0, hpw | hkt⟩
  swap
  · exact hkb ⟨z, hzx, hB _ _ w ⟨hwz, hw0, hz0, hkt⟩⟩
  apply hkb
  refine ⟨z, hzx, hB _ _ w ⟨hwz, hw0, hz0, ?_⟩⟩
  obtain ⟨x', k, rfl⟩ := (List.eq_nil_or_concat z).resolve_left hz0
  obtain ⟨w', j, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw0
  simp only [List.concat_eq_append] at hzx hz0 hw0 hwz hpw ⊢
  have e1 : (x' ++ [k]).dropLast = x' := List.dropLast_concat
  have e2 : (x' ++ [k]).getLast?.getD 0 = k := by simp
  have e3 : (w' ++ [j]).dropLast = w' := List.dropLast_concat
  rw [e1] at hwz
  rw [e1, e3] at hpw
  rw [e1, e2]
  obtain ⟨hl, hlp, he⟩ := hpw
  have hza : x' ++ [k] ∈ S.alive := alive_prefix h0 hx hzx
  have hx'z : x' <+: x' ++ [k] := List.prefix_append _ _
  have hwx : w' ++ [j] <+: x := hwz.trans (hx'z.trans hzx)
  have hwa : w' ++ [j] ∈ S.alive := alive_prefix h0 hx hwx
  have hwne : w' ++ [j] ≠ x := by
    intro h
    have h1 := hwz.length_le; have h2 := hzx.length_le
    rw [h] at h1; simp at h1 h2; omega
  exact ktest_of_pw hq hnc hwa (hpre _ hwx hwne hwa) (fun h => hkb (kblk_prefix hwx h))
    hl hlp he

/-! ## Invariants, soundness and termination of the priority search -/

theorem KPStep.inv0 {Gs : List QS} (h : KPStep B T cl S Gs) (h0 : S.Inv0) : ∀ S' ∈ Gs, S'.Inv0 := by
  cases h with
  | lab h => exact h.inv0 h0
  | gen _ _ hx => intro S' hS'; simp at hS'; subst hS'; exact h0.gen hx _ _ _ _

theorem KPStep.sound {D : Type} {Gs : List QS} (h : KPStep B T cl S Gs) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' ∧ f' [] = f [] := by
  cases h with
  | lab h => exact h.sound I hI hR
  | gen _ _ hx _ hs hp _ hfresh =>
      obtain ⟨l, hl, hll, hall⟩ := XS.genPart_sound I hp (hR.1 _ hx _ hs)
      obtain ⟨f', hR', hold⟩ := hR.gen h0 hx hfresh hl hll hall
      exact ⟨_, List.mem_singleton_self _, f', hR', hold _ (h0.aliveC h0.root)⟩

theorem KPStep.qinv_measure (hB : BAnc B T) (hcl : XClosed T cl) {Gs : List QS} (h : KPStep B T cl S Gs)
    (hq : QAll T cl S) : ∀ S' ∈ Gs, QInv cl S' ∧ qμ cl S' < qμ cl S := by
  cases h with
  | lab h => exact h.qinv_measure hcl hq.inv
  | @gen x s n r f hnc hpre hx hkb hs hp hreq hfresh =>
      intro S' hS'
      simp at hS'; subst hS'
      have hb := pnot_blk hB hq hnc hx hpre hkb
      have hsc := hq.inv.labels _ _ hs
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact absurd (Req_zero _ _ _ _ _) hreq
        · exact h
      exact ⟨hq.inv.gen hx hb hsc hp (hcl.gen _ hsc _ _ _ hp), qμ_gen hq.inv hx hb hsc hp hn hfresh⟩

theorem KPStep.qall (hB : BAnc B T) (hcl : XClosed T cl) {Gs : List QS} (hs : KPStep B T cl S Gs) (h : QAll T cl S) :
    ∀ S' ∈ Gs, QAll T cl S' := by
  have hm := hs.qinv_measure hB hcl h
  cases hs with
  | lab hs => exact hs.qall hcl h
  | @gen x s n r f _ _ hx _ hs' hp _ hfresh =>
      intro S' hS'
      have hinv := (hm S' hS').1
      simp at hS'; subst hS'
      exact ⟨hinv, h.cinv.gen h.inv hx hs' n r f hfresh, h.req.gen h.inv h.cinv hx hs' hp hfresh⟩

theorem KPStep.root_label {Gs : List QS} (hs : KPStep B T cl S Gs) :
    ∀ S' ∈ Gs, S.label [] ⊆ S'.label [] := by
  cases hs with
  | lab hs => exact hs.root_label
  | gen =>
      intro S' hS'
      simp at hS'; subst hS'
      simp only [QS.gen]
      have : ∀ x k n, ([] : QNode) ∉ QS.genPos x k n := by
        intro x k n h; obtain ⟨i, _, hi⟩ := QS.genPos_mem.1 h; have := congrArg List.length hi; simp at this
      rw [if_neg (this _ _ _)]

/-- **Termination of the test-only search under the port's priorities**,
for every choice among the rules the guards allow and every alternative. -/
theorem pnext_wellFounded (hB : BAnc B T) (hcl : XClosed T cl) :
    WellFounded (fun S' S => QAll T cl S ∧ KPNext B T cl S S') := by
  apply Subrelation.wf (r := InvImage (· < ·) (qμ cl))
  · intro S' S ⟨hq, Gs, hs, hS'⟩
    exact (hs.qinv_measure hB hcl hq S' hS').2
  · exact InvImage.wf _ wellFounded_lt

theorem KPCloses.no_realization {D : Type} (h : KPCloses B T cl S) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) (f : QNode → D) : ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI.2.2.1 hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR', -⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

/-- **Soundness of the priority search.** -/
theorem p_unsat_of_closes {O : XTBox} (hT : XSound T O) {L : Finset XS}
    (h : KPCloses B T cl (QS.init L)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ L, I.satS s x := by
  rintro ⟨D, I, hO, x, hx⟩
  apply h.no_realization (Inv0.init L) I (hT D I hO) (fun _ => x)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv t ht
    simp [QS.init] at hv; subst hv
    simp [QS.init] at ht; exact hx t ht
  · intro u k hv; simp [QS.init] at hv
  · intro p hp; simp [QS.init] at hp

/-! ## Final states are complete -/

theorem kind_ind (hBK : BSub B T) {x : QNode} (h : BInd B S x) : S.Ind T x := by
  obtain ⟨z, hz, hne, hd⟩ := h
  exact ⟨z, hz, hne, hBK _ _ hd⟩

theorem kblk_blk (hBK : BSub B T) {x : QNode} (h : BBlk B S x) : S.Blk T x := by
  obtain ⟨z, hz, hd⟩ := h
  exact ⟨z, hz, hBK _ _ hd⟩

/-- **A clash-free state where no rule of the priority search applies is
complete for the pairwise search.** -/
theorem pcomplete_of_final (hBK : BSub B T) (hnc : ¬ S.Clash T.rias) (hfin : ¬ ∃ Gs, KPStep B T cl S Gs) :
    QComplete T cl S := by
  classical
  have hpl : ¬ ∃ Gs, PLStep B T cl S Gs := fun ⟨Gs, h⟩ => hfin ⟨Gs, .lab h⟩
  have ni : ∀ {x}, ¬ S.Ind T x → ¬ BInd B S x := fun h h' => h (kind_ind hBK h')
  rintro ⟨Gs, hs⟩
  cases hs with
  | not hx hi hs hp hn => exact hpl ⟨_, .not hx (ni hi) hs hp hn⟩
  | and hx hi hs hp hn => exact hpl ⟨_, .and hx (ni hi) hs hp hn⟩
  | and₂ hx hi hs hp hn => exact hpl ⟨_, .and₂ hx (ni hi) hs hp hn⟩
  | or hx hi hs hp h1 h2 => exact hpl ⟨_, .or hx (ni hi) hs hp h1 h2⟩
  | all hx hi hs hf hn h => exact hpl ⟨_, .all hx (ni hi) hs hf hn h⟩
  | allTrans hx hi hs hf htr hsub hn h => exact hpl ⟨_, .allTrans hx (ni hi) hs hf htr hsub hn h⟩
  | rule hx hi hρ ht hn => exact hpl ⟨_, .rule hx (ni hi) hρ ht hn⟩
  | domain hx hi hδ hn h => exact hpl ⟨_, .domain hx (ni hi) hδ hn h⟩
  | choose hx hi hs hp hn h1 h2 => exact hpl ⟨_, .choose hx (ni hi) hs hp hn h1 h2⟩
  | merge hx hi hs hp hnd hlen hall hpair hcov honly =>
      exact hpl ⟨_, .merge hx (ni hi) hs hp hnd hlen hall hpair hcov honly⟩
  | @gen x s n r f hx hb hs hp hreq hfresh =>
      have hex : ∃ m, ∃ v, GenApp B T cl S v ∧ v.length = m :=
        ⟨_, x, ⟨hx, fun h => hb (kblk_blk hBK h), s, hs, n, r, f, hp, hreq, hfresh⟩, rfl⟩
      obtain ⟨v, ⟨hva, hkb, s', hs', n', r', f', hp', hreq', hfresh'⟩, hvl⟩ := Nat.find_spec hex
      refine hfin ⟨_, KPStep.gen_old hnc hpl ?_ hva hkb hs' hp' hreq' hfresh'⟩
      intro u hu hne hg
      have hlt : u.length < v.length := by
        rcases Nat.lt_or_ge u.length v.length with h | h
        · exact h
        · exact absurd (hu.eq_of_length (le_antisymm hu.length_le h)) hne
      have := Nat.find_min' hex ⟨u, hg, rfl⟩
      omega

/-! ## The exact decision -/

theorem kp_decide (hB : BAnc B T) (hcl : XClosed T cl) (h : QAll T cl S) :
    KPCloses B T cl S ∨ ∃ S', Relation.ReflTransGen (KPNext B T cl) S S' ∧
      (¬ ∃ Gs, KPStep B T cl S' Gs) ∧ ¬ S'.Clash T.rias ∧ QAll T cl S' := by
  induction S using (pnext_wellFounded (T := T) hB hcl).induction with
  | _ S ih =>
    by_cases hc : S.Clash T.rias
    · exact Or.inl (.clash hc)
    by_cases hfin : ∃ Gs, KPStep B T cl S Gs
    · obtain ⟨Gs, hs⟩ := hfin
      by_cases hall : ∀ S' ∈ Gs, KPCloses B T cl S'
      · exact Or.inl (.step hs hall)
      push Not at hall
      obtain ⟨S', hS', hnc⟩ := hall
      have hnext : KPNext B T cl S S' := ⟨Gs, hs, hS'⟩
      rcases ih S' ⟨h, hnext⟩ (hs.qall hB hcl h S' hS') with h' | ⟨S'', hr, hc'', hcl'', hq''⟩
      · exact absurd h' hnc
      · exact Or.inr ⟨S'', .head hnext hr, hc'', hcl'', hq''⟩
    · exact Or.inr ⟨S, .refl, hfin, hc, h⟩

theorem PReach.root_label (hB : BAnc B T) (hcl : XClosed T cl) {S S' : QS}
    (h : Relation.ReflTransGen (KPNext B T cl) S S') (hq : QAll T cl S) :
    S.label [] ⊆ S'.label [] ∧ QAll T cl S' := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, hq⟩
  | tail _ hn ih =>
      obtain ⟨Gs, hs, hS'⟩ := hn
      exact ⟨ih.1.trans (hs.root_label _ hS'), hs.qall hB hcl ih.2 _ hS'⟩

/-- **Exact SHIQ satisfiability for the test-only search under the port's
priorities.** -/
theorem p_closes_iff_unsat (hB : BAnc B T) (hBK : BSub B T) {O : XTBox} (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {L : Finset XS} (hL : ∀ s ∈ L, s ∈ cl) :
    KPCloses B T cl (QS.init L) ↔
      ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ L, I.satS s x := by
  constructor
  · exact p_unsat_of_closes hT
  · intro hunsat
    rcases kp_decide hB hcl (QAll.init (T := T) hL) with h | ⟨S', hr, hf, hnc, hq⟩
    · exact h
    · obtain ⟨D, I, hO, x, hx, _⟩ :=
        qmodel_of_complete hq (pcomplete_of_final hBK hnc hf) hnc hshiq hsimple hch hcomp
      have hroot := (PReach.root_label hB hcl hr (QAll.init hL)).1
      exact absurd ⟨D, I, hO, x, fun s hs => hx s (hroot (by simp [QS.init, hs]))⟩ hunsat

/-- **Exact SHIQ subsumption for the priority search.** -/
theorem p_subsumption_exact (hB : BAnc B T) (hBK : BSub B T) {O : XTBox} (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {a b : Nat} (ha : (⟨.atom a, false⟩ : XS) ∈ cl) (hb : (⟨.atom b, true⟩ : XS) ∈ cl) :
    KPCloses B T cl (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.sat (.atom a) x → I.sat (.atom b) x := by
  rw [p_closes_iff_unsat hB hBK hT hcomp hch hcl hshiq hsimple (by
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)]
  constructor
  · intro h D I hO x hx
    by_contra hnb
    exact h ⟨D, I, hO, x, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> simpa⟩
  · rintro h ⟨D, I, hO, x, hx⟩
    have h1 := hx ⟨.atom a, false⟩ (by simp)
    have h2 := hx ⟨.atom b, true⟩ (by simp)
    simp at h1 h2
    exact h2 (h D I hO x h1)

/-- **The port's blocking on SHIQ, against OWL.**  For every SHIQ TBox, the
search that blocks only by Konclude's optimized test against ancestors and
follows the port's priorities terminates on `A ⊓ ¬B` over the TOP encoding,
and closes exactly when `A ⊑ B` is entailed under the OWL 2 direct
semantics. -/
theorem kprio_subsumption_owl {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) (a b : Nat) :
    WellFounded (fun S' S => QAll (xtop O) (xcl (xtop O) [.atom a, .atom b]) S ∧
      KPNext (kB (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b]) S S') ∧
    (KPCloses (kB (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) := by
  obtain ⟨h1, h2⟩ := shiq_frag_cl hO a b
  refine ⟨pnext_wellFounded (kB_anc _) (xcl_closed _ _), ?_⟩
  rw [p_subsumption_exact (kB_anc _) (kB_sub _) (xtop_sound O) (xtop_complete O) (by simp [xtop, hO.1]) (xcl_closed _ _)
    h1 h2 (xcl_base (by simp [xbase]) _) (xcl_base (by simp [xbase]) _)]
  exact x_entails_iff_owl hcn hrn hinm O a b

end ContextCalculus.KoncludeHT
