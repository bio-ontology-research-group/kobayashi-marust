import ContextCalculus.KoncludeHT.NTerm
import ContextCalculus.KoncludeHT.NFrag

/-!
# The port's lazy new-nominal step and the port's search relation

Konclude's port does not use Horrocks–Sattler's NN rule (guess `m ≤ n` new
nominals and add `≤m R.C`).  Its NN step (`completion/u08.rs`,
`ht_apply_nn_rule`, Konclude's lazy new nominals) moves every blockable
`R`-candidate with `C` of a nominal `x` carrying `≤n R.C` into a fresh
nominal node and leaves the identification of the new nominals to the
ordinary `≤` merge branching; for an unqualified `≤1` (functional) it makes
one fresh nominal successor and merges all candidates into it.

Model.  One conversion is `NS.convert`: a fresh nominal position `p` is
created as an `R`-neighbour of `x` with `C` (`mkN`), and the candidate `y`
is merged into it (its subtree is pruned, its edges and label move to `p`).
The port's step converts all candidates at once and then merges; that is a
sequence of single conversions and ordinary `≤` merges (blockable into
nominal, nominal into nominal), so every port run is a run of the relation
below, which applies one conversion per step.

`PStep` (the port's rule relation) is `NStep` without the HS NN rule plus
the conversion.  Results:

* soundness (`PStep.sound`, `PCloses.no_realization`): the conversion keeps
  the model element of `y` (it renames the node);
* the invariant (`PStep.ninv`), so reachable states meet `NInv`;
* a complete `PStep` state is complete for `NStep` (`pcomplete_ncomplete`:
  wherever the NN rule applies a conversion applies), so the model
  construction of `NDecide` applies to the port's finished states;
* dichotomy wherever the clash-free relation terminates (`p_decide`), and
  exact consistency against OWL given termination (`owl_port_exact`);
* any strategy that, wherever a rule applies, applies some whole rule
  instance (all its branches) keeps the dichotomy (`PStrategy`,
  `strat_decide`); the port's per-node priority order is such a strategy;
* termination within a nominal budget (`pnextB_acc`, `pnextC_acc_of_bound`):
  every step either converts (and creates one nominal position) or lowers
  the measure of `NTerm`; without `≤` no conversion fires and the port's
  search terminates under every strategy (`pnextC_acc_noAtMost`,
  `owl_port_exact_noCount`).

What is not proved: a bound on the conversions for inputs with `≤` (see
`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, section 6).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S S' : NS}

/-- One lazy-nominal conversion: the candidate `y` becomes the fresh nominal
position `p`, an `r`-neighbour of `x` with `c`. -/
def NS.convert (S : NS) (x : QNode) (r : Role) (c : XC) (y p : QNode) : NS :=
  (S.mkN x r ⟨c, false⟩ [p]).merge y p

/-- The port's rule relation: every rule of `NStep` except the HS NN rule
(the steps that keep the created nominal positions), and the lazy
conversion of a blockable lateral candidate of a nominal with `≤`. -/
inductive PStep (T : XTerm) (cl : List XS) (S : NS) : List NS → Prop
  | base {Gs : List NS} : NStep T cl S Gs → (∀ S' ∈ Gs, nomC S' = nomC S) → PStep T cl S Gs
  | lazyNN {x y s n r c p} : x ∈ S.alive → x.length = 1 → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → 2 ≤ y.length → y.dropLast ≠ x →
      (⟨c, false⟩ : XS) ∈ S.label y → p.length = 1 → p ∉ S.created →
      PStep T cl S [S.convert x r c y p]

inductive PCloses (T : XTerm) (cl : List XS) : NS → Prop
  | clash {S : NS} : S.Clash T.rias → PCloses T cl S
  | step {S : NS} {Gs : List NS} : PStep T cl S Gs → (∀ S' ∈ Gs, PCloses T cl S') →
      PCloses T cl S

def PNext (T : XTerm) (cl : List XS) (S S' : NS) : Prop := ∃ Gs, PStep T cl S Gs ∧ S' ∈ Gs

def PNextC (T : XTerm) (cl : List XS) (S S' : NS) : Prop := ¬ S.Clash T.rias ∧ PNext T cl S S'

def PComplete (T : XTerm) (cl : List XS) (S : NS) : Prop := ¬ ∃ Gs, PStep T cl S Gs

def POpens (T : XTerm) (cl : List XS) (S : NS) : Prop :=
  ∃ S', Relation.ReflTransGen (PNextC T cl) S S' ∧ PComplete T cl S' ∧ ¬ S'.Clash T.rias

/-! ## Soundness -/

section Sound

variable {D : Type}

theorem convert_sound {I : XInterp D} {f : QNode → D} (h0 : S.Inv0) (hH : ∀ a ∈ T.rias, I.modelsRIA a)
    (hR : S.Realizes I f) {x y p : QNode} {r : Role} {c : XC} (hnb : S.Nbr T.rias x r y)
    (hc : (⟨c, false⟩ : XS) ∈ S.label y) (hp : p.length = 1) (hpc : p ∉ S.created) :
    ∃ f', (S.convert x r c y p).Realizes I f' := by
  have hx := hnb.1
  have hy := hnb.2.1
  obtain ⟨f', hR', hold, hval⟩ := hR.mkN' (r := r) (fl := ⟨c, false⟩) (ps := [p]) (ws := [f y]) h0 hx
    (by simpa using hpc) (by intro v hv h; simp at hv; subst hv; simp [h] at hp)
    (by simp) (by simp) (by
      intro w hw; simp at hw; subst hw
      exact ⟨hR.nbr hH hnb, hR.1 y hy _ hc⟩)
  refine ⟨f', hR'.merge (mkN_alive.2 (Or.inl hy)) (mkN_alive.2 (Or.inr (by simp))) ?_⟩
  rw [hold y (h0.aliveC hy), hval p (by simp)]
  simp

theorem PStep.sound {Gs : List NS} (h : PStep T cl S Gs) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' := by
  cases h with
  | base h _ => exact h.sound h0 I hI hR
  | lazyNN _ _ _ _ hnb _ _ hc hp hpc =>
      obtain ⟨f', hf'⟩ := convert_sound h0 hI.2.2.1 hR hnb hc hp hpc
      exact ⟨_, List.mem_singleton_self _, f', hf'⟩

theorem PStep.inv0 {Gs : List NS} (h : PStep T cl S Gs) (h0 : S.Inv0) : ∀ S' ∈ Gs, S'.Inv0 := by
  cases h with
  | base h _ => exact h.inv0 h0
  | @lazyNN x y s n r c p hx _ _ _ hnb _ _ _ hp _ =>
      intro S' hS'
      simp at hS'; subst hS'
      have h1 := h0.mkN (h0.aliveC hx) r ⟨c, false⟩ (ps := [p]) (by
        intro v hv q k hq hq'
        simp at hv; subst hv; rw [hq] at hp; simp at hp; exact absurd hp hq')
      refine h1.merge ?_ ?_
      · simp only [NS.mkN, NS.addE, NS.mk0]; exact Finset.mem_union_left _ (h0.aliveC hnb.2.1)
      · simp [NS.mkN, NS.addE, NS.mk0]

end Sound

theorem PCloses.no_realization {D : Type} (h : PCloses T cl S) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) (f : QNode → D) : ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI.2.2.1 hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR'⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

/-- **Soundness of the port's search.**  A closed search over the initial
state of an ABox proves that TBox and ABox have no model. -/
theorem p_inconsistent_of_closes {O : XTBox} (hT : XSound T O)
    (h : PCloses T cl (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A := by
  rintro ⟨D, I, hO, hA⟩
  exact h.no_realization (NS.Inv0.init A inds) I (hT D I hO) _ (NS.init_realizes hA)

/-! ## The invariant -/

theorem PStep.ninv (hcl : NClosed T cl) {Gs : List NS} (h : PStep T cl S Gs)
    (hI : NInv cl inds A S) : ∀ S' ∈ Gs, NInv cl inds A S' := by
  cases h with
  | base h _ => exact h.ninv hcl hI
  | @lazyNN x y s n r c p hx _ hs hpart hnb hy2 _ _ hp hpc =>
      intro S' hS'
      simp at hS'; subst hS'
      have hc := hcl.toXClosed
      have hlab := hI.labels x hx s hs
      have hI' := hI.mkN (r := r) (fl := ⟨c, false⟩) (ps := [p]) hx (by simpa using hpc)
        (hc.choose _ hlab _ _ _ hpart).1 (hcl.selfAtMost _ hlab _ _ _ hpart)
        (by intro v hv; simp at hv; subst hv; exact Or.inr hp)
      refine hI'.merge (mkN_alive.2 (Or.inl hnb.2.1)) (mkN_alive.2 (Or.inr (by simp)))
        (fun hpre => by have := hpre.length_le; omega) (fun h => by omega) (fun _ => Or.inl hp)

theorem PReach.ninv (hcl : NClosed T cl) {S S' : NS}
    (h : Relation.ReflTransGen (PNext T cl) S S') (hI : NInv cl inds A S) : NInv cl inds A S' := by
  induction h with
  | refl => exact hI
  | tail _ hn ih => obtain ⟨Gs, hs, hm⟩ := hn; exact hs.ninv hcl ih _ hm

theorem pnextC_reach {S S' : NS} (h : Relation.ReflTransGen (PNextC T cl) S S') :
    Relation.ReflTransGen (PNext T cl) S S' :=
  h.mono fun _ _ h => h.2

/-! ## Finished port states are finished for `NStep` -/

/-- Every `NStep` keeps the created nominal positions, except the NN rule,
whose premises give a conversion candidate. -/
theorem NStep.keep_or_nn {Gs : List NS} (hI : NInv cl inds A S) (h : NStep T cl S Gs) :
    (∀ S' ∈ Gs, nomC S' = nomC S) ∨
      ∃ x y s n r c, x ∈ S.alive ∧ x.length = 1 ∧ s ∈ S.label x ∧
        s.atMostPart = some (n, r, c) ∧ S.Nbr T.rias x r y ∧ 2 ≤ y.length ∧ y.dropLast ≠ x ∧
        (⟨c, false⟩ : XS) ∈ S.label y := by
  cases h with
  | @nn x y s n r c g hx hl hs hp hnb hy2 hyx hc _ _ =>
      exact Or.inr ⟨x, y, s, n, r, c, hx, hl, hs, hp, hnb, hy2, hyx, hc⟩
  | not => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | and => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | and₂ => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | or => exact Or.inl fun S' hS' => by simp at hS'; rcases hS' with rfl | rfl <;> rfl
  | all => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | allTrans => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | rule => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | domain => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl
  | choose => exact Or.inl fun S' hS' => by simp at hS'; rcases hS' with rfl | rfl <;> rfl
  | @gen x s n r f g hx _ _ _ _ _ =>
      refine Or.inl fun S' hS' => ?_
      simp at hS'; subst hS'
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hlen : ∀ p ∈ genPosG x (cl.idxOf s) g n, p.length ≠ 1 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp
        have := List.length_pos_of_ne_nil hxn
        simp; omega
      exact congrArg Finset.card (nomC_union hlen S.created)
  | merge _ _ _ _ _ _ _ _ _ honly =>
      refine Or.inl fun S' hS' => ?_
      obtain ⟨y, -, z, -, -, -, -, rfl⟩ := honly S' hS'
      rfl
  | nom => exact Or.inl fun S' hS' => by simp at hS'; subst hS'; rfl

theorem exists_fresh_nominal (C : Finset QNode) : ∃ p : QNode, p.length = 1 ∧ p ∉ C := by
  obtain ⟨g, hg⟩ := exists_fresh_nn C [] 0 1
  have hm : [Nat.pair (Nat.pair (Nat.pair (([] : QNode).headD 0) 0) g + 1) 0] ∈ nnPos [] 0 g 1 :=
    nnPos_mem.2 ⟨0, Nat.zero_lt_one, rfl⟩
  exact ⟨_, nnPos_shape hm, hg _ hm⟩

/-- A state where no port rule applies is complete for `NStep`: wherever
the HS NN rule applies, a conversion applies. -/
theorem pcomplete_ncomplete (hI : NInv cl inds A S) (h : PComplete T cl S) : NComplete T cl S := by
  rintro ⟨Gs, hs⟩
  rcases hs.keep_or_nn hI with hk | ⟨x, y, s, n, r, c, hx, hl, hs', hp, hnb, hy2, hyx, hc⟩
  · exact h ⟨Gs, .base hs hk⟩
  · obtain ⟨p, hp1, hpc⟩ := exists_fresh_nominal S.created
    exact h ⟨_, .lazyNN hx hl hs' hp hnb hy2 hyx hc hp1 hpc⟩

/-! ## Dichotomy -/

/-- **Dichotomy for the port's search**: wherever the clash-free relation
terminates, the search closes or reaches a complete clash-free state. -/
theorem p_decide (h : Acc (fun S' S => PNextC T cl S S') S) : PCloses T cl S ∨ POpens T cl S := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (PCloses.clash hc)
      by_cases hcomp : PComplete T cl S
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hcomp, hc⟩
      obtain ⟨Gs, hs⟩ := not_not.1 hcomp
      by_cases hall : ∀ S' ∈ Gs, PCloses T cl S'
      · exact Or.inl (PCloses.step hs hall)
      push Not at hall
      obtain ⟨S', hS', hno⟩ := hall
      rcases ih S' ⟨hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hcomp', hc'⟩
      · exact absurd h' hno
      · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hc, Gs, hs, hS'⟩ hr, hcomp', hc'⟩

/-! ## Strategies

A strategy picks, in each clash-free state where some port rule applies, a
whole rule instance (all its branches); it may restrict which instance (the
port's per-node priority order: nominal 7, unqualified `≤1` 5.5, `≥` 5,
`∃` 4, `≤` 3, with the lazy NN step inside `≤`).  It may not stop early. -/

structure PStrategy (T : XTerm) (cl : List XS) (St : NS → List NS → Prop) : Prop where
  sub : ∀ S Gs, St S Gs → PStep T cl S Gs
  total : ∀ S, ¬ S.Clash T.rias → (∃ Gs, PStep T cl S Gs) → ∃ Gs, St S Gs

def StNextC (T : XTerm) (St : NS → List NS → Prop) (S S' : NS) : Prop :=
  ¬ S.Clash T.rias ∧ ∃ Gs, St S Gs ∧ S' ∈ Gs

/-- A strategy's runs are port runs, so termination of the port's
clash-free relation gives termination of every strategy. -/
theorem strat_acc {St : NS → List NS → Prop} (hSt : PStrategy T cl St)
    (h : Acc (fun S' S => PNextC T cl S S') S) : Acc (fun S' S => StNextC T St S S') S := by
  induction h with
  | intro S _ ih =>
      exact Acc.intro S fun S' ⟨hc, Gs, hs, hm⟩ => ih S' ⟨hc, Gs, hSt.sub S Gs hs, hm⟩

/-- **Dichotomy under a strategy**: closes (every branch of the chosen
instances), or reaches a state where no port rule applies. -/
theorem strat_decide {St : NS → List NS → Prop} (hSt : PStrategy T cl St)
    (h : Acc (fun S' S => StNextC T St S S') S) :
    PCloses T cl S ∨ ∃ S', Relation.ReflTransGen (PNextC T cl) S S' ∧ PComplete T cl S' ∧
      ¬ S'.Clash T.rias := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (PCloses.clash hc)
      by_cases hcomp : PComplete T cl S
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hcomp, hc⟩
      obtain ⟨Gs, hs⟩ := hSt.total S hc (not_not.1 hcomp)
      by_cases hall : ∀ S' ∈ Gs, PCloses T cl S'
      · exact Or.inl (PCloses.step (hSt.sub S Gs hs) hall)
      push Not at hall
      obtain ⟨S', hS', hno⟩ := hall
      rcases ih S' ⟨hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hcomp', hc'⟩
      · exact absurd h' hno
      · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hc, Gs, hSt.sub S Gs hs, hS'⟩ hr,
          hcomp', hc'⟩

/-! ## Termination within a nominal budget -/

theorem convert_created {x y p : QNode} {r : Role} {c : XC} :
    (S.convert x r c y p).created = S.created ∪ {p} := by
  simp [NS.convert, NS.merge, NS.merge0, NS.mkN, NS.addE, NS.mk0]

theorem convert_nomC {x y p : QNode} {r : Role} {c : XC} (hp : p.length = 1) (hpc : p ∉ S.created) :
    nomC (S.convert x r c y p) = nomC S + 1 := by
  unfold nomC
  rw [convert_created, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.filter_singleton, if_pos hp, Finset.card_singleton]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_singleton] at hv hv'
    exact hpc (hv'.1 ▸ hv.1)

theorem PStep.measure (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    {Gs : List NS} (h : PStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) :
    NDepthOK cl S' ∧ (nomC S' = nomC S → nμ cl T.rias S' < nμ cl T.rias S) ∧
      (nomC S' = nomC S ∨ nomC S' = nomC S + 1) := by
  cases h with
  | base h hk =>
      obtain ⟨h1, h2⟩ := h.measure hcl hI hD hS' hnc
      exact ⟨h1, h2, Or.inl (hk S' hS')⟩
  | lazyNN _ _ _ _ _ _ _ _ hp hpc =>
      simp at hS'; subst hS'
      refine ⟨fun v hv => ?_, fun he => by rw [convert_nomC hp hpc] at he; omega,
        Or.inr (convert_nomC hp hpc)⟩
      simp only [NS.convert] at hv
      rcases mkN_alive.1 (merge_alive.1 hv).1 with hv | hv
      · exact hD v hv
      · simp at hv; subst hv; rw [hp]; unfold nDepth; omega

/-- A clash-free port step that keeps at most `B` created nominal positions. -/
def PNextB (T : XTerm) (cl : List XS) (B : Nat) (S S' : NS) : Prop :=
  PNextC T cl S S' ∧ nomC S' ≤ B

theorem pnextB_acc_aux (hcl : NClosed T cl) (B : Nat) :
    ∀ k μ S, B - nomC S = k → nμ cl T.rias S = μ → NInv cl inds A S → NDepthOK cl S →
      Acc (fun S' S => PNextB T cl B S S') S := by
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
  obtain ⟨hD', hlt, hcases⟩ := hs.measure hcl hI hD hmem hnc
  have hI' := hs.ninv hcl hI S' hmem
  rcases hcases with he | he
  · exact ihμ _ (hμ ▸ hlt he) S' (by omega) rfl hI' hD'
  · exact ihk _ (by omega) _ S' rfl rfl hI' hD'

/-- **Termination of the port's search within a nominal budget.** -/
theorem pnextB_acc (hcl : NClosed T cl) (B : Nat) (hI : NInv cl inds A S)
    (hD : NDepthOK cl S) : Acc (fun S' S => PNextB T cl B S S') S :=
  pnextB_acc_aux hcl B _ _ S rfl rfl hI hD

/-- **Termination of the port's clash-free search, given a bound on the
nominal positions of the reachable states.** -/
theorem pnextC_acc_of_bound (hcl : NClosed T cl) {S₀ : NS} (hI : NInv cl inds A S₀)
    (hD : NDepthOK cl S₀) {B : Nat}
    (hB : ∀ S, Relation.ReflTransGen (PNextC T cl) S₀ S → nomC S ≤ B) :
    Acc (fun S' S => PNextC T cl S S') S₀ := by
  suffices ∀ S, Acc (fun S' S => PNextB T cl B S S') S →
      Relation.ReflTransGen (PNextC T cl) S₀ S → Acc (fun S' S => PNextC T cl S S') S from
    this S₀ (pnextB_acc hcl B hI hD) Relation.ReflTransGen.refl
  intro S hacc
  induction hacc with
  | intro S _ ih =>
      intro hr
      refine Acc.intro S fun S' hS' => ?_
      have hr' := hr.tail hS'
      exact ih S' ⟨hS', hB S' hr'⟩ hr'

theorem PStep.nomC_noAtMost (hno : ∀ s ∈ cl, s.atMostPart = none) (hI : NInv cl inds A S)
    {Gs : List NS} (h : PStep T cl S Gs) : ∀ S' ∈ Gs, nomC S' = nomC S := by
  cases h with
  | base _ hk => exact hk
  | lazyNN hx _ hs hp =>
      rw [hno _ (hI.labels _ hx _ hs)] at hp; cases hp

/-- **Termination of the port's search without `≤`**, under every
strategy. -/
theorem pnextC_acc_noAtMost (hcl : NClosed T cl) (hno : ∀ s ∈ cl, s.atMostPart = none)
    {S₀ : NS} (hI : NInv cl inds A S₀) (hD : NDepthOK cl S₀) :
    Acc (fun S' S => PNextC T cl S S') S₀ := by
  refine pnextC_acc_of_bound hcl hI hD (B := nomC S₀) fun S hr => ?_
  suffices nomC S = nomC S₀ ∧ NInv cl inds A S from this.1.le
  induction hr with
  | refl => exact ⟨rfl, hI⟩
  | tail _ hst ih =>
      obtain ⟨-, Gs, hs, hmem⟩ := hst
      exact ⟨(hs.nomC_noAtMost hno ih.2 _ hmem).trans ih.1, hs.ninv hcl ih.2 _ hmem⟩

/-! ## Exact consistency against OWL -/

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem owl_p_consistent {O : XTBox} {i₀ : Nat}
    (hi₀ : i₀ ∈ inds) (hside : NSide (xtop O) cl inds A) (hch : O.chains = [])
    (hreach : Relation.ReflTransGen (PNext (xtop O) cl) (NS.init A inds) S)
    (hcomp : PComplete (xtop O) cl S) (hnc : ¬ S.Clash (xtop O).rias) :
    ¬ OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro hinc
  have hI := PReach.ninv (inds := inds) (A := A) hside.closed hreach
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, hO, hA, hx⟩ := nmodel_of_complete hI (pcomplete_ncomplete hI hcomp) hnc hi₀
    hside.noW hside.selfS hside.simple hside.nom hch (xtop_complete O)
    (fun p hp => (hside.types p hp).1) (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩)
    hside.diff
  have ha := (hI.indA i₀ hi₀)
  obtain ⟨d, -⟩ := hx _ ha.1 (NS.not_blk_short (by omega))
  exact @hinc OWL.DatatypeMap.trivial D ⟨d⟩ _ (xtoOWL_modelA hcn hrn hinm I d hO hA)

theorem owl_p_inconsistent {O : XTBox} (h : PCloses (xtop O) cl (NS.init A inds)) :
    OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro Dm Domain _ J hJ
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  exact p_inconsistent_of_closes (xtop_sound O) h ⟨Domain, _, h1, h2⟩

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency for the port's search, given
termination.** -/
theorem owl_port_exact {O : XTBox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hacc : Acc (fun S' S => PNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds)) :
    PCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A) := by
  constructor
  · exact owl_p_inconsistent
  · intro hinc
    rcases p_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exact absurd hinc (owl_p_consistent hcn hrn hinm hi₀
        (nside_frag hO hE htypes hroles hdiff) hO.1 (pnextC_reach hr) hc hnc)

include hcn hrn hinm in
/-- **The port's search without number restrictions, unconditionally**: it
terminates from the initial state under every strategy and closes exactly
when TBox plus ABox are OWL-inconsistent. -/
theorem owl_port_exact_noCount {O : XTBox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.NoCount)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) :
    (Acc (fun S' S => PNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds)) ∧
    (PCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have hside := nside_frag (E := E) hO hE htypes hroles hdiff
  have hacc := pnextC_acc_noAtMost hside.closed (nclFrag_noAtMost hnoO hnoE)
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
    (init_depthOK inds A)
  exact ⟨hacc, owl_port_exact hcn hrn hinm hO hE htypes hroles hdiff hi₀ hacc⟩

end ToOWL

end

end ContextCalculus.KoncludeHT
