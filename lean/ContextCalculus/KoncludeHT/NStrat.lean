import ContextCalculus.KoncludeHT.NLazy

/-!
# The strategy-restricted new-nominal step (`RStep`)

The lazy NN step of `NLazy` (`PStep.lazyNN`) converts every blockable
lateral candidate of a nominal into a fresh nominal, again and again; the
random search (proof doc, section 7) found inputs on which the port does
this tens of thousands of times.  This file defines the restricted
relation that the changed port is meant to follow and proves that it keeps
soundness, the invariant, the link to the model construction and the
dichotomy; termination is reduced to the conversion bound as for `PStep`.

The restricted new-nominal step `RStep.ni` (Motik–Shearer–Horrocks' NI rule
in the lazy form): at a nominal `x` with `≤n r.c` and a blockable lateral
`r`-neighbour `y` with `c`, branch over

* merging `y` into a nominal `r`-neighbour `z` of `x` with `c` whose level is
  at most one above the level of `x` (`NIW`), not known to differ from `y`;
* converting `y` into a fresh nominal at the canonical position
  `niPos x k i` (`k` the closure index of the `≤`), made unequal to every
  such `z` (`convertW`).

So candidates of `x` only ever go into `x`'s own new nominals or into
nominals of level at most `level x + 1`, and each new nominal of `(x, k)` is
unequal to the earlier ones (the earlier ones or their heirs are among the
`z`): with `≤n` at `x`, more than `n` conversions at `(x, k)` clash.  This
is the "at most one set of new nominals per (nominal, `≤`)" restriction in
the only form that keeps the finished states complete (a plain "convert
once, then stop" leaves later candidates neither converted nor merged).

Further restrictions: the `≤` merge at a nominal never takes a blockable
lateral candidate (the NI step handles it, as the NN step has priority over
`≤` at the same nominal in Horrocks–Sattler), and a nominal is merged only
into a nominal of no higher level.  Levels are read off the position
(`nlvl`): ABox individuals are level 0, `niPos x k i` is one above `x`.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S S' : NS}

/-! ## Levels and canonical positions -/

/-- The level of a nominal code: `Nat.pair 0 i` (an individual) is level 0,
`Nat.pair (Nat.pair h k + 1) i` is one above the code `h`. -/
def lvlN (m : Nat) : Nat :=
  if h : (Nat.unpair m).1 = 0 then 0 else
    have : (Nat.unpair ((Nat.unpair m).1 - 1)).1 < m := by
      have h1 := Nat.unpair_left_le ((Nat.unpair m).1 - 1)
      have h2 := Nat.unpair_left_le m
      omega
    lvlN (Nat.unpair ((Nat.unpair m).1 - 1)).1 + 1

/-- The level of a position (meaningful for nominal positions). -/
def nlvl (v : QNode) : Nat := lvlN (v.headD 0)

/-- The canonical position of the `i`-th new nominal of `x` for the `≤`
with closure index `k`. -/
def niPos (x : QNode) (k i : Nat) : QNode := [Nat.pair (Nat.pair (x.headD 0) k + 1) i]

theorem niPos_length (x : QNode) (k i : Nat) : (niPos x k i).length = 1 := rfl

theorem nlvl_niPos (x : QNode) (k i : Nat) : nlvl (niPos x k i) = nlvl x + 1 := by
  unfold nlvl niPos
  simp only [List.headD_cons]
  rw [lvlN]
  simp [Nat.unpair_pair]

theorem nlvl_indPos (i : Nat) : nlvl (indPos i) = 0 := by
  unfold nlvl indPos
  simp only [List.headD_cons]
  rw [lvlN]; simp [Nat.unpair_pair]

theorem niPos_inj {x : QNode} {k i j : Nat} (h : niPos x k i = niPos x k j) : i = j := by
  unfold niPos at h
  have := congrArg (fun l => (Nat.unpair (l.headD 0)).2) h
  simpa [Nat.unpair_pair] using this

theorem exists_fresh_niPos (C : Finset QNode) (x : QNode) (k : Nat) :
    ∃ i, niPos x k i ∉ C := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (niPos x k) := fun i j hij => niPos_inj hij
  have hsub : (Finset.range (C.card + 1)).image (niPos x k) ⊆ C := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact h i
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  omega

/-! ## The restricted step -/

/-- The merge targets and the inequality partners of the NI step at `x`:
nominal `r`-neighbours with `c` of level at most one above `x`. -/
def NS.NIW (H : List RIA) (S : NS) (x : QNode) (r : Role) (c : XC) (z : QNode) : Prop :=
  S.Nbr H x r z ∧ (⟨c, false⟩ : XS) ∈ S.label z ∧ z.length = 1 ∧ nlvl z ≤ nlvl x + 1

/-- Add the inequalities `p ≠ z` for `z ∈ ws`. -/
def NS.addNeq (S : NS) (p : QNode) (ws : List QNode) : NS :=
  { S with neq := S.neq ∪ (ws.map fun z => (p, z)).toFinset }

/-- Convert `y` into the fresh nominal `p` (an `r`-neighbour of `x` with
`c`), unequal to every node of `ws`. -/
def NS.convertW (S : NS) (x : QNode) (r : Role) (c : XC) (y p : QNode) (ws : List QNode) : NS :=
  ((S.mkN x r ⟨c, false⟩ [p]).addNeq p ws).merge y p

/-- The strategy-restricted port relation. -/
inductive RStep (T : XTerm) (cl : List XS) (S : NS) : List NS → Prop
  /-- Every rule that neither merges nor creates nominals. -/
  | base {Gs : List NS} : NStep T cl S Gs → (∀ S' ∈ Gs, NExt S S' ∧ nomC S' = nomC S) →
      RStep T cl S Gs
  /-- The `≤` merge, without blockable lateral candidates at a nominal, and
  merging a nominal only into a nominal of no higher level. -/
  | merge {x s n r c} {ys : List QNode} {Gs : List NS} : x ∈ S.alive → ¬ S.Ind x →
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (x.length = 1 → ∀ y ∈ ys, 2 ≤ y.length → y.dropLast = x) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z →
        (CanMerge x y z ∧ (y.length = 1 → nlvl z ≤ nlvl y) ∧ S.merge y z ∈ Gs) ∨
        (CanMerge x z y ∧ (z.length = 1 → nlvl y ≤ nlvl z) ∧ S.merge z y ∈ Gs)) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ CanMerge x y z ∧
        (y.length = 1 → nlvl z ≤ nlvl y) ∧ S' = S.merge y z) →
      RStep T cl S Gs
  /-- The nominal rule (its target is an individual, level 0). -/
  | nom {x i} : x ∈ S.alive → ¬ S.Ind x → (⟨.nom i, false⟩ : XS) ∈ S.label x →
      S.ind i ∈ S.alive → x ≠ S.ind i → RStep T cl S [S.merge x (S.ind i)]
  /-- The restricted new-nominal step. -/
  | ni {x y s n r c i} {ms ws : List QNode} : x ∈ S.alive → x.length = 1 → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → 2 ≤ y.length → y.dropLast ≠ x →
      (⟨c, false⟩ : XS) ∈ S.label y →
      (∀ z, z ∈ ms ↔ S.NIW T.rias x r c z ∧ ¬ S.Neq y z) →
      (∀ z, z ∈ ws ↔ S.NIW T.rias x r c z) →
      niPos x (cl.idxOf s) i ∉ S.created →
      RStep T cl S (ms.map (S.merge y) ++ [S.convertW x r c y (niPos x (cl.idxOf s) i) ws])

def RNextC (T : XTerm) (cl : List XS) (S S' : NS) : Prop :=
  ¬ S.Clash T.rias ∧ ∃ Gs, RStep T cl S Gs ∧ S' ∈ Gs

def RComplete (T : XTerm) (cl : List XS) (S : NS) : Prop := ¬ ∃ Gs, RStep T cl S Gs

inductive RCloses (T : XTerm) (cl : List XS) : NS → Prop
  | clash {S : NS} : S.Clash T.rias → RCloses T cl S
  | step {S : NS} {Gs : List NS} : RStep T cl S Gs → (∀ S' ∈ Gs, RCloses T cl S') →
      RCloses T cl S

/-- The `≤` merge and the nominal rule of `RStep` are `NStep`s. -/
theorem RStep.merge_nstep {x s n r c} {ys : List QNode} {Gs : List NS} (hx : x ∈ S.alive)
    (hi : ¬ S.Ind x) (hs : s ∈ S.label x) (hp : s.atMostPart = some (n, r, c)) (hnd : ys.Nodup)
    (hl : ys.length = n + 1) (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)
    (hex : ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z)
    (hcov : ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z →
        (CanMerge x y z ∧ (y.length = 1 → nlvl z ≤ nlvl y) ∧ S.merge y z ∈ Gs) ∨
        (CanMerge x z y ∧ (z.length = 1 → nlvl y ≤ nlvl z) ∧ S.merge z y ∈ Gs))
    (honly : ∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ CanMerge x y z ∧
        (y.length = 1 → nlvl z ≤ nlvl y) ∧ S' = S.merge y z) : NStep T cl S Gs :=
  .merge hx hi hs hp hnd hl hall hex
    (fun y hy z hz hyz hn => (hcov y hy z hz hyz hn).imp (fun h => ⟨h.1, h.2.2⟩)
      (fun h => ⟨h.1, h.2.2⟩))
    (fun S' hS' => by
      obtain ⟨y, hy, z, hz, hyz, hn, hc, -, he⟩ := honly S' hS'
      exact ⟨y, hy, z, hz, hyz, hn, hc, he⟩)

/-! ## Soundness -/

section Sound

variable {D : Type}

theorem NS.Realizes.addNeq {I : XInterp D} {f : QNode → D} (hR : S.Realizes I f) {p : QNode}
    {ws : List QNode} (hw : ∀ z ∈ ws, z ∈ S.alive → p ∈ S.alive → f p ≠ f z) :
    (S.addNeq p ws).Realizes I f := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_, hR.2.2.2.2⟩
  intro q hq h1 h2
  simp only [NS.addNeq, Finset.mem_union, List.mem_toFinset, List.mem_map] at hq
  rcases hq with hq | ⟨z, hz, rfl⟩
  · exact hR.2.2.2.1 q hq h1 h2
  · exact hw z hz h2 h1

theorem convertW_sound {I : XInterp D} {f : QNode → D} (h0 : S.Inv0)
    (hH : ∀ a ∈ T.rias, I.modelsRIA a) (hR : S.Realizes I f) {x y p : QNode} {r : Role} {c : XC}
    {ws : List QNode} (hnb : S.Nbr T.rias x r y) (hc : (⟨c, false⟩ : XS) ∈ S.label y)
    (hp : p.length = 1) (hpc : p ∉ S.created)
    (hw : ∀ z ∈ ws, z ∈ S.alive ∧ f y ≠ f z) :
    ∃ f', (S.convertW x r c y p ws).Realizes I f' := by
  have hx := hnb.1
  have hy := hnb.2.1
  obtain ⟨f', hR', hold, hval⟩ := hR.mkN' (r := r) (fl := ⟨c, false⟩) (ps := [p]) (ws := [f y]) h0 hx
    (by simpa using hpc) (by intro v hv h; simp at hv; subst hv; simp [h] at hp)
    (by simp) (by simp) (by
      intro w hw; simp at hw; subst hw
      exact ⟨hR.nbr hH hnb, hR.1 y hy _ hc⟩)
  have hfp : f' p = f y := by rw [hval p (by simp)]; simp
  have hR'' := hR'.addNeq (p := p) (ws := ws) (by
    intro z hz _ _
    rw [hfp, hold z (h0.aliveC (hw z hz).1)]
    exact (hw z hz).2)
  refine ⟨f', hR''.merge
    (show y ∈ ((S.mkN x r ⟨c, false⟩ [p]).addNeq p ws).alive from
      (mkN_alive (S := S) (x := x) (r := r) (fl := ⟨c, false⟩)).2 (Or.inl hy))
    (show p ∈ ((S.mkN x r ⟨c, false⟩ [p]).addNeq p ws).alive from
      (mkN_alive (S := S) (x := x) (r := r) (fl := ⟨c, false⟩)).2 (Or.inr (by simp)))
    ?_⟩
  rw [hold y (h0.aliveC hy), hfp]

theorem RStep.sound {Gs : List NS} (h : RStep T cl S Gs) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' := by
  cases h with
  | base h _ => exact h.sound h0 I hI hR
  | merge hx hi hs hp hnd hl hall _ hex hcov honly =>
      exact (RStep.merge_nstep (cl := cl) hx hi hs hp hnd hl hall hex hcov honly).sound h0 I hI hR
  | nom hx hi hn hia hne => exact (NStep.nom (T := T) (cl := cl) hx hi hn hia hne).sound h0 I hI hR
  | @ni x y s n r c i ms ws hx hl hs hp hnb hy2 hyx hc hms hws hpc =>
      by_cases hex : ∃ z, S.NIW T.rias x r c z ∧ f y = f z
      · obtain ⟨z, hz, hfz⟩ := hex
        have hnq : ¬ S.Neq y z := by
          intro hn
          rcases hn with hn | hn
          · exact hR.2.2.2.1 _ hn hnb.2.1 hz.1.2.1 hfz
          · exact hR.2.2.2.1 _ hn hz.1.2.1 hnb.2.1 hfz.symm
        refine ⟨S.merge y z, List.mem_append_left _ (List.mem_map.2 ⟨z, (hms z).2 ⟨hz, hnq⟩, rfl⟩),
          f, hR.merge hnb.2.1 hz.1.2.1 hfz⟩
      · push Not at hex
        obtain ⟨f', hf'⟩ := convertW_sound (ws := ws) h0 hI.2.2.1 hR hnb hc (niPos_length x _ i) hpc
          (fun z hz => ⟨((hws z).1 hz).1.2.1, hex z ((hws z).1 hz)⟩)
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), f', hf'⟩

theorem RStep.inv0 {Gs : List NS} (h : RStep T cl S Gs) (h0 : S.Inv0) : ∀ S' ∈ Gs, S'.Inv0 := by
  cases h with
  | base h _ => exact h.inv0 h0
  | merge hx hi hs hp hnd hl hall _ hex hcov honly =>
      exact (RStep.merge_nstep (cl := cl) hx hi hs hp hnd hl hall hex hcov honly).inv0 h0
  | nom hx hi hn hia hne => exact (NStep.nom (T := T) (cl := cl) hx hi hn hia hne).inv0 h0
  | @ni x y s n r c i ms ws hx hl hs hp hnb hy2 hyx hc hms hws hpc =>
      intro S' hS'
      rcases List.mem_append.1 hS' with hS' | hS'
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hS'
        exact h0.merge (h0.aliveC hnb.2.1) (h0.aliveC ((hms z).1 hz).1.1.2.1)
      · simp at hS'; subst hS'
        have h1 := h0.mkN (h0.aliveC hx) r ⟨c, false⟩ (ps := [niPos x (cl.idxOf s) i]) (by
          intro v hv q k hq hq'
          simp at hv; subst hv
          have := congrArg List.length hq; simp [niPos] at this; exact absurd this (by
            intro h; apply hq'; cases q <;> simp_all))
        have h2 : ((S.mkN x r ⟨c, false⟩ [niPos x (cl.idxOf s) i]).addNeq
            (niPos x (cl.idxOf s) i) ws).Inv0 :=
          { h1 with
            neqC := by
              intro q hq
              simp only [NS.addNeq, Finset.mem_union, List.mem_toFinset, List.mem_map] at hq
              rcases hq with hq | ⟨z, hz, rfl⟩
              · exact h1.neqC q hq
              · refine ⟨?_, ?_⟩
                · show niPos x (cl.idxOf s) i ∈ S.created ∪ [niPos x (cl.idxOf s) i].toFinset
                  simp
                · simp only [NS.mkN, NS.addE, NS.mk0]
                  exact Finset.mem_union_left _ (h0.aliveC ((hws z).1 hz).1.2.1) }
        refine h2.merge ?_ ?_
        · simp only [NS.addNeq, NS.mkN, NS.addE, NS.mk0]
          exact Finset.mem_union_left _ (h0.aliveC hnb.2.1)
        · simp [NS.addNeq, NS.mkN, NS.addE, NS.mk0]

end Sound

theorem RCloses.no_realization {D : Type} (h : RCloses T cl S) (h0 : S.Inv0) (I : XInterp D)
    (hI : I.modelsTerm T) (f : QNode → D) : ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI.2.2.1 hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR'⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

/-- **Soundness of the restricted search.** -/
theorem r_inconsistent_of_closes {O : XTBox} (hT : XSound T O)
    (h : RCloses T cl (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A := by
  rintro ⟨D, I, hO, hA⟩
  exact h.no_realization (NS.Inv0.init A inds) I (hT D I hO) _ (NS.init_realizes hA)


/-! ## The invariant -/

theorem NS.Inv0.addNeq (h0 : S.Inv0) {p : QNode} {ws : List QNode} (hp : p ∈ S.created)
    (hw : ∀ z ∈ ws, z ∈ S.created) : (S.addNeq p ws).Inv0 :=
  { h0 with
    neqC := by
      intro q hq
      simp only [NS.addNeq, Finset.mem_union, List.mem_toFinset, List.mem_map] at hq
      rcases hq with hq | ⟨z, hz, rfl⟩
      · exact h0.neqC q hq
      · exact ⟨hp, hw z hz⟩ }

theorem NInv.addNeq (hI : NInv cl inds A S) {p : QNode} {ws : List QNode} (hp : p ∈ S.created)
    (hw : ∀ z ∈ ws, z ∈ S.created) : NInv cl inds A (S.addNeq p ws) :=
  { hI with
    toInv0 := hI.toInv0.addNeq hp hw
    diff := fun q hq h1 h2 => Finset.mem_union_left _ (hI.diff q hq h1 h2) }

theorem convertW_ninv (hcl : NClosed T cl) (hI : NInv cl inds A S) {x y p : QNode} {n : Nat}
    {sd : XS} {r : Role} {c : XC} {ws : List QNode} (hx : x ∈ S.alive) (hs : sd ∈ S.label x)
    (hpart : sd.atMostPart = some (n, r, c)) (hy : y ∈ S.alive) (hy2 : 2 ≤ y.length)
    (hp : p.length = 1) (hpc : p ∉ S.created) (hw : ∀ z ∈ ws, z ∈ S.alive) :
    NInv cl inds A (S.convertW x r c y p ws) := by
  have hc := hcl.toXClosed
  have hlab := hI.labels x hx sd hs
  have hI' := hI.mkN (r := r) (fl := ⟨c, false⟩) (ps := [p]) hx (by simpa using hpc)
    (hc.choose _ hlab _ _ _ hpart).1 (hcl.selfAtMost _ hlab _ _ _ hpart)
    (by intro v hv; simp at hv; subst hv; exact Or.inr hp)
  have hI'' := hI'.addNeq (p := p) (ws := ws)
    (show p ∈ S.created ∪ [p].toFinset by simp)
    (fun z hz => Finset.mem_union_left _ (hI.aliveC (hw z hz)))
  exact hI''.merge (y := y) (z := p)
    (show y ∈ S.alive ∪ [p].toFinset from Finset.mem_union_left _ hy)
    (show p ∈ S.alive ∪ [p].toFinset by simp)
    (fun hpre => by have := hpre.length_le; omega) (fun h => by omega) (fun _ => Or.inl hp)

theorem RStep.ninv (hcl : NClosed T cl) {Gs : List NS} (h : RStep T cl S Gs)
    (hI : NInv cl inds A S) : ∀ S' ∈ Gs, NInv cl inds A S' := by
  cases h with
  | base h _ => exact h.ninv hcl hI
  | merge hx hi hs hp hnd hl hall _ hex hcov honly =>
      exact (RStep.merge_nstep (cl := cl) hx hi hs hp hnd hl hall hex hcov honly).ninv hcl hI
  | nom hx hi hn hia hne => exact (NStep.nom (T := T) (cl := cl) hx hi hn hia hne).ninv hcl hI
  | @ni x y s n r c i ms ws hx hl hs hp hnb hy2 hyx hc hms hws hpc =>
      intro S' hS'
      rcases List.mem_append.1 hS' with hS' | hS'
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hS'
        have hz' := ((hms z).1 hz).1
        exact hI.merge hnb.2.1 hz'.1.2.1
          (fun hpre => by have := hpre.length_le; have := hz'.2.2.1; omega)
          (fun h => by omega) (fun _ => Or.inl hz'.2.2.1)
      · simp at hS'; subst hS'
        exact convertW_ninv hcl hI hx hs hp hnb.2.1 hy2 (niPos_length _ _ _) hpc
          (fun z hz => ((hws z).1 hz).1.2.1)

theorem RReach.ninv (hcl : NClosed T cl) {S S' : NS}
    (h : Relation.ReflTransGen (RNextC T cl) S S') (hI : NInv cl inds A S) : NInv cl inds A S' := by
  induction h with
  | refl => exact hI
  | tail _ hn ih => obtain ⟨-, Gs, hs, hm⟩ := hn; exact hs.ninv hcl ih _ hm

/-! ## The measure -/

/-- A single clash-free merge (blockable into nominal, or any merge with the
shape conditions) keeps the depth bound and lowers the measure. -/
theorem merge_mu (hI : NInv cl inds A S) (hD : NDepthOK cl S) {y z : QNode}
    (hy : y ∈ S.alive) (hz : z ∈ S.alive) (hyz : y ≠ z) (hnp : ¬ y <+: z)
    (h1 : y.length = 1 → z.length = 1)
    (h2 : 2 ≤ y.length → z.length = 1 ∨ z = y.dropLast ∨ TreeRel y.dropLast z)
    (hnq : ¬ S.Neq y z) :
    NDepthOK cl (S.merge y z) ∧ nμ cl T.rias (S.merge y z) < nμ cl T.rias S := by
  have hal : (S.merge y z).alive ⊆ S.alive := fun v hv => (merge_alive.1 hv).1
  refine ⟨fun v hv => hD v (hal hv), ?_⟩
  have hI' := hI.merge hy hz hnp h1 h2
  have key : ∀ u ∈ (S.merge y z).alive, wt cl T.rias (S.merge y z) u ≤ wt cl T.rias S u := by
    intro u hu
    have hsub := merge_label_sup S y z u
    have := wt_le (cl := cl) (H := T.rias) (S' := S.merge y z) hsub
      (fun s hs => List.mem_toFinset.2 (hI'.labels u hu s hs))
      (fun n r f hq => merge_req hI hy hz hyz hnp h1 h2 hnq hu hq) (Finset.empty_subset _) (by simp)
    simp only [Finset.card_empty, Nat.zero_add] at this
    omega
  exact nμ_lt_shrink hal key (Or.inr ⟨y, hy, fun hy' => (merge_alive.1 hy').2 (List.prefix_refl y)⟩)

theorem convertW_created {x y p : QNode} {r : Role} {c : XC} {ws : List QNode} :
    (S.convertW x r c y p ws).created = S.created ∪ {p} := by
  simp [NS.convertW, NS.addNeq, NS.merge, NS.merge0, NS.mkN, NS.addE, NS.mk0]

theorem convertW_nomC {x y p : QNode} {r : Role} {c : XC} {ws : List QNode} (hp : p.length = 1)
    (hpc : p ∉ S.created) : nomC (S.convertW x r c y p ws) = nomC S + 1 := by
  unfold nomC
  rw [convertW_created, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.filter_singleton, if_pos hp, Finset.card_singleton]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_singleton] at hv hv'
    exact hpc (hv'.1 ▸ hv.1)

theorem RStep.measure (hcl : NClosed T cl) (hI : NInv cl inds A S) (hD : NDepthOK cl S)
    {Gs : List NS} (h : RStep T cl S Gs) (hS' : S' ∈ Gs) (hnc : ¬ S'.Clash T.rias) :
    NDepthOK cl S' ∧ (nomC S' = nomC S → nμ cl T.rias S' < nμ cl T.rias S) ∧
      (nomC S' = nomC S ∨ nomC S' = nomC S + 1) := by
  cases h with
  | base h hk =>
      obtain ⟨h1, h2⟩ := h.measure hcl hI hD hS' hnc
      exact ⟨h1, h2, Or.inl (hk S' hS').2⟩
  | merge hx hi hs hp hnd hl hall _ hex hcov honly =>
      obtain ⟨h1, h2⟩ := (RStep.merge_nstep (cl := cl) hx hi hs hp hnd hl hall hex hcov
        honly).measure hcl hI hD hS' hnc
      refine ⟨h1, h2, Or.inl ?_⟩
      obtain ⟨y, -, z, -, -, -, -, -, rfl⟩ := honly S' hS'
      rfl
  | nom hx hi hn hia hne =>
      obtain ⟨h1, h2⟩ := (NStep.nom (T := T) (cl := cl) hx hi hn hia hne).measure hcl hI hD hS' hnc
      refine ⟨h1, h2, Or.inl ?_⟩
      simp at hS'; subst hS'; rfl
  | @ni x y s n r c i ms ws hx hl hs hp hnb hy2 hyx hc hms hws hpc =>
      rcases List.mem_append.1 hS' with hS' | hS'
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hS'
        obtain ⟨hz', hnq⟩ := (hms z).1 hz
        obtain ⟨h1, h2⟩ := merge_mu hI hD hnb.2.1 hz'.1.2.1
          (fun he => by subst he; rw [hz'.2.2.1] at hy2; omega)
          (fun hpre => by have := hpre.length_le; have := hz'.2.2.1; omega) (fun h => by omega)
          (fun _ => Or.inl hz'.2.2.1) hnq
        exact ⟨h1, fun _ => h2, Or.inl rfl⟩
      · simp at hS'; subst hS'
        have hp1 := niPos_length x (cl.idxOf s) i
        refine ⟨fun v hv => ?_, fun he => by rw [convertW_nomC hp1 hpc] at he; omega,
          Or.inr (convertW_nomC hp1 hpc)⟩
        rcases (mkN_alive (S := S) (x := x) (r := r) (fl := ⟨c, false⟩)).1
          (merge_alive.1 hv).1 with hv | hv
        · exact hD v hv
        · simp at hv; subst hv; rw [hp1]; unfold nDepth; omega

/-- A clash-free restricted step that keeps at most `B` created nominal
positions. -/
def RNextB (T : XTerm) (cl : List XS) (B : Nat) (S S' : NS) : Prop :=
  RNextC T cl S S' ∧ nomC S' ≤ B

theorem rnextB_acc_aux (hcl : NClosed T cl) (B : Nat) :
    ∀ k μ S, B - nomC S = k → nμ cl T.rias S = μ → NInv cl inds A S → NDepthOK cl S →
      Acc (fun S' S => RNextB T cl B S S') S := by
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

/-- **Termination of the restricted search, given a bound on the nominal
positions of the reachable states.** -/
theorem rnextC_acc_of_bound (hcl : NClosed T cl) {S₀ : NS} (hI : NInv cl inds A S₀)
    (hD : NDepthOK cl S₀) {B : Nat}
    (hB : ∀ S, Relation.ReflTransGen (RNextC T cl) S₀ S → nomC S ≤ B) :
    Acc (fun S' S => RNextC T cl S S') S₀ := by
  suffices ∀ S, Acc (fun S' S => RNextB T cl B S S') S →
      Relation.ReflTransGen (RNextC T cl) S₀ S → Acc (fun S' S => RNextC T cl S S') S from
    this S₀ (rnextB_acc_aux hcl B _ _ S₀ rfl rfl hI hD) Relation.ReflTransGen.refl
  intro S hacc
  induction hacc with
  | intro S _ ih =>
      intro hr
      refine Acc.intro S fun S' hS' => ?_
      have hr' := hr.tail hS'
      exact ih S' ⟨hS', hB S' hr'⟩ hr'

/-! ## Finished restricted states are finished for `NStep` -/

theorem ni_applies {x y : QNode} {sd : XS} {n : Nat} {r : Role} {c : XC} (hx : x ∈ S.alive)
    (hl : x.length = 1) (hs : sd ∈ S.label x) (hp : sd.atMostPart = some (n, r, c))
    (hnb : S.Nbr T.rias x r y) (hy2 : 2 ≤ y.length) (hyx : y.dropLast ≠ x)
    (hc : (⟨c, false⟩ : XS) ∈ S.label y) : ∃ Gs, RStep T cl S Gs := by
  obtain ⟨i, hi⟩ := exists_fresh_niPos S.created x (cl.idxOf sd)
  refine ⟨_, RStep.ni (ms := (S.alive.filter fun z => S.NIW T.rias x r c z ∧ ¬ S.Neq y z).toList)
    (ws := (S.alive.filter fun z => S.NIW T.rias x r c z).toList) hx hl hs hp hnb hy2 hyx hc
    ?_ ?_ hi⟩
  · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1.1.2.1, h⟩⟩
  · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

theorem canMerge_nom {x y z : QNode} (h : CanMerge x y z) (hy : y.length = 1) : z.length = 1 := by
  rcases h with h | h | h | h
  · exact h.2
  · omega
  · omega
  · omega

/-- A state where no restricted rule applies is complete for `NStep`. -/
theorem rcomplete_ncomplete (hI : NInv cl inds A S) (h : RComplete T cl S) : NComplete T cl S := by
  rintro ⟨Gs, hs⟩
  have hs0 := hs
  have lab : ∀ {v p}, Gs = [S.addLabel v p] → ∀ S' ∈ Gs, NExt S S' ∧ nomC S' = nomC S := by
    intro v p he S' hS'; subst he; simp at hS'; subst hS'; exact ⟨NExt.addLabel _ _ _, rfl⟩
  have lab2 : ∀ {v p q}, Gs = [S.addLabel v p, S.addLabel v q] →
      ∀ S' ∈ Gs, NExt S S' ∧ nomC S' = nomC S := by
    intro v p q he S' hS'; subst he; simp at hS'
    rcases hS' with rfl | rfl <;> exact ⟨NExt.addLabel _ _ _, rfl⟩
  cases hs with
  | not => exact h ⟨_, .base hs0 (lab rfl)⟩
  | and => exact h ⟨_, .base hs0 (lab rfl)⟩
  | and₂ => exact h ⟨_, .base hs0 (lab rfl)⟩
  | or => exact h ⟨_, .base hs0 (lab2 rfl)⟩
  | all => exact h ⟨_, .base hs0 (lab rfl)⟩
  | allTrans => exact h ⟨_, .base hs0 (lab rfl)⟩
  | rule => exact h ⟨_, .base hs0 (lab rfl)⟩
  | domain => exact h ⟨_, .base hs0 (lab rfl)⟩
  | choose => exact h ⟨_, .base hs0 (lab2 rfl)⟩
  | @gen x s n r f g hx _ _ _ _ hfresh =>
      refine h ⟨_, .base hs0 fun S' hS' => ?_⟩
      simp at hS'; subst hS'
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hlen : ∀ p ∈ genPosG x (cl.idxOf s) g n, p.length ≠ 1 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp
        have := List.length_pos_of_ne_nil hxn
        simp; omega
      exact ⟨NExt.mkN _ _ _ _ fun v hv ha => hfresh v hv (hI.aliveC ha),
        congrArg Finset.card (nomC_union hlen S.created)⟩
  | nom hx hi hn hia hne => exact h ⟨_, .nom hx hi hn hia hne⟩
  | nn g hx hl hs hp hnb hy2 hyx hc _ _ => exact h (ni_applies hx hl hs hp hnb hy2 hyx hc)
  | @merge x s n r c ys Gs hx hi hs hp hnd hl hall hex hcov _ =>
      by_cases hlat : x.length = 1 ∧ ∃ y ∈ ys, 2 ≤ y.length ∧ y.dropLast ≠ x
      · obtain ⟨hx1, y, hy, hy2, hyx⟩ := hlat
        exact h (ni_applies hx hx1 hs hp (hall y hy).1 hy2 hyx (hall y hy).2)
      push Not at hlat
      let P : QNode × QNode → Prop := fun q => q.1 ≠ q.2 ∧ ¬ S.Neq q.1 q.2 ∧ CanMerge x q.1 q.2 ∧
        (q.1.length = 1 → nlvl q.2 ≤ nlvl q.1)
      let L := (ys.flatMap fun y => ys.map fun z => (y, z)).filter fun q => Decidable.decide (P q)
      have hL : ∀ y z, (y, z) ∈ L ↔ y ∈ ys ∧ z ∈ ys ∧ P (y, z) := by
        intro y z
        simp only [L, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨a, ha, b, hb, he⟩, hP⟩
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨ha, hb, hP⟩
        · rintro ⟨ha, hb, hP⟩; exact ⟨⟨y, ha, z, hb, rfl⟩, hP⟩
      have hmemG : ∀ y z, y ∈ ys → z ∈ ys → P (y, z) →
          S.merge y z ∈ L.map fun q => S.merge q.1 q.2 :=
        fun y z hy hz hP => List.mem_map.2 ⟨(y, z), (hL y z).2 ⟨hy, hz, hP⟩, rfl⟩
      refine h ⟨L.map fun q => S.merge q.1 q.2, .merge hx hi hs hp hnd hl hall hlat hex ?_ ?_⟩
      · intro y hy z hz hyz hn
        have hzy : z ≠ y := fun h => hyz h.symm
        have hnz : ¬ S.Neq z y := fun h' => hn (h'.elim Or.inr Or.inl)
        rcases hcov y hy z hz hyz hn with ⟨hcm, -⟩ | ⟨hcm, -⟩
        · by_cases hy1 : y.length = 1
          · have hz1 := canMerge_nom hcm hy1
            rcases le_total (nlvl z) (nlvl y) with hle | hle
            · exact Or.inl ⟨hcm, fun _ => hle, hmemG y z hy hz ⟨hyz, hn, hcm, fun _ => hle⟩⟩
            · have hcm' : CanMerge x z y := Or.inl ⟨hz1, hy1⟩
              exact Or.inr ⟨hcm', fun _ => hle, hmemG z y hz hy ⟨hzy, hnz, hcm', fun _ => hle⟩⟩
          · exact Or.inl ⟨hcm, fun h => absurd h hy1,
              hmemG y z hy hz ⟨hyz, hn, hcm, fun h => absurd h hy1⟩⟩
        · by_cases hz1 : z.length = 1
          · have hy1 := canMerge_nom hcm hz1
            rcases le_total (nlvl y) (nlvl z) with hle | hle
            · exact Or.inr ⟨hcm, fun _ => hle, hmemG z y hz hy ⟨hzy, hnz, hcm, fun _ => hle⟩⟩
            · have hcm' : CanMerge x y z := Or.inl ⟨hy1, hz1⟩
              exact Or.inl ⟨hcm', fun _ => hle, hmemG y z hy hz ⟨hyz, hn, hcm', fun _ => hle⟩⟩
          · exact Or.inr ⟨hcm, fun h => absurd h hz1,
              hmemG z y hz hy ⟨hzy, hnz, hcm, fun h => absurd h hz1⟩⟩
      · intro S' hS'
        obtain ⟨⟨y, z⟩, hq, rfl⟩ := List.mem_map.1 hS'
        obtain ⟨hy, hz, hyz, hn, hcm, hdir⟩ := (hL y z).1 hq
        exact ⟨y, hy, z, hz, hyz, hn, hcm, hdir, rfl⟩

/-! ## Dichotomy and exactness given termination -/

theorem r_decide (h : Acc (fun S' S => RNextC T cl S S') S) :
    RCloses T cl S ∨ ∃ S', Relation.ReflTransGen (RNextC T cl) S S' ∧ RComplete T cl S' ∧
      ¬ S'.Clash T.rias := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (RCloses.clash hc)
      by_cases hcomp : RComplete T cl S
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hcomp, hc⟩
      obtain ⟨Gs, hs⟩ := not_not.1 hcomp
      by_cases hall : ∀ S' ∈ Gs, RCloses T cl S'
      · exact Or.inl (RCloses.step hs hall)
      push Not at hall
      obtain ⟨S', hS', hno⟩ := hall
      rcases ih S' ⟨hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hcomp', hc'⟩
      · exact absurd h' hno
      · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hc, Gs, hs, hS'⟩ hr, hcomp', hc'⟩

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem owl_r_consistent {O : XTBox} {i₀ : Nat}
    (hi₀ : i₀ ∈ inds) (hside : NSide (xtop O) cl inds A) (hch : O.chains = [])
    (hreach : Relation.ReflTransGen (RNextC (xtop O) cl) (NS.init A inds) S)
    (hcomp : RComplete (xtop O) cl S) (hnc : ¬ S.Clash (xtop O).rias) :
    ¬ OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro hinc
  have hI := RReach.ninv (inds := inds) (A := A) hside.closed hreach
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, hO, hA, hx⟩ := nmodel_of_complete hI (rcomplete_ncomplete hI hcomp) hnc hi₀
    hside.noW hside.selfS hside.simple hside.nom hch (xtop_complete O)
    (fun p hp => (hside.types p hp).1) (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩)
    hside.diff
  have ha := (hI.indA i₀ hi₀)
  obtain ⟨d, -⟩ := hx _ ha.1 (NS.not_blk_short (by omega))
  exact @hinc OWL.DatatypeMap.trivial D ⟨d⟩ _ (xtoOWL_modelA hcn hrn hinm I d hO hA)

theorem owl_r_inconsistent {O : XTBox} (h : RCloses (xtop O) cl (NS.init A inds)) :
    OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro Dm Domain _ J hJ
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  exact r_inconsistent_of_closes (xtop_sound O) h ⟨Domain, _, h1, h2⟩

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency for the restricted search, given
termination.** -/
theorem owl_rport_exact {O : XTBox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hacc : Acc (fun S' S => RNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds)) :
    RCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A) := by
  constructor
  · exact owl_r_inconsistent
  · intro hinc
    rcases r_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exact absurd hinc (owl_r_consistent hcn hrn hinm hi₀
        (nside_frag hO hE htypes hroles hdiff) hO.1 hr hc hnc)

end ToOWL

end

end ContextCalculus.KoncludeHT
