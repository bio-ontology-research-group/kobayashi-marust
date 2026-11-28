import ContextCalculus.KoncludeHT.NLazy

/-!
# Non-vacuity of the lazy new-nominal step

Input: individuals `o` (0) and `p` (1); `(≤1 s⁻.C)(o)`, `(∃r.C)(p)`,
`C ⊑ ∃s.N`, `N ⊑ {o}`.  Run: the generating rule at `p` makes `y₁ : C`,
the rule `C → ∃s.N` and the generating rule at `y₁` make `y₂ : N`, the rule
`N → {o}` and the nominal rule merge `y₂` into `o`, so `y₁` is a blockable
lateral `s⁻`-neighbour of `o` with `C`: a conversion candidate.  The lazy
step fires (`lazyNN_nonvacuous`): the state before it meets the invariant
and is reachable from the initial state, the state after it does not clash
and has one more nominal position.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

namespace LazyNV

def rR : Role := ⟨0, false⟩
def rS : Role := ⟨1, false⟩
def cC : XC := .atom 1
def cN : XC := .atom 2
def dM : XS := ⟨.atMost 1 ⟨1, true⟩ cC, false⟩
def dE : XS := ⟨.atLeast 1 rR cC, false⟩
def dEs : XS := ⟨.atLeast 1 rS cN, false⟩

def aW : XABox := ⟨[(0, .atMost 1 ⟨1, true⟩ cC), (1, .atLeast 1 rR cC)], [], []⟩

def tW : XTerm := ⟨[⟨[⟨cC, false⟩], dEs⟩, ⟨[⟨cN, false⟩], ⟨.nom 0, false⟩⟩], [], [], [], []⟩

/-- The positive descriptors of the closure. -/
def clPos : List XS := [⟨.nom 0, false⟩, ⟨.nom 1, false⟩, dE, ⟨cC, false⟩, dEs, ⟨cN, false⟩, dM,
  ⟨.self ⟨0, false⟩, false⟩, ⟨.self ⟨0, true⟩, false⟩, ⟨.self ⟨1, false⟩, false⟩,
  ⟨.self ⟨1, true⟩, false⟩]

def clW : List XS := clPos ++ [⟨cC, true⟩]

theorem clW_closed : NClosed tW clW := by
  refine
    { not := ?_, and := ?_, or := ?_, all := ?_, trans := ?_, rule := by simp [tW, clW, clPos],
      domain := by simp [tW], choose := ?_, gen := ?_, nn := ?_, selfGen := ?_,
      selfAtMost := ?_ } <;> intro s hs <;> simp only [clW, clPos, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [XS.notPart, XS.andParts, XS.orParts, XS.allFiller, XS.atMostPart, XS.genPart,
      XS.exFiller, XS.atLeastPart, dM, dE, dEs, cC, cN, rR, rS, clW, clPos, SelfOK, Role.inverse]
  all_goals (intro m h1 h2; omega)

/-! ### Positive labels and no inequalities are kept along the run -/

def PosNoNeq (S : NS) : Prop := (∀ x, ∀ s ∈ S.label x, s ∈ clPos) ∧ S.neq = ∅

theorem pos_addLabel {S : NS} (h : PosNoNeq S) {x : QNode} {s : XS} (hs : s ∈ clPos) :
    PosNoNeq (S.addLabel x s) := by
  refine ⟨fun v t ht => ?_, h.2⟩
  simp only [NS.addLabel, Function.update_apply] at ht
  split_ifs at ht with hv
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hs
    · subst hv; exact h.1 _ t ht
  · exact h.1 _ t ht

theorem pos_mkN {S : NS} (h : PosNoNeq S) {x : QNode} {r : Role} {fl : XS} {ps : List QNode}
    (hps : ∀ a ∈ ps, ∀ b ∈ ps, a = b) (hfl : fl ∈ clPos) : PosNoNeq (S.mkN x r fl ps) := by
  refine ⟨fun v t ht => ?_, ?_⟩
  · simp only [NS.mkN, NS.addE, NS.mk0] at ht
    split_ifs at ht
    · rw [Finset.mem_singleton] at ht; subst ht; exact hfl
    · exact h.1 _ t ht
  · simp only [NS.mkN, NS.addE, NS.mk0, h.2, Finset.empty_union]
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨ha, hb⟩ hne; exact hne (hps a ha b hb)

theorem self_pos {S : NS} (hI : NInv clW [0, 1] aW S) {y : QNode} :
    ∀ r ∈ S.erole y, (⟨.self r, false⟩ : XS) ∈ clPos := by
  intro r hr
  have := (hI.eroleR y r hr).1
  simp only [clW, List.mem_append, List.mem_singleton] at this
  rcases this with h | h
  · exact h
  · simp [cC] at h

theorem pos_merge {S : NS} (h : PosNoNeq S) {y z : QNode}
    (hself : ∀ r ∈ S.erole y, (⟨.self r, false⟩ : XS) ∈ clPos) : PosNoNeq (S.merge y z) := by
  refine ⟨fun v t ht => ?_, ?_⟩
  · rw [merge_label] at ht
    split_ifs at ht
    · simp only [Finset.mem_union] at ht
      rcases ht with (ht | ht) | ht
      · exact h.1 _ t ht
      · exact h.1 _ t ht
      · simp only [NS.selfLoops] at ht
        split_ifs at ht
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht; exact hself r hr
        · simp at ht
    · exact h.1 _ t ht
  · simp [NS.merge, NS.addE, NS.merge0, h.2]

theorem no_clash_pos {S : NS} (h : PosNoNeq S) : ¬ S.Clash tW.rias := by
  have hneq : ∀ a b, ¬ S.Neq a b := by
    intro a b hn; rcases hn with hn | hn <;> rw [h.2] at hn <;> simp at hn
  have hpos : ∀ x, ∀ s ∈ S.label x, s.neg = false ∧ s.c ≠ .bottom := by
    intro x s hs
    have := h.1 x s hs
    simp only [clPos, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dE, dEs, dM, cC, cN]
  rintro ⟨x, -, ⟨c, -, hc⟩ | hc | hc | ⟨r, c, hc⟩ | hc | ⟨r, hc, -⟩ |
    ⟨s, hs, n, r, c, hp, ys, hnd, hlen, hall, -⟩⟩
  · simpa using (hpos x _ hc).1
  · simpa using (hpos x _ hc).2
  · simpa using (hpos x _ hc).1
  · simpa using (hpos x _ hc).1
  · rw [h.2] at hc; simp at hc
  · simpa using (hpos x _ hc).1
  · have hn : n = 1 := by
      have := h.1 x s hs
      simp only [clPos, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [XS.atMostPart, dE, dEs, dM, cC, cN] at hp
      omega
    subst hn
    match ys, hlen, hnd with
    | a :: b :: _, _, hnd =>
        have hab : a ≠ b := by
          intro he; subst he; simp at hnd
        exact hneq a b (hall a (by simp) b (by simp) hab)

theorem init_pos : PosNoNeq (NS.init aW [0, 1]) := by
  refine ⟨fun v t ht => ?_, by simp [NS.init, aW]⟩
  simp only [NS.init, aW, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter]
    at ht
  rcases ht with ⟨i, ⟨hi, -⟩, rfl⟩ | ⟨⟨j, d⟩, ⟨hjd, -⟩, rfl⟩
  · simp at hi; rcases hi with rfl | rfl <;> simp [clPos]
  · simp at hjd; rcases hjd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [clPos, dM, dE, cC]

end LazyNV

open LazyNV

/-- A clash-free step that only extends the state and keeps the nominal
positions, or a nominal-rule merge (the steps the restricted relation of
`NStrat` shares with `NStep`). -/
def BaseOrNom (T : XTerm) (cl : List XS) (S S' : NS) : Prop :=
  ¬ S.Clash T.rias ∧
    ((∃ Gs, NStep T cl S Gs ∧ S' ∈ Gs ∧ ∀ S'' ∈ Gs, NExt S S'' ∧ nomC S'' = nomC S) ∨
      ∃ x i, x ∈ S.alive ∧ ¬ S.Ind x ∧ (⟨.nom i, false⟩ : XS) ∈ S.label x ∧
        S.ind i ∈ S.alive ∧ x ≠ S.ind i ∧ S' = S.merge x (S.ind i))

theorem BaseOrNom.nnext {T : XTerm} {cl : List XS} {S S' : NS} (h : BaseOrNom T cl S S') :
    NNext T cl S S' := by
  rcases h.2 with ⟨Gs, hs, hm, -⟩ | ⟨x, i, hx, hi, hn, hia, hne, rfl⟩
  · exact ⟨Gs, hs, hm⟩
  · exact ⟨_, NStep.nom hx hi hn hia hne, List.mem_singleton_self _⟩

/-- **Non-vacuity of the lazy new-nominal step**, with the run before it
made of clash-free extension steps and one nominal-rule merge. -/
theorem lazyNN_nonvacuous' : ∃ S S' : NS,
    Relation.ReflTransGen (BaseOrNom tW clW) (NS.init aW [0, 1]) S ∧ NInv clW [0, 1] aW S ∧
    ¬ S.Clash tW.rias ∧ PStep tW clW S [S'] ∧ ¬ S'.Clash tW.rias ∧ nomC S' = nomC S + 1 := by
  have hcl := clW_closed
  have hI0 : NInv clW [0, 1] aW (NS.init aW [0, 1]) :=
    NInv.init (by intro p hp _; simp [aW] at hp
                  rcases hp with rfl | rfl <;> simp [clW, clPos, dM, dE, cC])
      (by simp [clW, clPos]) (by simp [aW])
  set S0 := NS.init aW [0, 1]
  set o := indPos 0
  set p := indPos 1
  have hp0 : p ∈ S0.alive := by simp [S0, p, NS.init]
  have ho0 : o ∈ S0.alive := by simp [S0, o, NS.init]
  have hdE : dE ∈ S0.label p := by simp [S0, p, NS.init, aW, dE, indPos]
  have hdM : dM ∈ S0.label o := by simp [S0, o, NS.init, aW, dM, indPos]
  -- step 1: generating rule at p
  set k1 := clW.idxOf dE
  obtain ⟨g1, hg1⟩ := exists_fresh_gen S0.created p k1 1
  set S1 := S0.mkN p rR ⟨cC, false⟩ (genPosG p k1 g1 1)
  have hL0 : ∀ v, ∀ t ∈ S0.label v, t = ⟨.nom 0, false⟩ ∨ t = ⟨.nom 1, false⟩ ∨ t = dM ∨ t = dE := by
    intro v t ht
    simp only [S0, NS.init, aW, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_filter] at ht
    rcases ht with ⟨i, ⟨hi, -⟩, rfl⟩ | ⟨⟨j, d⟩, ⟨hjd, -⟩, rfl⟩
    · simp at hi; rcases hi with rfl | rfl <;> simp
    · simp at hjd; rcases hjd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dM, dE]
  have hst1 : NStep tW clW S0 [S1] := by
    refine NStep.gen g1 hp0 (NS.not_blk_short (by simp [p, indPos])) hdE
      (by simp [dE, XS.genPart, XS.exFiller, XS.atLeastPart]) ?_ hg1
    rintro ⟨zs, -, hlen, hz, -⟩
    match zs, hlen with
    | [z], _ =>
        have := (hz z (by simp)).2
        rcases hL0 z _ this with h | h | h | h <;> simp [dM, dE, cC] at h
  have hI1 := hst1.ninv hcl hI0 S1 (by simp)
  set y1 := p ++ [Nat.pair k1 (Nat.pair g1 0)]
  have hy1 : y1 ∈ genPosG p k1 g1 1 := NS.genPosG_mem.2 ⟨0, by omega, rfl⟩
  have hy1a : y1 ∈ S1.alive := mkN_alive.2 (Or.inr hy1)
  have hy1l : y1.length = 2 := by simp [y1, p, indPos]
  -- step 2: C → ∃s.N at y1
  set S2 := S1.addLabel y1 dEs
  have hst2 : NStep tW clW S1 [S2] :=
    NStep.rule (ρ := ⟨[⟨cC, false⟩], dEs⟩) hy1a
      (NS.not_ind_of_not_blk (NS.not_blk_short (by omega)))
      (by simp [tW]) (by rw [mkN_label hy1]; simp)
      (by rw [mkN_label hy1]; simp [dEs, cC])
  have hI2 := hst2.ninv hcl hI1 S2 (by simp)
  -- step 3: generating rule at y1
  set k2 := clW.idxOf dEs
  obtain ⟨g2, hg2⟩ := exists_fresh_gen S2.created y1 k2 1
  set S3 := S2.mkN y1 rS ⟨cN, false⟩ (genPosG y1 k2 g2 1)
  have hL2 : ∀ v ∈ S2.alive, ⟨cN, false⟩ ∉ S2.label v := by
    intro v _ hv
    simp only [S2, NS.addLabel, Function.update_apply] at hv
    split_ifs at hv with hvy
    · rcases Finset.mem_insert.1 hv with h | h
      · simp [dEs, cN] at h
      · subst hvy; rw [mkN_label hy1] at h; simp [cC, cN] at h
    · simp only [S1, NS.mkN, NS.addE, NS.mk0] at hv
      split_ifs at hv
      · simp [cC, cN] at hv
      · rcases hL0 v _ hv with h | h | h | h <;> simp [dM, dE, cN] at h
  have hst3 : NStep tW clW S2 [S3] := by
    refine NStep.gen g2 (by simpa [S2, NS.addLabel] using hy1a)
      (NS.not_blk_short (by omega))
      (by simp [S2, NS.addLabel]) (by simp [dEs, XS.genPart, XS.exFiller, XS.atLeastPart]) ?_ hg2
    rintro ⟨zs, -, hlen, hz, -⟩
    match zs, hlen with
    | [z], _ => exact hL2 z (hz z (by simp)).1.1.2.1 (hz z (by simp)).2
  have hI3 := hst3.ninv hcl hI2 S3 (by simp)
  set y2 := y1 ++ [Nat.pair k2 (Nat.pair g2 0)]
  have hy2 : y2 ∈ genPosG y1 k2 g2 1 := NS.genPosG_mem.2 ⟨0, by omega, rfl⟩
  have hy2a : y2 ∈ S3.alive := mkN_alive.2 (Or.inr hy2)
  have hy2l : y2.length = 3 := by simp [y2, hy1l]
  have hni : ∀ S : NS, ¬ S.Ind y2 := by
    rintro S ⟨z, hz, hne, hd⟩
    have h3 := NS.dblk_len hd
    have := hz.length_le
    have : z.length < y2.length := by
      rcases Nat.lt_or_ge z.length y2.length with h | h
      · exact h
      · exact absurd (hz.eq_of_length (by omega)) hne
    omega
  -- step 4: N → {o} at y2
  set S4 := S3.addLabel y2 ⟨.nom 0, false⟩
  have hst4 : NStep tW clW S3 [S4] :=
    NStep.rule (ρ := ⟨[⟨cN, false⟩], ⟨.nom 0, false⟩⟩) hy2a (hni S3)
      (by simp [tW]) (by rw [mkN_label hy2]; simp)
      (by rw [mkN_label hy2]; simp [cN])
  have hI4 := hst4.ninv hcl hI3 S4 (by simp)
  -- step 5: the nominal rule merges y2 into o
  have hind : S4.ind 0 = o := by simp [S4, S3, S2, S1, S0, NS.addLabel, NS.mkN, NS.addE, NS.mk0,
    NS.init, o]
  have ho4 : o ∈ S4.alive := by
    simp only [S4, S3, S2, S1, NS.addLabel, mkN_alive]; simp [ho0]
  have hy2o : y2 ≠ o := by intro h; have := congrArg List.length h; simp [o, indPos, hy2l] at this
  set S5 := S4.merge y2 o
  have hst5 : NStep tW clW S4 [S5] := by
    have := NStep.nom (T := tW) (cl := clW) (S := S4) (i := 0) (x := y2)
      (by simpa [S4, NS.addLabel] using hy2a) (hni S4) (by simp [S4, NS.addLabel])
      (hind ▸ ho4) (hind ▸ hy2o)
    rwa [hind] at this
  have hI5 := hst5.ninv hcl hI4 S5 (by simp)
  -- step 6: the lazy step at o converts y1
  have hy1_5 : y1 ∈ S5.alive := by
    rw [merge_alive]
    refine ⟨by simpa [S4, S3, S2, NS.addLabel, mkN_alive] using Or.inl hy1a, fun h => ?_⟩
    have := h.length_le; omega
  have ho5 : o ∈ S5.alive := by
    rw [merge_alive]; refine ⟨ho4, fun h => ?_⟩; have := h.length_le; simp [o, indPos] at this
    omega
  have hE1 := NExt.mkN S0 p rR ⟨cC, false⟩ (fun v hv ha => hg1 v hv (hI0.aliveC ha))
  have hE2 := NExt.addLabel S1 y1 dEs
  have hE3 := NExt.mkN S2 y1 rS ⟨cN, false⟩ (fun v hv ha => hg2 v hv (hI2.aliveC ha))
  have hE4 := NExt.addLabel S3 y2 ⟨.nom 0, false⟩
  have hE14 := ((hE1.trans hE2).trans hE3).trans hE4
  have hdM5 : dM ∈ S5.label o := merge_label_sup S4 y2 o o (hE14.label o ho0 hdM)
  have hy1_2 : y1 ∈ S2.alive := hE2.alive hy1a
  have hC5 : (⟨cC, false⟩ : XS) ∈ S5.label y1 :=
    merge_label_sup S4 y2 o y1 ((hE2.trans (hE3.trans hE4)).label y1 hy1a
      (by rw [mkN_label hy1]; simp))
  have hy1d : y1.dropLast = p := by simp [y1]
  have hy2d : y2.dropLast = y1 := by simp [y2]
  have hop : o ≠ p := by simp [o, p, indPos]
  have hT : ¬ TreeRel o y1 := by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rw [hy1d] at h; exact hop h
    · simp [o, indPos] at h
  have hy1o : y1 ≠ o := by intro h; have := congrArg List.length h; simp [o, indPos, hy1l] at this
  have hErS : rS ∈ S4.erole y2 := by
    show rS ∈ S3.erole y2
    simp only [S3, NS.mkN, NS.addE, NS.mk0, Finset.mem_union]
    left; right
    simp [NS.newE, hy2d, hy2]
  have hME : rS ∈ S4.mergeE y2 o y1 o := by
    simp only [NS.mergeE, Finset.mem_union]
    right
    rw [if_pos ⟨by omega, hy2d.symm, trivial, by rw [hy2d]; exact Ne.symm hy1o⟩]
    exact hErS
  have hnb : S5.Nbr tW.rias o ⟨1, true⟩ y1 := by
    refine ⟨ho5, hy1_5, Or.inr (Or.inr (Or.inl ⟨⟨1, true⟩, ?_, SubRole.refl _⟩))⟩
    show ⟨1, true⟩ ∈ (S4.merge y2 o).lat o y1
    simp only [NS.merge, NS.addE, if_neg hT, Finset.mem_union, Finset.mem_image]
    right
    exact ⟨rS, hME, rfl⟩
  obtain ⟨q, hq1, hqc⟩ := exists_fresh_nominal S5.created
  set S6 := S5.convert o ⟨1, true⟩ cC y1 q
  have hst6 : PStep tW clW S5 [S6] :=
    PStep.lazyNN (n := 1) (r := ⟨1, true⟩) (c := cC) (s := dM) ho5 (by simp [o, indPos]) hdM5 (by simp [dM, XS.atMostPart]) hnb (by omega)
      (by rw [hy1d]; exact Ne.symm hop) hC5 hq1 hqc
  -- the new state does not clash
  have hsing : ∀ (x : QNode) (k g : Nat), ∀ a ∈ genPosG x k g 1, ∀ b ∈ genPosG x k g 1, a = b := by
    intro x k g a ha b hb
    obtain ⟨i, hi, rfl⟩ := NS.genPosG_mem.1 ha
    obtain ⟨j, hj, rfl⟩ := NS.genPosG_mem.1 hb
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  have h1 : PosNoNeq S1 := pos_mkN init_pos (hsing _ _ _) (by simp [clPos, cC])
  have h2 : PosNoNeq S2 := pos_addLabel h1 (by simp [clPos])
  have h3 : PosNoNeq S3 := pos_mkN h2 (hsing _ _ _) (by simp [clPos, cN])
  have h4 : PosNoNeq S4 := pos_addLabel h3 (by simp [clPos])
  have h5 : PosNoNeq S5 := pos_merge h4 (self_pos hI4)
  have hpos : PosNoNeq S6 := by
    have hlab := hI5.labels o ho5 dM hdM5
    have hI5' := hI5.mkN (r := ⟨1, true⟩) (fl := ⟨cC, false⟩) (ps := [q]) ho5 (by simpa using hqc)
      (hcl.choose _ hlab 1 ⟨1, true⟩ cC (by simp [dM, XS.atMostPart])).1
      (hcl.selfAtMost _ hlab 1 ⟨1, true⟩ cC (by simp [dM, XS.atMostPart]))
      (by intro v hv; simp at hv; subst hv; exact Or.inr hq1)
    exact pos_merge (pos_mkN h5 (by simp) (by simp [clPos, cC])) (self_pos hI5')
  refine ⟨S5, S6, ?_, hI5, no_clash_pos h5, hst6, no_clash_pos hpos, convert_nomC hq1 hqc⟩
  have hgl : ∀ (x : QNode) (k g : Nat), x ≠ [] → ∀ v ∈ genPosG x k g 1, v.length ≠ 1 := by
    intro x k g hx v hv
    obtain ⟨i, _, rfl⟩ := NS.genPosG_mem.1 hv
    have := List.length_pos_of_ne_nil hx
    simp; omega
  have hb : ∀ {S S' : NS}, ¬ S.Clash tW.rias → NStep tW clW S [S'] → NExt S S' →
      nomC S' = nomC S → BaseOrNom tW clW S S' := by
    intro S S' hc hs he hn
    exact ⟨hc, Or.inl ⟨_, hs, List.mem_singleton_self _, fun S'' h => by
      simp at h; subst h; exact ⟨he, hn⟩⟩⟩
  have hn1 : nomC S1 = nomC S0 :=
    congrArg Finset.card (nomC_union (hgl _ _ _ (by simp [p, indPos])) S0.created)
  have hn3 : nomC S3 = nomC S2 :=
    congrArg Finset.card (nomC_union (hgl _ _ _ (by simp [y1])) S2.created)
  exact (((((Relation.ReflTransGen.single (hb (no_clash_pos init_pos) hst1 hE1 hn1)).tail
    (hb (no_clash_pos h1) hst2 hE2 rfl)).tail (hb (no_clash_pos h2) hst3 hE3 hn3)).tail
    (hb (no_clash_pos h3) hst4 hE4 rfl)).tail
    ⟨no_clash_pos h4, Or.inr ⟨y2, 0, by simpa [S4, NS.addLabel] using hy2a, hni S4,
      by simp [S4, NS.addLabel], hind ▸ ho4, hind ▸ hy2o, by rw [hind]⟩⟩)

/-- **Non-vacuity of the lazy new-nominal step.** -/
theorem lazyNN_nonvacuous : ∃ S S' : NS,
    Relation.ReflTransGen (NNext tW clW) (NS.init aW [0, 1]) S ∧ NInv clW [0, 1] aW S ∧
    PStep tW clW S [S'] ∧ ¬ S'.Clash tW.rias ∧ nomC S' = nomC S + 1 := by
  obtain ⟨S, S', hr, hI, -, h⟩ := lazyNN_nonvacuous'
  exact ⟨S, S', hr.mono fun _ _ h => h.nnext, hI, h⟩

end

end ContextCalculus.KoncludeHT
