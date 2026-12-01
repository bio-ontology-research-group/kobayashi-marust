import ContextCalculus.KoncludeHT.Cert.NFCheck
import ContextCalculus.KoncludeHT.NOModel

/-!
# Graph certificates under Konclude's optimized blocking

The port blocks with Konclude's optimized blocking test (B1–B5, Horrocks and
Sattler's optimized SHIQ blocking; `is_label_concept_optimized_blocking`),
not with pairwise blocking: a blocker may be the blocked node's own parent or
a node under a different parent, as long as the blocked node's parent meets
the blocker's universal, at-most and generating restrictions towards its
predecessor.  Such graphs fail `chkPair` (`NFCheck.lean`).

`chkOpt` checks, for every directly blocked node `y = x ++ [k]` with blocker
`w = rep y`, the a-path conditions of `NOFinal` (`NOModel.lean`): B2 (every
`∀S.f` of `w` that reaches back over the incoming role of `y` holds at `x`,
with its transitive retargets), B3 (`≤ n S.c` of `w`: `x` lacks `c`, or
fewer than `n` other `S`-neighbours of `w` have `c`), B4 (every generating
concept of `w` is met by `x` over the incoming role, or by `n` neighbours of
`w` other than its parent), and that the parent of `y` is blockable.  B1 and
the clash freedom of blocked nodes hold by construction (a blocked node's
label is its blocker's).  `nofinal`: the check gives `NOFinal` with the
c-path never used, so `nomodel_of_final` unravels the graph into a model.

`checkG` accepts a graph that passes either blocking check; `fgG_nonsub`,
`fgG_sat`, `fgG_consistent` are the OWL statements for both.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.KoncludeHT

namespace FG

variable (F : FG) (sup : Role → List Role) (cs : Std.HashSet XC) (sl : List Role)

/-- Membership in the label of `z` (the table at its representative). -/
def labB (z : QNode) (s : XS) : Bool := cs.contains s.c && (s.neg == !F.tab s.c (F.rep z))

/-- Neighbours of `w` other than its parent whose label has `f`. -/
def oSuccs (w : QNode) (S : Role) (f : XS) : List QNode :=
  ((F.cands w).filter fun z => F.nbB sup sl w S z && z != w.dropLast && F.labB cs z f).dedup

/-- B2, B3 (a-path) and B4 (a-path) for the closure concept `c` of blocker
`w` against the blocked node `y` with parent `x`. -/
def optC (trans : List Nat) (y x w : QNode) (c : XC) : Bool :=
  let s : XS := ⟨c, !F.tab c w⟩
  (match s.allFiller with
   | some (S, f) => (F.erole y).all fun r' =>
       (!(sup r'.inverse).contains S || F.labB cs x f) &&
       (transR trans).all fun R =>
         !((sup r'.inverse).contains R && (sup R).contains S) || F.labB cs x (s.retarget R)
   | none => true) &&
  (match s.atMostPart with
   | some (n, S, d) => (F.erole y).all fun r' =>
       !(sup r'.inverse).contains S || F.labB cs x ⟨d, true⟩ ||
         Decidable.decide ((F.oSuccs sup cs sl w S ⟨d, false⟩).length < n)
   | none => true) &&
  (match s.genPart with
   | some (n, S, f) => (F.erole y).any (fun r' => (sup r'.inverse).contains S && F.labB cs x f) ||
       Decidable.decide (n ≤ (F.oSuccs sup cs sl w S f).length)
   | none => true)

/-- Optimized blocking (a-path) at every directly blocked node. -/
def chkOpt (trans : List Nat) : Bool :=
  F.nodes.all fun y => y.dropLast == [] || F.blkB y.dropLast || !F.blkB y ||
    (3 ≤ y.length && cs.toList.all (F.optC sup cs sl trans y y.dropLast (F.rep y)))

def checkO (X : XTBox) (A : XABox) : Bool := F.core sup cs sl X A && F.chkOpt sup cs sl X.trans

/-- The graph check: pairwise or optimized blocking. -/
def checkG (X : XTBox) (A : XABox) : Bool := F.check sup cs sl X A || F.checkO sup cs sl X A

section Sound

variable {F : FG} {sup : Role → List Role} {cs : Std.HashSet XC} {sl : List Role}
  {X : XTBox} {A : XABox}

theorem labB_iff {z : QNode} {s : XS} :
    F.labB cs z s = true ↔ s ∈ (F.toNG cs.toList).label z := by
  show _ ↔ s ∈ F.lab cs.toList (F.rep z)
  rw [lab_mem, labB, Bool.and_eq_true, beq_iff_eq, mem_cl]

variable (hk : Ok F sup cs sl X A)
include hk

theorem oSuccs_spec {w : QNode} (hw : w ∈ F.nodes) (hwb : F.blkB w = false) {S : Role} {f : XS}
    {z : QNode} (hz : z ∈ F.oSuccs sup cs sl w S f) :
    (F.toNG cs.toList).ONbr X.rias w S z ∧ f ∈ (F.toNG cs.toList).label z := by
  simp only [oSuccs, List.mem_dedup, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
  exact ⟨⟨(nnbr_iff hk hw hwb S z).2 hz.2.1.1, hz.2.1.2⟩, labB_iff.1 hz.2.2⟩

theorem oSuccs_sub {w : QNode} (hw : w ∈ F.nodes) (hwb : F.blkB w = false) {S : Role} {f : XS}
    {ys : List QNode}
    (hys : ∀ z ∈ ys, (F.toNG cs.toList).ONbr X.rias w S z ∧ f ∈ (F.toNG cs.toList).label z) :
    ys ⊆ F.oSuccs sup cs sl w S f := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hys z hz
  simp only [oSuccs, List.mem_dedup, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨cand_of_nnbr hk hw hwb h1, ⟨(nnbr_iff hk hw hwb S z).1 h1, h2⟩, labB_iff.2 h3⟩

/-- What a directly blocked node gives. -/
theorem db_info (ho : F.chkOpt sup cs sl X.trans = true) {x : QNode} {k : Nat}
    (h : (F.toNG cs.toList).DB x k) :
    x ∈ F.nodes ∧ F.blkB x = false ∧ x ++ [k] ∈ F.nodes ∧ F.blkB (x ++ [k]) = true ∧
      F.rep (x ++ [k]) ∈ F.nodes ∧ F.blkB (F.rep (x ++ [k])) = false ∧ 2 ≤ x.length ∧
      ∀ c ∈ cs.toList, F.optC sup cs sl X.trans (x ++ [k]) x (F.rep (x ++ [k])) c = true := by
  obtain ⟨hxb, hy, hyb⟩ := h
  have hxb' : F.blkB x = false := by simpa [toNG] using hxb
  have hyb' : F.blkB (x ++ [k]) = true := hyb
  have hy' : x ++ [k] ∈ F.nodes := (mem_G hk).1 hy
  have hx0 : x ≠ [] := by
    intro h; subst h
    have := ((hk.shape _ hy').1).2
    simp only [List.nil_append, List.length_singleton, not_true_eq_false, false_or] at this hyb'
    rw [this] at hyb'; cases hyb'
  have hx : x ∈ F.nodes := by
    have := ((hk.shape _ hy').1).1
    simp only [List.dropLast_concat] at this
    rcases this with h | ⟨h, -⟩
    · exact absurd h hx0
    · exact mem_nodes.2 h
  have hrep := (hk.shape _ hy').2
  simp only [List.dropLast_concat] at hrep
  rcases hrep with (h | h) | ⟨⟨hr1, hr2⟩, -⟩
  · exact absurd h hx0
  · rw [hxb'] at h; cases h
  have hq := List.all_eq_true.1 ho _ hy'
  simp only [List.dropLast_concat, Bool.or_eq_true, beq_iff_eq, hxb', hyb', Bool.not_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  rcases hq with ((h | h) | h) | ⟨h3, hc⟩
  · exact absurd h hx0
  · cases h
  · cases h
  refine ⟨hx, hxb', hy', hyb', mem_nodes.2 hr1, hr2, ?_, hc⟩
  simp at h3; omega

theorem rep_rep {y : QNode} (h : F.blkB (F.rep y) = false) : F.rep (F.rep y) = F.rep y := rep_unb h

/-- **The check gives Konclude's optimized-blocking finality** (a-path only). -/
theorem nofinal (ho : F.chkOpt sup cs sl X.trans = true) :
    NOFinal (xtop X) (F.toNG cs.toList) (fun _ => False) := by
  have hc := ncore hk
  have hrias : (xtop X).rias = X.rias := rfl
  have hlabrep : ∀ {y}, F.blkB (F.rep y) = false →
      (F.toNG cs.toList).label ((F.toNG cs.toList).rep y) = F.lab cs.toList (F.rep y) := by
    intro y h; show F.lab cs.toList (F.rep (F.rep y)) = _; rw [rep_rep hk h]
  -- the label element of `w` for a closure concept
  have hsw : ∀ {y s}, F.blkB (F.rep y) = false → s ∈ (F.toNG cs.toList).label ((F.toNG cs.toList).rep y) →
      s.c ∈ cs.toList ∧ s = ⟨s.c, !F.tab s.c (F.rep y)⟩ := by
    intro y s h hs
    rw [hlabrep h, lab_mem] at hs
    exact ⟨hs.1, by rcases s with ⟨c, b⟩; simp only at hs ⊢; rw [hs.2]⟩
  refine { root_out := hc.root_out, tree := hc.tree, nom_unb := hc.nom_unb, down := hc.down, rep_node := hc.rep_node, rep_self := hc.rep_self, lat_symm := hc.lat_symm, lat_node := hc.lat_node, lat_tree := hc.lat_tree, ind_node := hc.ind_node, noW := hc.noW, selfNeg := hc.selfNeg, nomPos := hc.nomPos, nomNeg := hc.nomNeg, clash := hc.clash, not := hc.not, and := hc.and, or := hc.or, rule := hc.rule, domain := hc.domain, all := hc.all, allTrans := hc.allTrans, atLeast := hc.atLeast, ex := hc.ex, nn := hc.nn, db_par := ?_, cb_blk := ?_, cb_par := ?_, sub := ?_, b2 := ?_, b3c := ?_, b5 := ?_, b3a := ?_, b4 := ?_, dclash := ?_, ddomain := ?_, atMost := ?_ }
  · intro x k h; exact (db_info hk ho h).2.2.2.2.2.2.1
  · intro y h; exact h.elim
  · intro y h; exact h.elim
  · intro x k h
    obtain ⟨-, -, -, -, -, hwb, -⟩ := db_info hk ho h
    intro s hs
    show s ∈ F.lab cs.toList (F.rep (F.rep (x ++ [k])))
    rw [rep_rep hk hwb]; exact hs
  · intro x k h s hs S f hsf r' hr'
    obtain ⟨hx, hxb, hy, -, -, hwb, -, hopt⟩ := db_info hk ho h
    obtain ⟨hsc, hseq⟩ := hsw hwb hs
    have hr'' : r' ∈ F.erole (x ++ [k]) := by simpa [toNG] using hr'
    have hlr := left_erole (sl := sl) (X := X) hy hr''
    have hq := hopt _ hsc
    have hs' := hseq.symm
    simp only [optC, hs', hsf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at hq
    obtain ⟨hq1, hq2⟩ := hq.1.1 r' hr''
    refine ⟨fun hS => ?_, fun R hR h1 h2 => ?_⟩
    · rcases hq1 with h' | h'
      · exact absurd (((sub_iff hk hlr S).2).1 hS) (fun hm => by rw [List.contains_iff_mem.2 hm] at h'; cases h')
      · exact labB_iff.1 h'
    · have hR' : R.name ∈ X.trans := hR
      rcases hq2 R (mem_transR hR') with h' | h'
      · simp only [Bool.and_eq_false_iff] at h'
        rcases h' with h' | h'
        · exact absurd (((sub_iff hk hlr R).2).1 h1) (fun hm => by rw [List.contains_iff_mem.2 hm] at h'; cases h')
        · exact absurd (((sub_iff hk (left_trans hR') S).1).1 h2) (fun hm => by rw [List.contains_iff_mem.2 hm] at h'; cases h')
      · exact labB_iff.1 h'
  · intro x k _ h; exact h.elim
  · intro x k _ h; exact h.elim
  · intro x k h _ s hs n S c hsp r' hr' hS
    obtain ⟨hx, hxb, hy, -, hw, hwb, -, hopt⟩ := db_info hk ho h
    obtain ⟨hsc, hseq⟩ := hsw hwb hs
    have hr'' : r' ∈ F.erole (x ++ [k]) := by simpa [toNG] using hr'
    have hlr := left_erole (sl := sl) (X := X) hy hr''
    have hq := hopt _ hsc
    have hs' := hseq.symm
    simp only [optC, hs', hsp, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, decide_eq_true_eq] at hq
    rcases hq.1.2 r' hr'' with (h' | h') | h'
    · exact absurd (((sub_iff hk hlr S).2).1 hS) (fun hm => by rw [List.contains_iff_mem.2 hm] at h'; cases h')
    · exact Or.inl (labB_iff.1 h')
    · refine Or.inr fun ys hnd hys => ?_
      rw [hrias] at hys
      exact Nat.lt_of_le_of_lt (List.subperm_of_subset hnd (oSuccs_sub hk hw hwb hys)).length_le h'
  · intro x k h _ s hs n S f hsp
    obtain ⟨hx, hxb, hy, -, hw, hwb, -, hopt⟩ := db_info hk ho h
    obtain ⟨hsc, hseq⟩ := hsw hwb hs
    have hq := hopt _ hsc
    have hs' := hseq.symm
    simp only [optC, hs', hsp, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      List.contains_iff_mem, decide_eq_true_eq] at hq
    rcases hq.2 with ⟨r', hr'', hS, hf⟩ | hn
    · have hlr := left_erole (sl := sl) (X := X) hy hr''
      exact Or.inl ⟨r', by simpa [toNG] using hr'', ((sub_iff hk hlr S).2).2 hS, labB_iff.1 hf⟩
    · refine Or.inr ⟨(F.oSuccs sup cs sl (F.rep (x ++ [k])) S f).take n,
        (List.nodup_dedup _).sublist (List.take_sublist _ _), by simp [Nat.min_eq_left hn],
        fun z hz => ?_⟩
      rw [hrias]
      exact oSuccs_spec hk hw hwb (List.mem_of_mem_take hz)
  · intro x k h c ⟨h1, h2⟩
    obtain ⟨-, -, -, -, -, hwb, -⟩ := db_info hk ho h
    have e : (F.toNG cs.toList).label (x ++ [k]) = F.lab cs.toList (F.rep (x ++ [k])) := rfl
    rw [e, lab_pos] at h1; rw [e, lab_neg] at h2
    rw [h1.2] at h2; cases h2.2
  · intro x k _ δ hδ; simp [xtop] at hδ
  · intro x hx hxb s hs n r c hp
    obtain ⟨hs1, hs2⟩ := hc.atMost x hx hxb s hs n r c hp
    refine ⟨hs1, fun y _ => ?_, hs2⟩
    have hxb' : F.blkB x = false := by simpa [toNG] using hxb
    rw [label_unb hk hxb', lab_mem] at hs
    have hcc : c ∈ cs.toList := by
      rcases s with ⟨c', b⟩
      cases c' <;> cases b <;> simp only [XS.atMostPart, reduceCtorEq] at hp
      · rename_i m r'' d
        cases m with
        | zero => simp at hp
        | succ m =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          exact sub_mem hk hs.1 (by simp [subs])
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact sub_mem hk hs.1 (by simp [subs])
    have := lab_of_tab hk (y := y) hcc
    cases ht : F.tab c (F.rep y) <;> rw [ht] at this
    · exact Or.inr this
    · exact Or.inl this

end Sound

section OWLLink

variable {F : FG} {sup : Role → List Role} {cs : Std.HashSet XC} {sl : List Role}
  {X : XTBox} {A : XABox} {σ : Sig} {O : OWL.Ontology}

theorem ok_of_checkO (h : F.checkO sup cs sl X A = true) : Ok F sup cs sl X A :=
  ok_of_core (by simp only [checkO, Bool.and_eq_true] at h; exact h.1)

theorem ok_of_checkG (h : F.checkG sup cs sl X A = true) : Ok F sup cs sl X A := by
  simp only [checkG, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ok_of_check h
  · exact ok_of_checkO h

/-- The model of a graph passing either blocking check, as an OWL model of the source. -/
theorem fgG_model (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.checkG sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false) :
    ∃ (D : Type) (J : OWL.Interp OWL.DatatypeMap.trivial D) (d : D), OWL.Model O J ∧
      ∀ a, (J.cls (σ.cn a) d ↔ (⟨.atom a, false⟩ : XS) ∈ (F.toNG cs.toList).label x) := by
  simp only [checkG, Bool.or_eq_true] at h
  rcases h with h | h
  · exact fg_model hσ htr h hx hxb
  have hk := ok_of_checkO h
  have ho : F.chkOpt sup cs sl X.trans = true := by
    simp only [checkO, Bool.and_eq_true] at h; exact h.2
  obtain ⟨D, I, hO, hA, hmod⟩ := nomodel_of_final (nofinal hk ho) hk.chains (xtop_complete X)
    (abox_types hk) (abox_roles hk) (abox_diff hk)
  obtain ⟨d, -, hat⟩ := hmod x ((mem_G hk).2 (mem_nodes.2 hx)) (by simp [toNG, hxb])
  have hm := xtoOWL_modelA (σ.cn_inj hσ) (σ.rn_inj hσ) (σ.inm_inj hσ) I d hO hA
  refine ⟨D, _, d, σ.trOnt_model _ (fun _ _ _ h => h) htr hm, fun a => ?_⟩
  constructor
  · rintro ⟨a', ha', hd⟩
    rw [σ.cn_inj hσ ha'] at hd
    exact (hat a).1 hd
  · intro hl; exact ⟨a, rfl, (hat a).2 hl⟩

theorem fgG_nonsub (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.checkG sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false)
    {a b : Nat} (ha : cs.contains (.atom a) = true) (hta : F.tab (.atom a) x = true)
    (htb : F.tab (.atom b) x = false) : ¬ OWL.EntailsSub O (σ.cn a) (σ.cn b) := by
  have hk := ok_of_checkG h
  intro he
  obtain ⟨D, J, d, hm, hat⟩ := fgG_model hσ htr h hx hxb
  have hb := (hat b).1 (@he OWL.DatatypeMap.trivial D ⟨d⟩ J hm d ((hat a).2 (by
    rw [label_unb hk hxb, lab_pos]; exact ⟨mem_cl.2 ha, hta⟩)))
  rw [label_unb hk hxb, lab_pos] at hb
  rw [htb] at hb; cases hb.2

theorem fgG_sat (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.checkG sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false)
    {a : Nat} (ha : cs.contains (.atom a) = true) (hta : F.tab (.atom a) x = true) :
    ¬ OWL.Unsatisfiable O (σ.cn a) := by
  have hk := ok_of_checkG h
  intro hu
  obtain ⟨D, J, d, hm, hat⟩ := fgG_model hσ htr h hx hxb
  exact @hu OWL.DatatypeMap.trivial D ⟨d⟩ J hm d ((hat a).2 (by
    rw [label_unb hk hxb, lab_pos]; exact ⟨mem_cl.2 ha, hta⟩))

theorem fgG_consistent (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.checkG sup cs sl X A = true) : ¬ OWL.Inconsistent O := by
  have hk := ok_of_checkG h
  intro hi
  have hd : F.mem F.dflt = true := hk.dflt1
  have hdb : F.blkB F.dflt = false := by
    rcases ((hk.shape _ (mem_nodes.2 hd)).1).2 with h' | h'
    · exact absurd hk.dflt2 h'
    · exact h'
  obtain ⟨D, J, d, hm, -⟩ := fgG_model hσ htr h hd hdb
  exact @hi OWL.DatatypeMap.trivial D ⟨d⟩ J hm

end OWLLink

end FG

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.FG.fgG_nonsub
#print axioms ContextCalculus.KoncludeHT.Cert.FG.fgG_sat
#print axioms ContextCalculus.KoncludeHT.Cert.FG.fgG_consistent
