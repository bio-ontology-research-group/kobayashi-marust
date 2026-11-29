import ContextCalculus.KoncludeHT.Cert.NOCheck

/-!
# Graph check without a label table

`FG.checkG` (`NFCheck.lean`, `NOCheck.lean`) takes a label table over the
whole closure and re-checks it at every node against one evaluation step:
closure size × nodes per graph, which is what times out on large TBoxes.

Here the table is *defined* by evaluation: `FG.lazy` replaces `tabO` by
`evL`, the structural evaluation of a concept over the graph (atoms from
`atm`, `Self` concepts from the written table).  Then the table agrees with
one evaluation step by definition (`lazy_eval`), except for `Self` concepts,
which are checked.  What is left per node is the GCIs (indexed by an atom of
the left side: a GCI whose left side needs an atom the node lacks holds
there), the NN condition on the closure's number restrictions at nominal
nodes, the transitive-role condition on the closure's quantifiers (only when
there are transitive roles), and per blocked node the optimized blocking
conditions on the closure's quantifiers.  The closure-only conditions
(`chkClosure`, simple roles in counts) are checked once, not per graph.

`lzOK_checkG`: the cheap check implies the full `checkG` of the lazy graph,
so every theorem about `checkG` (`fgG_nonsub`, `fgG_sat`, `fgG_consistent`)
applies.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.KoncludeHT

namespace FG

variable (F : FG) (sup : Role → List Role) (sl : List Role)

/-- Evaluation of a concept at a node, by structure. -/
def evL : XC → QNode → Bool
  | .top, _ => true
  | .bottom, _ => false
  | .atom a, x => (F.atm x).contains a
  | .nom i, x => x == F.indN i
  | .not c, x => !evL c x
  | .and c d, x => evL c x && evL d x
  | .or c d, x => evL c x || evL d x
  | .some r c, x => (F.cands x).any fun y => F.nbB sup sl x r y && evL c (F.rep y)
  | .all r c, x => (F.cands x).all fun y => !F.nbB sup sl x r y || evL c (F.rep y)
  | .atLeast n r c, x => Decidable.decide (n ≤
      (((F.cands x).filter fun y => F.nbB sup sl x r y && evL c (F.rep y)).dedup).length)
  | .atMost n r c, x => Decidable.decide
      ((((F.cands x).filter fun y => F.nbB sup sl x r y && evL c (F.rep y)).dedup).length ≤ n)
  | .self r, x => F.tabO (.self r) x
  | .allw _ _, _ => false

/-- The graph with the evaluation as its table. -/
def lazy : FG := { F with tabO := fun c x => F.evL sup sl c x }

theorem lazy_tab (c : XC) (x : QNode) : (F.lazy sup sl).tab c x = F.evL sup sl c x := by
  cases c <;> rfl

theorem lazy_nbB : (F.lazy sup sl).nbB sup sl = F.nbB sup sl := rfl
theorem lazy_cands : (F.lazy sup sl).cands = F.cands := rfl
theorem lazy_rep : (F.lazy sup sl).rep = F.rep := rfl

/-- The table agrees with one evaluation step, except at `Self` concepts. -/
theorem lazy_eval (x : QNode) (c : XC) (hc : ∀ r, c ≠ .self r) :
    (F.lazy sup sl).tab c x = (F.lazy sup sl).evalOne sup sl x c := by
  cases c with
  | self r => exact absurd rfl (hc r)
  | atLeast n r c =>
    rw [lazy_tab]; simp only [evalOne, succs, lazy_nbB, lazy_cands, lazy_rep, lazy_tab, evL]
  | atMost n r c =>
    rw [lazy_tab]; simp only [evalOne, succs, lazy_nbB, lazy_cands, lazy_rep, lazy_tab, evL]
  | _ => rw [lazy_tab]; simp only [evalOne, lazy_nbB, lazy_cands, lazy_rep, lazy_tab, evL] <;> rfl

/-- An atom the left side of a GCI needs. -/
def key : XC → Option Nat
  | .atom a => some a
  | .and c _ => key c
  | _ => none

theorem key_atm {c : XC} {a : Nat} (hk : key c = some a) {x : QNode} (h : F.evL sup sl c x = true) :
    (F.atm x).contains a = true := by
  induction c with
  | atom b => simp only [key] at hk; cases hk; exact h
  | and c d ih _ => simp only [key] at hk; simp only [evL, Bool.and_eq_true] at h; exact ih hk h.1
  | _ => simp [key] at hk

/-- Concepts the NN condition looks at. -/
def isCnt : XC → Bool
  | .atMost _ _ _ => true
  | .atLeast (_ + 1) _ _ => true
  | _ => false

/-- Quantifiers and number restrictions. -/
def isQ : XC → Bool
  | .all _ _ | .some _ _ | .atLeast _ _ _ | .atMost _ _ _ => true
  | _ => false

theorem nnOK_of {x : QNode} {c : XC} (h : isCnt c = false) : F.nnOK sup x c = true := by
  cases c with
  | atLeast n r d => cases n <;> simp_all [nnOK, isCnt]
  | atMost => simp [isCnt] at h
  | _ => rfl

theorem transOK_of {X : XTBox} {x : QNode} {c : XC} (h : isQ c = false ∨ X.trans = []) :
    F.transOK sup sl X x c = true := by
  rcases h with h | h
  · cases c <;> simp_all [transOK, isQ]
  · cases c <;> simp [transOK, transR, h]

variable (cs : Std.HashSet XC)

theorem optC_of {trans : List Nat} {y x w : QNode} {c : XC} (h : isQ c = false) :
    F.optC sup cs sl trans y x w c = true := by
  simp only [optC]
  generalize (!F.tab c w) = b
  cases c <;> cases b <;> simp_all [isQ, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller,
    XS.atLeastPart]

/-- Per-graph part of the lazy check (on `F`; the theorems are about `F.lazy`). -/
def lzNode (X : XTBox) (cnt qs : List XC) (gix : Std.HashMap Nat (List XGCI)) (rest : List XGCI)
    (x : QNode) : Bool :=
  let L := F.lazy sup sl
  L.blkB x ||
  (sl.all (fun r => L.tab (.self r) x == L.evalOne sup sl x (.self r)) &&
   (x.length != 1 || cnt.all (L.nnOK sup x)) &&
   (X.trans.isEmpty || qs.all (L.transOK sup sl X x)) &&
   rest.all (fun g => L.tab (gciC g) x) &&
   (F.atm x).toList.all (fun a => (gix.getD a []).all fun g => L.tab (gciC g) x))

def lzOK (X : XTBox) (A : XABox) (cnt qs : List XC) (gix : Std.HashMap Nat (List XGCI))
    (rest : List XGCI) : Bool :=
  let L := F.lazy sup sl
  X.chains.isEmpty &&
  (L.leftRoles sl X.trans).all (fun r =>
    (sup r == supsOf X.rias r) && (sup r.inverse == supsOf X.rias r.inverse) &&
    closedR X.rias (supsOf X.rias r) && closedR X.rias (supsOf X.rias r.inverse)) &&
  L.chkShape && L.chkLat && L.chkABox A &&
  L.nodes.all (F.lzNode sup sl X cnt qs gix rest) &&
  (L.nodes.all (fun y => y.dropLast == [] || L.blkB y.dropLast || !L.blkB y ||
      (3 ≤ y.length && qs.all (L.optC sup cs sl X.trans y y.dropLast (L.rep y)))) ||
   L.chkPair cs)

/-- The closure-only conditions, checked once for all graphs. -/
def lzGlob (X : XTBox) (A : XABox) (gix : Std.HashMap Nat (List XGCI)) : Bool :=
  chkClosure sup cs sl X A && (countRoles cs.toList).all (simpleB sup X.trans) &&
  X.gcis.all (fun g => match key g.lhs with
    | some a => (gix.getD a []).contains g
    | none => true)

theorem lzOK_checkG {X : XTBox} {A : XABox} {cnt qs : List XC} {gix : Std.HashMap Nat (List XGCI)}
    {rest : List XGCI}
    (hcnt : ∀ c ∈ cs.toList, isCnt c = true → c ∈ cnt)
    (hqs : ∀ c ∈ cs.toList, isQ c = true → c ∈ qs)
    (hrest : ∀ g ∈ X.gcis, key g.lhs = none → g ∈ rest)
    (hg : lzGlob sup sl cs X A gix = true)
    (h : F.lzOK sup sl cs X A cnt qs gix rest = true) :
    (F.lazy sup sl).checkG sup cs sl X A = true := by
  simp only [lzGlob, Bool.and_eq_true] at hg
  obtain ⟨⟨hclo, hsimp⟩, hgix⟩ := hg
  simp only [lzOK, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hch, hroles⟩, hsh⟩, hlat⟩, hab⟩, hnodes⟩, hblk⟩ := h
  have hsl : sl = selfs cs.toList := by
    simp only [chkClosure, Bool.and_eq_true, beq_iff_eq] at hclo; exact hclo.1.1.1
  have hcore : (F.lazy sup sl).core sup cs sl X A = true := by
    simp only [core, chkRoles, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hch, hroles, hsimp⟩, hclo⟩, hsh⟩, hlat⟩, hab⟩, ?_⟩
    refine List.all_eq_true.2 fun x hx => ?_
    have hn := List.all_eq_true.1 hnodes x hx
    simp only [lzNode, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hn
    simp only [chkNode, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    rcases hn with hb | ⟨⟨⟨⟨⟨hself, hnn⟩, htr⟩, hrs⟩, hix⟩⟩
    · exact Or.inl hb
    refine Or.inr ⟨fun c hc => ⟨⟨?_, ?_⟩, ?_⟩, fun g hgm => ?_⟩
    · by_cases hs : ∃ r, c = .self r
      · obtain ⟨r, rfl⟩ := hs
        have hr : r ∈ sl := by rw [hsl]; exact mem_selfs.2 hc
        exact hself r hr
      · exact lazy_eval F sup sl x c (fun r he => hs ⟨r, he⟩)
    · rcases hnn with hnn | hnn
      · exact Or.inl (by simpa using hnn)
      · cases hcc : isCnt c
        · exact Or.inr (nnOK_of _ sup hcc)
        · exact Or.inr (hnn c (hcnt c hc hcc))
    · rcases htr with htr | htr
      · exact transOK_of _ sup sl (Or.inr (by simpa using htr))
      · cases hq : isQ c
        · exact transOK_of _ sup sl (Or.inl hq)
        · exact htr c (hqs c hc hq)
    · cases hk : key g.lhs with
      | none => exact hrs g (hrest g hgm hk)
      | some a =>
        cases ha : (F.atm x).contains a
        · -- the left side fails at `x`
          rw [lazy_tab]
          simp only [gciC, evL, Bool.or_eq_true, Bool.not_eq_true']
          left
          cases hl : F.evL sup sl g.lhs x
          · rfl
          · have := key_atm F sup sl hk hl; rw [ha] at this; cases this
        · have hm : a ∈ (F.atm x).toList := Std.HashSet.mem_toList.2 (Std.HashSet.contains_iff_mem.1 ha)
          have hgi := List.all_eq_true.1 hgix g hgm
          simp only [hk] at hgi
          exact hix a hm g (List.contains_iff_mem.1 hgi)
  simp only [checkG, Bool.or_eq_true]
  rcases hblk with hopt | hpair
  · right
    simp only [checkO, Bool.and_eq_true]
    refine ⟨hcore, ?_⟩
    simp only [chkOpt, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hopt ⊢
    intro y hy
    rcases hopt y hy with h1 | ⟨h3, hq⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h3, fun c hc => ?_⟩
      cases hqc : isQ c
      · exact optC_of _ sup sl cs hqc
      · exact hq c (hqs c hc hqc)
  · left
    simp only [check, Bool.and_eq_true]
    exact ⟨hcore, hpair⟩

end FG

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.FG.lzOK_checkG
