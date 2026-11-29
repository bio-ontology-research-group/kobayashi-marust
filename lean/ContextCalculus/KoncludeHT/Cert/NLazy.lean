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

/-! ## Role-relevance filter for the optimized-blocking conditions

At a directly blocked node `y` with blocker `w`, B2 and B3 for a quantifier
`Q S.d` of `w` only matter when `S` is a super-role of the inverse of `y`'s
incoming role (or of a transitive role below it), and B4 only when `w`'s
parent is an `S`-neighbour of `w` (otherwise the neighbours of `w` other than
its parent are all its `S`-neighbours, so the evaluation of `Q S.d` at `w`
already gives the count).  Quantifiers whose role is in neither list hold
without evaluation (`optC_skip`). -/

/-- The role of a quantifier or number restriction. -/
def qRole : XC → Option Role
  | .all r _ | .some r _ | .atLeast _ r _ | .atMost _ r _ => some r
  | _ => none

/-- Roles for which B2 and B3 at a node blocking `y` can say something. -/
def relL (trans : List Nat) (y : QNode) : List Role :=
  (F.erole y).flatMap fun r' =>
    sup r'.inverse ++ ((transR trans).filter fun R => (sup r'.inverse).contains R).flatMap sup

/-- Roles by which `w`'s parent can be a neighbour of `w`. -/
def parL (w : QNode) : List Role :=
  (F.erole w).flatMap (fun r' => sup r'.inverse) ++
  ((F.adj w).filter (·.1 == w.dropLast)).flatMap (fun p => sup p.2) ++
  sl.flatMap (fun r' => sup r' ++ sup r'.inverse)

theorem relL_inv {trans : List Nat} {y : QNode} {r' S : Role} (hr : r' ∈ F.erole y)
    (hS : S ∉ F.relL sup trans y) : (sup r'.inverse).contains S = false := by
  cases h : (sup r'.inverse).contains S
  · rfl
  · exact absurd (List.mem_flatMap.2 ⟨r', hr, List.mem_append_left _ (List.contains_iff_mem.1 h)⟩) hS

theorem relL_trans {trans : List Nat} {y : QNode} {r' S R : Role} (hr : r' ∈ F.erole y)
    (hS : S ∉ F.relL sup trans y) (hR : R ∈ transR trans) (hRr : (sup r'.inverse).contains R = true) :
    (sup R).contains S = false := by
  cases h : (sup R).contains S
  · rfl
  · refine absurd (List.mem_flatMap.2 ⟨r', hr, List.mem_append_right _ ?_⟩) hS
    exact List.mem_flatMap.2 ⟨R, List.mem_filter.2 ⟨hR, hRr⟩, List.contains_iff_mem.1 h⟩

theorem parL_nb {w : QNode} {S : Role} (hS : S ∉ F.parL sup sl w) :
    F.nbB sup sl w S w.dropLast = false := by
  simp only [parL, List.mem_append, List.mem_flatMap, List.mem_filter, beq_iff_eq, not_or,
    not_exists, not_and] at hS
  obtain ⟨⟨h2, h3⟩, h4⟩ := hS
  cases h : F.nbB sup sl w S w.dropLast
  · rfl
  · exfalso
    simp only [nbB, treeB, latB, loopE, loopB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
    rcases h with ⟨-, (⟨⟨hne, heq⟩, -⟩ | ⟨-, r', hr, hs⟩)⟩ | ⟨-, p, hp, hp1, hs⟩ |
      ⟨-, r', hr, -, hs⟩
    · -- the parent's parent is never `w` itself
      have hl := congrArg List.length heq
      simp only [List.length_dropLast] at hl
      have : w.length ≠ 0 := fun h0 => hne (by simp [List.length_eq_zero_iff.1 h0])
      omega
    · exact h2 r' hr hs
    · exact h3 p ⟨hp, hp1⟩ hs
    · rcases hs with hs | hs
      · exact (h4 r' hr).1 hs
      · exact (h4 r' hr).2 hs

/-- Without the parent as an `S`-neighbour, the other `S`-neighbours are all of them. -/
theorem oSuccs_lazy {w : QNode} {S : Role} {d : XC} {b : Bool} (hd : cs.contains d = true)
    (hp : F.nbB sup sl w S w.dropLast = false) :
    (F.lazy sup sl).oSuccs sup cs sl w S ⟨d, b⟩ =
      ((F.cands w).filter fun z => F.nbB sup sl w S z && (b == !F.evL sup sl d (F.rep z))).dedup := by
  simp only [oSuccs, labB, lazy_nbB, lazy_cands, lazy_rep, lazy_tab, hd, Bool.true_and]
  congr 1
  apply List.filter_congr
  intro z _
  cases hn : F.nbB sup sl w S z
  · rfl
  · have : z ≠ w.dropLast := by rintro rfl; rw [hp] at hn; cases hn
    simp [this]

theorem len_pos_of_any {l : List QNode} {P : QNode → Bool} (h : l.any P = true) :
    1 ≤ (l.filter P).dedup.length := by
  obtain ⟨z, hz, hpz⟩ := List.any_eq_true.1 h
  exact List.length_pos_of_mem (List.mem_dedup.2 (List.mem_filter.2 ⟨hz, hpz⟩))

/-- **Quantifiers with an unrelated role meet B2–B4 without evaluation.** -/
theorem optC_skip {trans : List Nat} {y x w : QNode} {c : XC} {S : Role} (hq : qRole c = some S)
    (hR : S ∉ (F.lazy sup sl).relL sup trans y) (hP : S ∉ (F.lazy sup sl).parL sup sl w)
    (hsub : ∀ d ∈ subs c, cs.contains d = true) :
    (F.lazy sup sl).optC sup cs sl trans y x w c = true := by
  have hp := parL_nb (F.lazy sup sl) sup sl hP
  rw [lazy_nbB] at hp
  have hinv : ∀ r' ∈ (F.lazy sup sl).erole y, (sup r'.inverse).contains S = false :=
    fun r' hr => relL_inv _ sup hr hR
  have htr : ∀ r' ∈ (F.lazy sup sl).erole y, ∀ R ∈ transR trans,
      R ∉ sup r'.inverse ∨ S ∉ sup R := by
    intro r' hr R hRm
    by_cases h : R ∈ sup r'.inverse
    · right
      have := relL_trans _ sup hr hR hRm (List.contains_iff_mem.2 h)
      simpa using this
    · exact Or.inl h
  have hinv' : ∀ r' ∈ (F.lazy sup sl).erole y, S ∉ sup r'.inverse := fun r' hr => by
    simpa using hinv r' hr
  have hev : ∀ d, (fun z => F.nbB sup sl w S z && (false == !F.evL sup sl d (F.rep z))) =
      (fun z => F.nbB sup sl w S z && F.evL sup sl d (F.rep z)) := by
    intro d; funext z; cases F.evL sup sl d (F.rep z) <;> rfl
  cases c with
  | all r0 d =>
    simp only [qRole, Option.some.injEq] at hq; cases hq
    have hd := hsub d (by simp [subs])
    simp only [optC]
    cases hb : (F.lazy sup sl).tab (.all S d) w
    · -- `¬∀S.d` at `w`: generating
      simp only [Bool.not_false, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller, Bool.true_and]
      rw [oSuccs_lazy F sup sl cs hd hp]
      rw [lazy_tab] at hb
      simp only [evL, List.all_eq_false, Bool.or_eq_true, Bool.not_eq_true', not_or] at hb
      obtain ⟨z, hz, hz1, hz2⟩ := hb
      have hany : (F.cands w).any (fun z => F.nbB sup sl w S z && (true == !F.evL sup sl d (F.rep z)))
          = true := List.any_eq_true.2 ⟨z, hz, by simp_all⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (len_pos_of_any hany)
    · simp only [Bool.not_true, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller, XS.atLeastPart,
        Bool.and_true, List.all_eq_true]
      intro r' hr
      simp only [hinv r' hr, Bool.not_false, Bool.true_and, Bool.true_or, List.all_eq_true]
      intro R hRm
      rcases htr r' hr R hRm with h | h <;> simp [h]
  | some r0 d =>
    simp only [qRole, Option.some.injEq] at hq; cases hq
    have hd := hsub d (by simp [subs])
    simp only [optC]
    cases hb : (F.lazy sup sl).tab (.some S d) w
    · simp only [Bool.not_false, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller, XS.atLeastPart,
        Bool.and_true, List.all_eq_true]
      intro r' hr
      simp only [hinv r' hr, Bool.not_false, Bool.true_and, Bool.true_or, List.all_eq_true]
      intro R hRm
      rcases htr r' hr R hRm with h | h <;> simp [h]
    · simp only [Bool.not_true, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller, Bool.true_and]
      rw [oSuccs_lazy F sup sl cs hd hp]
      rw [lazy_tab] at hb
      simp only [evL] at hb
      obtain ⟨z, hz, hpz⟩ := List.any_eq_true.1 hb
      have hany : (F.cands w).any (fun z => F.nbB sup sl w S z && (false == !F.evL sup sl d (F.rep z)))
          = true := List.any_eq_true.2 ⟨z, hz, by simp_all⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (len_pos_of_any hany)
  | atLeast n r0 d =>
    simp only [qRole, Option.some.injEq] at hq; cases hq
    have hd := hsub d (by simp [subs])
    simp only [optC]
    cases hb : (F.lazy sup sl).tab (.atLeast n S d) w
    · cases n <;> simp only [Bool.not_false, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller,
        XS.atLeastPart, Bool.and_true, Bool.true_and, List.all_eq_true]
      intro r' hr; simp [hinv' r' hr]
    · simp only [Bool.not_true, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller, XS.atLeastPart,
        Bool.true_and]
      rw [oSuccs_lazy F sup sl cs hd hp]
      rw [lazy_tab] at hb
      simp only [evL, decide_eq_true_eq] at hb
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      right
      rw [hev]; exact hb
  | atMost n r0 d =>
    simp only [qRole, Option.some.injEq] at hq; cases hq
    have hd := hsub d (by simp [subs])
    simp only [optC]
    cases hb : (F.lazy sup sl).tab (.atMost n S d) w
    · simp only [Bool.not_false, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller,
        XS.atLeastPart, Bool.true_and]
      rw [oSuccs_lazy F sup sl cs hd hp]
      rw [lazy_tab] at hb
      simp only [evL, decide_eq_false_iff_not, Nat.not_le] at hb
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      right
      rw [hev]; exact hb
    · simp only [Bool.not_true, XS.allFiller, XS.atMostPart, XS.genPart, XS.exFiller,
        XS.atLeastPart, Bool.and_true, Bool.true_and, List.all_eq_true]
      intro r' hr
      simp [hinv' r' hr]
  | _ => simp [qRole] at hq

/-- B2–B4 at the blocker, skipping quantifiers with an unrelated role. -/
def optF (trans : List Nat) (y x w : QNode) (R P : Std.HashSet Role) (c : XC) : Bool :=
  (match qRole c with
   | some S => !R.contains S && !P.contains S
   | none => false) || F.optC sup cs sl trans y x w c

/-- The optimized-blocking conditions at a directly blocked node `y`. -/
def optY (trans : List Nat) (qs : List XC) (y : QNode) : Bool :=
  let R := Std.HashSet.ofList (F.relL sup trans y)
  let P := Std.HashSet.ofList (F.parL sup sl (F.rep y))
  qs.all (F.optF sup sl cs trans y y.dropLast (F.rep y) R P)

theorem optY_optC {trans : List Nat} {qs : List XC} {y : QNode} {c : XC} (hc : c ∈ qs)
    (hsub : ∀ d ∈ subs c, cs.contains d = true)
    (h : (F.lazy sup sl).optY sup sl cs trans qs y = true) :
    (F.lazy sup sl).optC sup cs sl trans y y.dropLast ((F.lazy sup sl).rep y) c = true := by
  have h1 := List.all_eq_true.1 h c hc
  simp only [optF, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · split at h1
    · rename_i S hS
      simp only [Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_ofList] at h1
      obtain ⟨h1a, h1b⟩ := h1
      refine optC_skip F sup sl cs hS (fun hm => ?_) (fun hm => ?_) hsub
      · rw [List.contains_iff_mem.2 hm] at h1a; cases h1a
      · rw [List.contains_iff_mem.2 hm] at h1b; cases h1b
    · cases h1
  · exact h1

/-- A quantifier whose role is a super-role of a transitive role. -/
def transRel (trans : List Nat) (c : XC) : Bool :=
  match qRole c with
  | some S => (transR trans).any fun R => (sup R).contains S
  | none => false

/-- The transitive-role condition holds without evaluation for other concepts. -/
theorem transOK_rel {X : XTBox} {x : QNode} {c : XC} (h : transRel sup X.trans c = false) :
    F.transOK sup sl X x c = true := by
  cases c with
  | all S d =>
    simp only [transRel, qRole, List.any_eq_false] at h
    simp only [transOK, Bool.or_eq_true, List.all_eq_true]
    exact Or.inr fun R hR => Or.inl (by simpa using h R hR)
  | some S d =>
    simp only [transRel, qRole, List.any_eq_false] at h
    simp only [transOK, Bool.or_eq_true, List.all_eq_true]
    exact Or.inr fun R hR => Or.inl (by simpa using h R hR)
  | _ => rfl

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

/-- The super-role table is right at `r` (checked once per role, `lzGlob`). -/
def roleOK (X : XTBox) (r : Role) : Bool :=
  (sup r == supsOf X.rias r) && (sup r.inverse == supsOf X.rias r.inverse) &&
    closedR X.rias (supsOf X.rias r) && closedR X.rias (supsOf X.rias r.inverse)

def lzOK (X : XTBox) (A : XABox) (cnt qs qt : List XC) (gix : Std.HashMap Nat (List XGCI))
    (rest : List XGCI) (good : Std.HashSet Role) : Bool :=
  let L := F.lazy sup sl
  X.chains.isEmpty &&
  (L.leftRoles sl X.trans).all (fun r => good.contains r) &&
  L.chkShape && L.chkLat && L.chkABox A &&
  L.nodes.all (F.lzNode sup sl X cnt qt gix rest) &&
  (L.nodes.all (fun y => y.dropLast == [] || L.blkB y.dropLast || !L.blkB y ||
      (3 ≤ y.length && L.optY sup sl cs X.trans qs y)) ||
   L.chkPair cs)

/-- The closure-only conditions, checked once for all graphs. -/
def lzGlob (X : XTBox) (A : XABox) (gix : Std.HashMap Nat (List XGCI)) (good : Std.HashSet Role) :
    Bool :=
  chkClosure sup cs sl X A && (countRoles cs.toList).all (simpleB sup X.trans) &&
  good.toList.all (roleOK sup X) &&
  X.gcis.all (fun g => match key g.lhs with
    | some a => (gix.getD a []).contains g
    | none => true)

theorem lzOK_checkG {X : XTBox} {A : XABox} {cnt qs qt : List XC} {gix : Std.HashMap Nat (List XGCI)}
    {rest : List XGCI} {good : Std.HashSet Role}
    (hcnt : ∀ c ∈ cs.toList, isCnt c = true → c ∈ cnt)
    (hqs : ∀ c ∈ cs.toList, isQ c = true → c ∈ qs)
    (hqt : ∀ c ∈ cs.toList, isQ c = true → transRel sup X.trans c = true → c ∈ qt)
    (hrest : ∀ g ∈ X.gcis, key g.lhs = none → g ∈ rest)
    (hg : lzGlob sup sl cs X A gix good = true)
    (h : F.lzOK sup sl cs X A cnt qs qt gix rest good = true) :
    (F.lazy sup sl).checkG sup cs sl X A = true := by
  simp only [lzGlob, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hclo, hsimp⟩, hgood⟩, hgix⟩ := hg
  simp only [lzOK, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hch, hroles0⟩, hsh⟩, hlat⟩, hab⟩, hnodes⟩, hblk⟩ := h
  have hroles : ((F.lazy sup sl).leftRoles sl X.trans).all (fun r =>
      (sup r == supsOf X.rias r) && (sup r.inverse == supsOf X.rias r.inverse) &&
      closedR X.rias (supsOf X.rias r) && closedR X.rias (supsOf X.rias r.inverse)) = true := by
    refine List.all_eq_true.2 fun r hr => ?_
    have h1 := List.all_eq_true.1 hroles0 r hr
    have h2 := List.all_eq_true.1 hgood r
      (Std.HashSet.mem_toList.2 (Std.HashSet.contains_iff_mem.1 h1))
    simpa [roleOK] using h2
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
        · cases ht : transRel sup X.trans c
          · exact transOK_rel _ sup sl ht
          · exact htr c (hqt c hc hq ht)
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
      · have hsubc : ∀ d ∈ subs c, cs.contains d = true := by
          simp only [chkClosure, Bool.and_eq_true, List.all_eq_true] at hclo
          exact (hclo.1.1.2 c hc).1.2
        exact optY_optC F sup sl cs (hqs c hc hqc) hsubc hq
  · left
    simp only [check, Bool.and_eq_true]
    exact ⟨hcore, hpair⟩

end FG

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.FG.lzOK_checkG
#print axioms ContextCalculus.KoncludeHT.Cert.FG.optC_skip
