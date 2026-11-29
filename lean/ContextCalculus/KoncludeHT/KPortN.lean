import ContextCalculus.KoncludeHT.RPort

/-!
# The port's search with nominals: Konclude's test, the port's guards

The nominal state `NS` (`NSearch.lean`) blocks by pairwise ancestor
blocking.  The port blocks by Konclude's optimized test.  Here:

* `NS.KTestN` restates the test (B1–B5) on the nominal state: B2/B3/B5 read
  the edge of the tested node `y` into its parent (as in `QKTest`), B5 the
  full neighbour relation `NS.Nbr` of the parent (tree, lateral, loop), and
  B3a/B4 count the neighbours of the blocker other than its parent
  (`NS.ONbr`: children, lateral nominals, the blocker itself over a loop).
  `NS.KBlockedBy` keeps `2 ≤ w.length` of `NS.BlockedBy`, so individual and
  nominal positions are never blocked and never block.
* `KPStepN B` is the port's search for a direct blocking `B` that blocks at
  least what the a-path of ancestor `KTestN` blocks (`NBAnc`): every non-generating rule of
  the restricted search (`NGStep`: the label rules, the `≤` merge including
  merges into nominals, the nominal rule, the restricted new-nominal step) at a
  node that `B` does not block indirectly, and the generating rule at a node
  not blocked by `B` whose **proper ancestors are quiet** (`QuietN`: their
  `∀`, transitive `∀`, choose and `≤` rules are saturated and no generating
  rule is applicable there).  This is the port's scheduler as found in the
  Rust (shallowest node with pending work first; a node generates only when
  its ancestors have no pending work); nothing is required of the node
  itself, of its siblings or of deeper nodes, and the order of `≤` merges
  and `∃`/`≥` within one node is free.
* `ktest_of_pwN`: under these guards a node that pairwise blocking blocks by
  `w` passes `KTestN` against `w` (a-path).  Only the blocker `w`, a proper
  ancestor of the generating node, needs to be quiet: B2 and B3a follow from
  the rules at `w` on its parent, whose label is the label of the parent of
  the blocked node.
* `kportN_rstep`: every step of `KPStepN` from a state with `NInv` is an
  `RStep`; so the port search terminates from the initial state of every
  ABox (`kportN_acc_init`, from `rnextC_acc_init`) and closes only on
  inconsistent inputs (`kportN_inconsistent`).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

namespace NS

/-- The neighbours of `w` other than its parent. -/
def ONbr (H : List RIA) (S : NS) (w : QNode) (R : Role) (z : QNode) : Prop :=
  S.Nbr H w R z ∧ z ≠ w.dropLast

def KN1 (S : NS) (y w : QNode) : Prop := S.label y ⊆ S.label w

def KN2 (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  ∀ s ∈ S.label w, ∀ R f, s.allFiller = some (R, f) →
    ∀ r' ∈ S.erole y, (SubRole T.rias r'.inverse R → f ∈ S.label y.dropLast) ∧
      ∀ Q : Role, Q.name ∈ T.trans → SubRole T.rias r'.inverse Q → SubRole T.rias Q R →
        s.retarget Q ∈ S.label y.dropLast

def KN3c (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  ∀ s ∈ S.label w, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ r' ∈ S.erole y,
    SubRole T.rias r'.inverse R → (⟨c, true⟩ : XS) ∈ S.label y.dropLast

def KN5 (T : XTerm) (S : NS) (y : QNode) : Prop :=
  ∀ s ∈ S.label y.dropLast, ∀ n R f, s.genPart = some (n, R, f) → 2 ≤ n →
    S.Nbr T.rias y.dropLast R y → f.flip ∈ S.label y

def KN3a (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  ∀ s ∈ S.label w, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ r' ∈ S.erole y,
    SubRole T.rias r'.inverse R →
      (⟨c, true⟩ : XS) ∈ S.label y.dropLast ∨ ∀ ys : List QNode, ys.Nodup →
        (∀ z ∈ ys, S.ONbr T.rias w R z ∧ (⟨c, false⟩ : XS) ∈ S.label z) → ys.length < n

def KN4 (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  ∀ s ∈ S.label w, ∀ n R f, s.genPart = some (n, R, f) →
    (∃ r' ∈ S.erole y, SubRole T.rias r'.inverse R ∧ f ∈ S.label y.dropLast) ∨
    ∃ zs : List QNode, zs.Nodup ∧ zs.length = n ∧ ∀ z ∈ zs, S.ONbr T.rias w R z ∧ f ∈ S.label z

/-- **Konclude's optimized blocking test on the nominal state**, for the
node `y` and the candidate `w`. -/
def KTestN (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  S.KN1 y w ∧ S.KN2 T y w ∧ ((S.KN3c T y w ∧ S.KN5 T y) ∨ (S.KN3a T y w ∧ S.KN4 T y w))

/-- `y` is blocked by Konclude's test against the blockable proper ancestor
`w` of its parent. -/
def KBlockedBy (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  w <+: y.dropLast ∧ 2 ≤ w.length ∧ S.KTestN T y w

def KDBlk (T : XTerm) (S : NS) (y : QNode) : Prop := ∃ w, S.KBlockedBy T y w

end NS

/-- Blocking from a direct blocking `B` on nominal states. -/
def NBBlk (B : NS → QNode → Prop) (S : NS) (y : QNode) : Prop := ∃ z, z <+: y ∧ B S z

def NBInd (B : NS → QNode → Prop) (S : NS) (y : QNode) : Prop := ∃ z, z <+: y ∧ z ≠ y ∧ B S z

/-- `B` blocks at least what Konclude's test against an ancestor blocks by
its a-path (B1, B2, B3a, B4). -/
def NBAnc (B : NS → QNode → Prop) (T : XTerm) : Prop :=
  ∀ S y w, w <+: y.dropLast → 2 ≤ w.length → S.KN1 y w → S.KN2 T y w → S.KN3a T y w →
    S.KN4 T y w → B S y

/-- Direct blocking by Konclude's test against an ancestor. -/
def nkB (T : XTerm) : NS → QNode → Prop := fun S y => S.KDBlk T y

theorem nkB_anc (T : XTerm) : NBAnc (nkB T) T :=
  fun _ _ w h1 h2 b1 b2 b3 b4 => ⟨w, h1, h2, b1, b2, Or.inr ⟨b3, b4⟩⟩

/-- The non-generating rules of the restricted search, applied at `x`. -/
inductive NGStep (T : XTerm) (cl : List XS) (S : NS) (x : QNode) : List NS → Prop
  | not {s p} : s ∈ S.label x → s.notPart = some p → p ∉ S.label x →
      NGStep T cl S x [S.addLabel x p]
  | and {s p q} : s ∈ S.label x → s.andParts = some (p, q) → p ∉ S.label x →
      NGStep T cl S x [S.addLabel x p]
  | and₂ {s p q} : s ∈ S.label x → s.andParts = some (p, q) → q ∉ S.label x →
      NGStep T cl S x [S.addLabel x q]
  | or {s p q} : s ∈ S.label x → s.orParts = some (p, q) → p ∉ S.label x → q ∉ S.label x →
      NGStep T cl S x [S.addLabel x p, S.addLabel x q]
  | all {y s f r} : s ∈ S.label x → s.allFiller = some (r, f) → S.Nbr T.rias x r y →
      f ∉ S.label y → NGStep T cl S x [S.addLabel y f]
  | allTrans {y s f R Q} : s ∈ S.label x → s.allFiller = some (Q, f) → R.name ∈ T.trans →
      SubRole T.rias R Q → S.Nbr T.rias x R y → s.retarget R ∉ S.label y →
      NGStep T cl S x [S.addLabel y (s.retarget R)]
  | rule {ρ : XLRule} : ρ ∈ T.rules → (∀ t ∈ ρ.trig, t ∈ S.label x) → ρ.cons ∉ S.label x →
      NGStep T cl S x [S.addLabel x ρ.cons]
  | domain {y} {δ : XDomainRule} : δ ∈ T.domains → S.Nbr T.rias x δ.role y →
      δ.cons ∉ S.label x → NGStep T cl S x [S.addLabel x δ.cons]
  | choose {y s n r c} : s ∈ S.label x → s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y →
      (⟨c, false⟩ : XS) ∉ S.label y → (⟨c, true⟩ : XS) ∉ S.label y →
      NGStep T cl S x [S.addLabel y ⟨c, false⟩, S.addLabel y ⟨c, true⟩]
  | merge {s n r c} {ys : List QNode} {Gs : List NS} :
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (x.length = 1 → ∀ y ∈ ys, 2 ≤ y.length → y.dropLast = x) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z →
        (CanMerge x y z ∧ (y.length = 1 → nlvl z ≤ nlvl y) ∧ S.merge y z ∈ Gs) ∨
        (CanMerge x z y ∧ (z.length = 1 → nlvl y ≤ nlvl z) ∧ S.merge z y ∈ Gs)) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ CanMerge x y z ∧
        (y.length = 1 → nlvl z ≤ nlvl y) ∧ S' = S.merge y z) →
      NGStep T cl S x Gs
  | nom {i} : (⟨.nom i, false⟩ : XS) ∈ S.label x → S.ind i ∈ S.alive → x ≠ S.ind i →
      NGStep T cl S x [S.merge x (S.ind i)]
  | ni {y s n r c i} {ms ws : List QNode} : x.length = 1 → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → 2 ≤ y.length → y.dropLast ≠ x →
      (⟨c, false⟩ : XS) ∈ S.label y →
      (∀ z, z ∈ ms ↔ S.NIW T.rias x r c z ∧ ¬ S.Neq y z) →
      (∀ z, z ∈ ws ↔ S.NIW T.rias x r c z) →
      niPos x (cl.idxOf s) i ∉ S.created →
      NGStep T cl S x (ms.map (S.merge y) ++ [S.convertW x r c y (niPos x (cl.idxOf s) i) ws])

/-- A generating rule is applicable at `x` (for the port's blocking `B`). -/
def NGenApp (B : NS → QNode → Prop) (T : XTerm) (S : NS) (x : QNode) : Prop :=
  x ∈ S.alive ∧ ¬ NBBlk B S x ∧ ∃ s ∈ S.label x, ∃ n r f, s.genPart = some (n, r, f) ∧
    ¬ S.Req T.rias x n r f

/-- `v` has no pending work of the kinds the blocking test reads: its `∀`,
transitive `∀`, choose and `≤` rules are saturated and no generating rule
is applicable at `v`. -/
structure QuietN (B : NS → QNode → Prop) (T : XTerm) (S : NS) (v : QNode) : Prop where
  all : ∀ s ∈ S.label v, ∀ R f, s.allFiller = some (R, f) → ∀ u, S.Nbr T.rias v R u →
    f ∈ S.label u
  trans : ∀ s ∈ S.label v, ∀ Q f, s.allFiller = some (Q, f) → ∀ R : Role, R.name ∈ T.trans →
    SubRole T.rias R Q → ∀ u, S.Nbr T.rias v R u → s.retarget R ∈ S.label u
  choose : ∀ s ∈ S.label v, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ u, S.Nbr T.rias v R u →
    (⟨c, false⟩ : XS) ∈ S.label u ∨ (⟨c, true⟩ : XS) ∈ S.label u
  merge : ∀ s ∈ S.label v, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ ys : List QNode,
    ys.Nodup → ys.length = n + 1 → (∀ u ∈ ys, S.Nbr T.rias v R u ∧ (⟨c, false⟩ : XS) ∈ S.label u) →
    ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → S.Neq y z
  gen : ¬ NGenApp B T S v

/-- **The port's search on nominal states**: non-generating rules wherever
`B` does not block indirectly; the generating rule at an unblocked node of a
clash-free state whose proper ancestors are quiet. -/
inductive KPStepN (B : NS → QNode → Prop) (T : XTerm) (cl : List XS) (S : NS) : List NS → Prop
  | lab {x Gs} : x ∈ S.alive → ¬ NBInd B S x → NGStep T cl S x Gs → KPStepN B T cl S Gs
  | gen {x s n r f} (g : Nat) : ¬ S.Clash T.rias →
      (∀ v, v <+: x → v ≠ x → v ≠ [] → QuietN B T S v) →
      x ∈ S.alive → ¬ NBBlk B S x → s ∈ S.label x → s.genPart = some (n, r, f) →
      ¬ S.Req T.rias x n r f → (∀ v ∈ genPosG x (cl.idxOf s) g n, v ∉ S.created) →
      KPStepN B T cl S [S.mkN x r f (genPosG x (cl.idxOf s) g n)]

variable {B : NS → QNode → Prop} {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox}
  {S : NS}

/-- Every non-generating step is a step of the restricted search. -/
theorem NGStep.rstep {x : QNode} {Gs : List NS} (hx : x ∈ S.alive) (h : NGStep T cl S x Gs) :
    RStep T cl S Gs := by
  have lab : ∀ {v p}, ∀ S' ∈ [S.addLabel v p], NExt S S' ∧ nomC S' = nomC S := by
    intro v p S' hS'; simp at hS'; subst hS'; exact ⟨NExt.addLabel _ _ _, rfl⟩
  have lab2 : ∀ {v p q}, ∀ S' ∈ [S.addLabel v p, S.addLabel v q],
      NExt S S' ∧ nomC S' = nomC S := by
    intro v p q S' hS'; simp at hS'
    rcases hS' with rfl | rfl <;> exact ⟨NExt.addLabel _ _ _, rfl⟩
  cases h with
  | not hs hp hn => exact .base (.not hx trivial hs hp hn) lab
  | and hs hp hn => exact .base (.and hx trivial hs hp hn) lab
  | and₂ hs hp hn => exact .base (.and₂ hx trivial hs hp hn) lab
  | or hs hp h1 h2 => exact .base (.or hx trivial hs hp h1 h2) lab2
  | all hs hf hn hy => exact .base (.all hx trivial hs hf hn hy) lab
  | allTrans hs hf htr hsub hn hy => exact .base (.allTrans hx trivial hs hf htr hsub hn hy) lab
  | rule hρ ht hc => exact .base (.rule hx trivial hρ ht hc) lab
  | domain hδ hn hc => exact .base (.domain hx trivial hδ hn hc) lab
  | choose hs hp hn h1 h2 => exact .base (.choose hx trivial hs hp hn h1 h2) lab2
  | merge hs hp hnd hl hall hres hex hcov honly =>
      exact .merge hx trivial hs hp hnd hl hall hres hex hcov honly
  | nom hn hia hne => exact .nom hx trivial hn hia hne
  | ni hl hs hp hnb hy2 hyx hc hms hws hpc => exact .ni hx hl hs hp hnb hy2 hyx hc hms hws hpc

/-! ## Under the guards, pairwise blocking implies Konclude's test -/

theorem dropLast_ne_self_of_pos {w : QNode} (hw : 1 ≤ w.length) : w.dropLast ≠ w := by
  intro h; have := congrArg List.length h; rw [List.length_dropLast] at this; omega

/-- **The key lemma on nominal states.**  If the blocker `w' ++ [j]` of a
pairwise-blocked node `x' ++ [k]` is quiet and the state is clash-free, the
node passes `KTestN` against the blocker (a-path). -/
theorem ktest_of_pwN (hI : NInv cl inds A S) (hnc : ¬ S.Clash T.rias)
    {x' w' : QNode} {k j : Nat} (hza : x' ++ [k] ∈ S.alive) (hwa : w' ++ [j] ∈ S.alive)
    (hw2 : 2 ≤ (w' ++ [j]).length) (hq : QuietN B T S (w' ++ [j]))
    (hwb : ¬ NBBlk B S (w' ++ [j]))
    (hl : S.label (w' ++ [j]) = S.label (x' ++ [k])) (hlp : S.label w' = S.label x')
    (he : S.erole (w' ++ [j]) = S.erole (x' ++ [k])) :
    S.KN1 (x' ++ [k]) (w' ++ [j]) ∧ S.KN2 T (x' ++ [k]) (w' ++ [j]) ∧
      S.KN3a T (x' ++ [k]) (w' ++ [j]) ∧ S.KN4 T (x' ++ [k]) (w' ++ [j]) := by
  have e1 : (x' ++ [k]).dropLast = x' := List.dropLast_concat
  have e3 : (w' ++ [j]).dropLast = w' := List.dropLast_concat
  have hwn : w' ≠ [] := by intro h; subst h; simp at hw2
  have hwa' : w' ∈ S.alive := hI.tree w' j hwa hwn
  have nbrW : ∀ (R : Role), ∀ r' ∈ S.erole (x' ++ [k]), SubRole T.rias r'.inverse R →
      S.Nbr T.rias (w' ++ [j]) R w' := fun R r' hr' hsub =>
    ⟨hwa, hwa', Or.inr (Or.inl ⟨j, rfl, r', he ▸ hr', hsub⟩)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show S.label (x' ++ [k]) ⊆ S.label (w' ++ [j]); rw [hl]
  · intro s hs R f hf r' hr'
    rw [e1, ← hlp]
    refine ⟨fun hsub => hq.all s hs R f hf w' (nbrW R r' hr' hsub),
      fun Q htr h1 h2 => hq.trans s hs R f hf Q htr h2 w' (nbrW Q r' hr' h1)⟩
  · intro s hs n R c hp r' hr' hsub
    rw [e1]
    by_cases hc1 : (⟨c, true⟩ : XS) ∈ S.label x'
    · exact Or.inl hc1
    right
    have hc0 : (⟨c, false⟩ : XS) ∈ S.label x' := by
      rcases hq.choose s hs n R c hp w' (nbrW R r' hr' hsub) with h | h
      · exact hlp ▸ h
      · exact absurd (hlp ▸ h) hc1
    intro ys hnd hall
    by_contra hlen; push Not at hlen
    set ys' := w' :: ys.take n
    have hnot : w' ∉ ys.take n := by
      intro hm
      have := (hall w' (List.mem_of_mem_take hm)).1.2
      exact this e3.symm
    have hnd' : ys'.Nodup := List.nodup_cons.2 ⟨hnot, hnd.sublist (List.take_sublist _ _)⟩
    have hlen' : ys'.length = n + 1 := by simp [ys']; omega
    have hall' : ∀ y ∈ ys', S.Nbr T.rias (w' ++ [j]) R y ∧ (⟨c, false⟩ : XS) ∈ S.label y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨nbrW R r' hr' hsub, hlp ▸ hc0⟩
      · obtain ⟨⟨hn, -⟩, hzc⟩ := hall y (List.mem_of_mem_take hy)
        exact ⟨hn, hzc⟩
    exact hnc ⟨_, hwa, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨s, hs, n, R, c, hp, ys', hnd', hlen', hq.merge s hs n R c hp ys' hnd' hlen' hall', hall'⟩)))))⟩
  · intro s hs n R f hg
    rw [e1]
    have hreq : S.Req T.rias (w' ++ [j]) n R f := by
      by_contra hreq
      exact hq.gen ⟨hwa, hwb, s, hs, n, R, f, hg, hreq⟩
    obtain ⟨zs, hnd, hlen, hall, -⟩ := hreq
    by_cases hu : w' ∈ zs
    · left
      obtain ⟨⟨⟨-, -, ⟨k', hk', -⟩ | ⟨j', hj', r'', h2, h3⟩ | ⟨r'', hr'', -⟩ | ⟨hself, -⟩⟩, -⟩, hfu⟩ :=
        hall w' hu
      · have := congrArg List.length hk'; simp at this
      · have hjj : j' = j := by
          have := List.append_inj' hj' rfl; simpa using this.2.symm
        subst hjj
        exact ⟨r'', (he ▸ h2 : r'' ∈ S.erole (x' ++ [k])), h3, (hlp ▸ hfu : f ∈ S.label x')⟩
      · exfalso
        exact (hI.latShape _ hwa _ hwa' _ hr'').2 (Or.inr ⟨hw2, e3.symm⟩)
      · exfalso; have := congrArg List.length hself; simp at this
    · right
      refine ⟨zs, hnd, hlen, fun z hz => ⟨⟨(hall z hz).1.1, ?_⟩, (hall z hz).2⟩⟩
      rw [e3]; intro h; exact hu (h ▸ hz)

theorem nbind_prefix {v x : QNode} (hv : v <+: x) (h : NBInd B S v) : NBBlk B S x := by
  obtain ⟨u, hu, -, hd⟩ := h; exact ⟨u, hu.trans hv, hd⟩

theorem nbblk_prefix {v x : QNode} (hv : v <+: x) (h : NBBlk B S v) : NBBlk B S x := by
  obtain ⟨u, hu, hd⟩ := h; exact ⟨u, hu.trans hv, hd⟩

/-- **Under the guards, the generating step is a step of the restricted
search**: a node not blocked by `B` is not blocked by pairwise blocking. -/
theorem pnot_blkN (hB : NBAnc B T) (hI : NInv cl inds A S) (hnc : ¬ S.Clash T.rias)
    {x : QNode} (hx : x ∈ S.alive) (hpre : ∀ v, v <+: x → v ≠ x → v ≠ [] → QuietN B T S v)
    (hkb : ¬ NBBlk B S x) : ¬ S.Blk x := by
  rintro ⟨z, hzx, w, hwz, hw2, hl, hlp, he⟩
  apply hkb
  suffices h : S.KN1 z w ∧ S.KN2 T z w ∧ S.KN3a T z w ∧ S.KN4 T z w from
    ⟨z, hzx, hB _ _ w hwz hw2 h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  have hz0 : z ≠ [] := by
    intro h; subst h; have := hwz.length_le
    simp only [List.dropLast_nil, List.length_nil] at this; omega
  have hw0 : w ≠ [] := by intro h; subst h; simp at hw2
  obtain ⟨x', k, rfl⟩ := (List.eq_nil_or_concat z).resolve_left hz0
  obtain ⟨w', j, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw0
  simp only [List.concat_eq_append] at hzx hwz hw2 hl hlp he ⊢
  have e1 : (x' ++ [k]).dropLast = x' := List.dropLast_concat
  have e3 : (w' ++ [j]).dropLast = w' := List.dropLast_concat
  rw [e1] at hwz hlp; rw [e3] at hlp
  have hza : x' ++ [k] ∈ S.alive := hI.alive_prefix hx hzx (by simp)
  have hx'z : x' <+: x' ++ [k] := List.prefix_append _ _
  have hwx : w' ++ [j] <+: x := hwz.trans (hx'z.trans hzx)
  have hwa : w' ++ [j] ∈ S.alive := hI.alive_prefix hx hwx (by simp)
  have hwne : w' ++ [j] ≠ x := by
    intro h
    have h1 := hwz.length_le; have h2 := hzx.length_le
    rw [h] at h1; simp at h1 h2; omega
  exact ktest_of_pwN hI hnc hza hwa hw2 (hpre _ hwx hwne (by simp))
    (fun h => hkb (nbblk_prefix hwx h)) hl hlp he

/-- **Every step of the port search is a step of the restricted search**
(from a state with the search invariant). -/
theorem kportN_rstep (hB : NBAnc B T) (hI : NInv cl inds A S) {Gs : List NS}
    (h : KPStepN B T cl S Gs) : RStep T cl S Gs := by
  cases h with
  | lab hx _ h => exact h.rstep hx
  | @gen x s n r f g hnc hpre hx hkb hs hp hreq hfresh =>
      refine .base (.gen g hx (pnot_blkN hB hI hnc hx hpre hkb) hs hp hreq hfresh) ?_
      intro S' hS'
      simp at hS'; subst hS'
      have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have hlen : ∀ p ∈ genPosG x (cl.idxOf s) g n, p.length ≠ 1 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hp
        have := List.length_pos_of_ne_nil hxn
        simp; omega
      exact ⟨NExt.mkN _ _ _ _ fun v hv ha => hfresh v hv (hI.aliveC ha),
        congrArg Finset.card (nomC_union hlen S.created)⟩

/-! ## Termination and soundness of the port search -/

/-- The port search restricted to states with the invariant. -/
def KPI (B : NS → QNode → Prop) (T : XTerm) (cl : List XS) (inds : List Nat) (A : XABox)
    (S : NS) (Gs : List NS) : Prop :=
  NInv cl inds A S ∧ KPStepN B T cl S Gs

theorem kpi_portSound (hB : NBAnc B T) : PortSound T cl (KPI B T cl inds A) :=
  fun _ _ h => kportN_rstep hB h.1 h.2

/-- **Termination of the port search with nominals**, from the initial
state of every ABox (every strategy within the guards, every alternative). -/
theorem kportN_acc_init (hB : NBAnc B T) (hcl : NClosed T cl)
    (hI : NInv cl inds A (NS.init A inds)) :
    Acc (fun S' S => BNextC T (KPStepN B T cl) S S') (NS.init A inds) := by
  have h1 := bport_acc (kpi_portSound (cl := cl) (inds := inds) (A := A) hB)
    (rnextC_acc_init hcl hI)
  suffices ∀ S, Acc (fun S' S => BNextC T (KPI B T cl inds A) S S') S → NInv cl inds A S →
      Acc (fun S' S => BNextC T (KPStepN B T cl) S S') S from this _ h1 hI
  intro S hacc
  induction hacc with
  | intro S _ ih =>
      intro hIS
      refine Acc.intro S fun S' ⟨hc, Gs, hs, hm⟩ => ?_
      exact ih S' ⟨hc, Gs, ⟨hIS, hs⟩, hm⟩ ((kportN_rstep hB hIS hs).ninv hcl hIS S' hm)

theorem kportN_closes (hB : NBAnc B T) (hcl : NClosed T cl) {S : NS} (hIS : NInv cl inds A S)
    (h : BCloses T (KPStepN B T cl) S) : RCloses T cl S := by
  induction h with
  | clash hc => exact .clash hc
  | step hs _ ih =>
      have hr := kportN_rstep hB hIS hs
      exact .step hr fun S' hm => ih S' hm (hr.ninv hcl hIS S' hm)

/-- **Soundness of the port search with nominals.** -/
theorem kportN_inconsistent (hB : NBAnc B T) (hcl : NClosed T cl) {O : XTBox}
    (hT : XSound T O) (hI : NInv cl inds A (NS.init A inds))
    (h : BCloses T (KPStepN B T cl) (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A :=
  r_inconsistent_of_closes hT (kportN_closes hB hcl hI h)

/-- **Dichotomy**: the port search from the initial state closes or reaches a
clash-free state where no port step applies. -/
theorem kportN_decide (hB : NBAnc B T) (hcl : NClosed T cl)
    (hI : NInv cl inds A (NS.init A inds)) :
    BCloses T (KPStepN B T cl) (NS.init A inds) ∨
      ∃ S', Relation.ReflTransGen (BNextC T (KPStepN B T cl)) (NS.init A inds) S' ∧
        (¬ ∃ Gs, KPStepN B T cl S' Gs) ∧ ¬ S'.Clash T.rias :=
  bport_decide (kportN_acc_init hB hcl hI)

end

end ContextCalculus.KoncludeHT
