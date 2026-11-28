import ContextCalculus.KoncludeHT.QSearch

/-!
# The SHOIQ + Self search: state, rules, soundness

States are nominal forests over path-named positions, as in `NModel`: the
depth-1 positions are nominal nodes (the ABox individuals at `indPos i`,
and the nominals the NN rule creates at `nnPos`), deeper positions are
blockable tree nodes.  Besides tree edges (`erole` of the child) a state has
lateral edges `lat` (kept symmetric: every edge is stored with its inverse)
and the node `ind i` of each individual.

Edges are added through `addE`, which files an edge between a parent and
its child as a tree edge and every other edge as a lateral one, so the
forest shape is kept by construction.

Rules: the SHIQ rules of `QSearch` over the SHOIQ neighbour relation (tree,
lateral, `Self` loop), the generating rule (`∃`, `≥`) at fresh tree
positions, the `≤` merge restricted to merges that keep the forest
(`CanMerge`: a blockable node into a nominal, two nominals, or a child into
a sibling, into the parent of its parent, or (below a nominal) into any
node outside its subtree), the nominal rule (a node with `{i}` is merged into
the node of `i`), and the NN rule (Horrocks–Sattler): at a nominal node with
`≤n R.C` and a blockable lateral `R`-neighbour with `C`, guess `1 ≤ m ≤ n`,
create `m` new pairwise unequal nominal nodes with `C` and add `≤m R.C`.
Merging prunes the subtree of the merged node and moves its edges.

Theorem: a closed search over the initial state of an ABox has no model of
TBox and ABox (`n_inconsistent_of_closes`).
-/

namespace ContextCalculus.KoncludeHT

structure NS where
  alive : Finset QNode
  created : Finset QNode
  label : QNode → Finset XS
  erole : QNode → Finset Role
  lat : QNode → QNode → Finset Role
  neq : Finset (QNode × QNode)
  ind : Nat → QNode

/-- The position of an ABox individual. -/
def indPos (i : Nat) : QNode := [Nat.pair 0 i]

/-- The tree positions the generating rule creates at `x` for the
descriptor with closure index `k`, in generation `g` (any `g` whose
positions are fresh). -/
def genPosG (x : QNode) (k g n : Nat) : List QNode :=
  (List.range n).map fun i => x ++ [Nat.pair k (Nat.pair g i)]

/-- The positions of the nominals the NN rule creates at `x` for the
descriptor with closure index `k`, in generation `g`. -/
def nnPos (x : QNode) (k g m : Nat) : List QNode :=
  (List.range m).map fun i => [Nat.pair (Nat.pair (Nat.pair (x.headD 0) k) g + 1) i]

/-- A parent–child pair (in either order) of blockable tree nodes or of a
nominal and its child. -/
@[reducible] def TreeRel (u v : QNode) : Prop :=
  (2 ≤ v.length ∧ u = v.dropLast) ∨ (2 ≤ u.length ∧ v = u.dropLast)

def redirect (y z v : QNode) : QNode := if v = y then z else v

/-- Merging `y` into `z` keeps the forest when called from the `≤` rule at
`x`: a blockable node into a nominal, two nominals, a blockable node into its
parent (the edge becomes a `Self` loop), or a child of `x` into a sibling or
into the parent of `x`. -/
def CanMerge (x y z : QNode) : Prop :=
  (y.length = 1 ∧ z.length = 1) ∨ (2 ≤ y.length ∧ z.length = 1) ∨
    (2 ≤ y.length ∧ z = y.dropLast) ∨
    (2 ≤ y.length ∧ 2 ≤ z.length ∧ y.dropLast = x ∧ (z.dropLast = x ∨ x.dropLast = z))

namespace NS

variable (H : List RIA) (S : NS)

def Loop (x : QNode) (r : Role) : Prop :=
  ∃ r', (⟨.self r', false⟩ : XS) ∈ S.label x ∧ (SubRole H r' r ∨ SubRole H r'.inverse r)

/-- Tree child, tree parent, lateral neighbour, or the node itself over a
`Self` loop. -/
def Nbr (x : QNode) (r : Role) (y : QNode) : Prop :=
  x ∈ S.alive ∧ y ∈ S.alive ∧
    ((∃ k, y = x ++ [k] ∧ ∃ r' ∈ S.erole y, SubRole H r' r) ∨
     (∃ k, x = y ++ [k] ∧ ∃ r' ∈ S.erole x, SubRole H r'.inverse r) ∨
     (∃ r' ∈ S.lat x y, SubRole H r' r) ∨ (y = x ∧ S.Loop H x r))

def Neq (y z : QNode) : Prop := (y, z) ∈ S.neq ∨ (z, y) ∈ S.neq

/-- Pairwise blocking by a blockable proper ancestor of the parent. -/
def BlockedBy (y w : QNode) : Prop :=
  w <+: y.dropLast ∧ 2 ≤ w.length ∧
    S.label w = S.label y ∧ S.label w.dropLast = S.label y.dropLast ∧ S.erole w = S.erole y

def DBlk (y : QNode) : Prop := ∃ w, S.BlockedBy y w
def Blk (y : QNode) : Prop := ∃ z, z <+: y ∧ S.DBlk z
def Ind (y : QNode) : Prop := ∃ z, z <+: y ∧ z ≠ y ∧ S.DBlk z

/-- The side condition of the non-generating rules: none.  They apply at
every alive node, also below a blocked node; this makes the relation larger
than one that skips indirectly blocked nodes, so its termination covers every
such restriction, and it contains the non-generating steps of the port's
search, which skips the nodes *its* blocking (Konclude's test) blocks
(`KPortN.lean`). -/
def Act (_S : NS) (_y : QNode) : Prop := True

/-- The neighbours that count for a generating rule: at a nominal node, only
children and nominals (blockable lateral neighbours may become blocked). -/
def RNbr (x : QNode) (r : Role) (z : QNode) : Prop :=
  S.Nbr H x r z ∧ (x.length = 1 → z.length = 1 ∨ z.dropLast = x)

def Req (x : QNode) (n : Nat) (r : Role) (f : XS) : Prop :=
  ∃ zs : List QNode, zs.Nodup ∧ zs.length = n ∧ (∀ z ∈ zs, S.RNbr H x r z ∧ f ∈ S.label z) ∧
    ∀ y ∈ zs, ∀ z ∈ zs, y ≠ z → S.Neq y z

/-- `m` pairwise unequal nominal `r`-neighbours with `c` (what the NN rule
provides). -/
def NReq (x : QNode) (m : Nat) (r : Role) (c : XC) : Prop :=
  ∃ zs : List QNode, zs.Nodup ∧ zs.length = m ∧
    (∀ z ∈ zs, S.Nbr H x r z ∧ (⟨c, false⟩ : XS) ∈ S.label z ∧ z.length = 1) ∧
    ∀ y ∈ zs, ∀ z ∈ zs, y ≠ z → S.Neq y z

def Clash : Prop :=
  ∃ x ∈ S.alive,
    (∃ c, (⟨c, false⟩ : XS) ∈ S.label x ∧ (⟨c, true⟩ : XS) ∈ S.label x) ∨
    (⟨.bottom, false⟩ : XS) ∈ S.label x ∨ (⟨.top, true⟩ : XS) ∈ S.label x ∨
    (∃ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∈ S.label x) ∨ (x, x) ∈ S.neq ∨
    (∃ r, (⟨.self r, true⟩ : XS) ∈ S.label x ∧ S.Nbr H x r x) ∨
    (∃ s ∈ S.label x, ∃ n r c, s.atMostPart = some (n, r, c) ∧ ∃ ys : List QNode, ys.Nodup ∧
      ys.length = n + 1 ∧ (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → S.Neq y z) ∧
      ∀ y ∈ ys, S.Nbr H x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)

def addLabel (x : QNode) (s : XS) : NS :=
  { S with label := Function.update S.label x (insert s (S.label x)) }

/-- Add the edges `E u v` (`u → v`): parent–child pairs as tree edges,
everything else as symmetric lateral edges. -/
def addE (E : QNode → QNode → Finset Role) : NS :=
  { S with
    erole := fun v => S.erole v ∪ E v.dropLast v ∪ (E v v.dropLast).image Role.inverse
    lat := fun u v => if TreeRel u v then S.lat u v else
      S.lat u v ∪ E u v ∪ (E v u).image Role.inverse }

/-- Fresh nodes `ps` with label `{fl}`, pairwise unequal, without edges. -/
def mk0 (fl : XS) (ps : List QNode) : NS :=
  { S with
    alive := S.alive ∪ ps.toFinset
    created := S.created ∪ ps.toFinset
    label := fun v => if v ∈ ps then {fl} else S.label v
    neq := S.neq ∪ (ps.toFinset ×ˢ ps.toFinset).filter (fun p => p.1 ≠ p.2) }

def newE (x : QNode) (r : Role) (ps : List QNode) : QNode → QNode → Finset Role :=
  fun u v => if u = x ∧ v ∈ ps then {r} else ∅

/-- Fresh `r`-neighbours `ps` of `x` with label `{fl}`, pairwise unequal. -/
def mkN (x : QNode) (r : Role) (fl : XS) (ps : List QNode) : NS :=
  (S.mk0 fl ps).addE (newE x r ps)

/-- The edges of `y` moved to `z`: lateral edges and the incoming tree edge
(unless `z` is the parent of `y`: then the edge becomes a `Self` loop). -/
def mergeE (y z : QNode) : QNode → QNode → Finset Role := fun u v =>
  (if u = z then S.lat y v else ∅) ∪ (if v = z then S.lat u y else ∅) ∪
    (if u = z ∧ v = z then S.lat y y else ∅) ∪
    (if 2 ≤ y.length ∧ u = y.dropLast ∧ v = z ∧ z ≠ y.dropLast then S.erole y else ∅)

/-- The `Self` loops a merge of `y` into its parent creates. -/
def selfLoops (y z : QNode) : Finset XS :=
  if 2 ≤ y.length ∧ z = y.dropLast then (S.erole y).image fun r => ⟨.self r, false⟩ else ∅

def merge0 (y z : QNode) : NS :=
  { S with
    alive := S.alive.filter fun v => ¬ y <+: v
    label := Function.update S.label z (S.label z ∪ S.label y ∪ S.selfLoops y z)
    neq := S.neq.image fun p => (redirect y z p.1, redirect y z p.2)
    ind := fun i => redirect y z (S.ind i) }

/-- Merge `y` into `z`, pruning the subtree of `y`. -/
def merge (y z : QNode) : NS := (S.merge0 y z).addE (S.mergeE y z)

end NS

open NS

/-- The NN alternatives: `m = 1, …, n` new nominals. -/
def NS.nnAlts (S : NS) (x : QNode) (k g n : Nat) (r : Role) (c : XC) : List NS :=
  (List.range n).map fun i =>
    (S.mkN x r ⟨c, false⟩ (nnPos x k g (i + 1))).addLabel x ⟨.atMost (i + 1) r c, false⟩

/-- The SHOIQ + Self rule relation. -/
inductive NStep (T : XTerm) (cl : List XS) (S : NS) : List NS → Prop
  | not {x s p} : x ∈ S.alive → S.Act x → s ∈ S.label x → s.notPart = some p →
      p ∉ S.label x → NStep T cl S [S.addLabel x p]
  | and {x s p q} : x ∈ S.alive → S.Act x → s ∈ S.label x → s.andParts = some (p, q) →
      p ∉ S.label x → NStep T cl S [S.addLabel x p]
  | and₂ {x s p q} : x ∈ S.alive → S.Act x → s ∈ S.label x → s.andParts = some (p, q) →
      q ∉ S.label x → NStep T cl S [S.addLabel x q]
  | or {x s p q} : x ∈ S.alive → S.Act x → s ∈ S.label x → s.orParts = some (p, q) →
      p ∉ S.label x → q ∉ S.label x → NStep T cl S [S.addLabel x p, S.addLabel x q]
  | all {x y s f r} : x ∈ S.alive → S.Act x → s ∈ S.label x → s.allFiller = some (r, f) →
      S.Nbr T.rias x r y → f ∉ S.label y → NStep T cl S [S.addLabel y f]
  | allTrans {x y s f R Q} : x ∈ S.alive → S.Act x → s ∈ S.label x →
      s.allFiller = some (Q, f) → R.name ∈ T.trans → SubRole T.rias R Q → S.Nbr T.rias x R y →
      s.retarget R ∉ S.label y → NStep T cl S [S.addLabel y (s.retarget R)]
  | rule {x} {ρ : XLRule} : x ∈ S.alive → S.Act x → ρ ∈ T.rules →
      (∀ t ∈ ρ.trig, t ∈ S.label x) → ρ.cons ∉ S.label x → NStep T cl S [S.addLabel x ρ.cons]
  | domain {x y} {δ : XDomainRule} : x ∈ S.alive → S.Act x → δ ∈ T.domains →
      S.Nbr T.rias x δ.role y → δ.cons ∉ S.label x → NStep T cl S [S.addLabel x δ.cons]
  | choose {x y s n r c} : x ∈ S.alive → S.Act x → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∉ S.label y →
      (⟨c, true⟩ : XS) ∉ S.label y →
      NStep T cl S [S.addLabel y ⟨c, false⟩, S.addLabel y ⟨c, true⟩]
  | gen {x s n r f} (g : Nat) : x ∈ S.alive → ¬ S.Blk x → s ∈ S.label x →
      s.genPart = some (n, r, f) → ¬ S.Req T.rias x n r f →
      (∀ v ∈ genPosG x (cl.idxOf s) g n, v ∉ S.created) →
      NStep T cl S [S.mkN x r f (genPosG x (cl.idxOf s) g n)]
  | merge {x s n r c} {ys : List QNode} {Gs : List NS} : x ∈ S.alive → S.Act x →
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z →
        (CanMerge x y z ∧ S.merge y z ∈ Gs) ∨ (CanMerge x z y ∧ S.merge z y ∈ Gs)) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ CanMerge x y z ∧
        S' = S.merge y z) →
      NStep T cl S Gs
  /-- The nominal rule: a node with `{i}` is merged into the node of `i`. -/
  | nom {x i} : x ∈ S.alive → S.Act x → (⟨.nom i, false⟩ : XS) ∈ S.label x →
      S.ind i ∈ S.alive → x ≠ S.ind i → NStep T cl S [S.merge x (S.ind i)]
  /-- The NN rule at a nominal node. -/
  | nn {x y s n r c} (g : Nat) : x ∈ S.alive → x.length = 1 → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → 2 ≤ y.length → y.dropLast ≠ x →
      (⟨c, false⟩ : XS) ∈ S.label y →
      ¬ (∃ m, 1 ≤ m ∧ m ≤ n ∧ (⟨.atMost m r c, false⟩ : XS) ∈ S.label x ∧
        S.NReq T.rias x m r c) →
      (∀ v ∈ nnPos x (cl.idxOf s) g n, v ∉ S.created) →
      NStep T cl S (S.nnAlts x (cl.idxOf s) g n r c)

inductive NCloses (T : XTerm) (cl : List XS) : NS → Prop
  | clash {S : NS} : S.Clash T.rias → NCloses T cl S
  | step {S : NS} {Gs : List NS} : NStep T cl S Gs → (∀ S' ∈ Gs, NCloses T cl S') →
      NCloses T cl S

/-- The initial state of an ABox over the individuals `inds` (the ABox
individuals and the nominals of the TBox): one nominal node per
individual, labelled with its nominal and its asserted types; role
assertions as lateral edges; `different` assertions as inequalities. -/
def NS.init (A : XABox) (inds : List Nat) : NS where
  alive := (inds.map indPos).toFinset
  created := (inds.map indPos).toFinset
  label v := ((inds.filter (fun i => indPos i = v)).map (fun i => (⟨.nom i, false⟩ : XS))).toFinset ∪
    ((A.types.filter (fun p => p.1 ∈ inds ∧ indPos p.1 = v)).map
      (fun p => (⟨p.2, false⟩ : XS))).toFinset
  erole _ := ∅
  lat u v := ((A.roles.filter (fun p => p.2.1 ∈ inds ∧ p.2.2 ∈ inds ∧ indPos p.2.1 = u ∧
      indPos p.2.2 = v)).map (·.1)).toFinset ∪
    ((A.roles.filter (fun p => p.2.1 ∈ inds ∧ p.2.2 ∈ inds ∧ indPos p.2.1 = v ∧
      indPos p.2.2 = u)).map (fun p => p.1.inverse)).toFinset
  neq := ((A.diff.filter (fun p => p.1 ∈ inds ∧ p.2 ∈ inds)).map
    (fun p => (indPos p.1, indPos p.2))).toFinset
  ind i := if i ∈ inds then indPos i else []

/-! ## Invariant and realizations -/

namespace NS

structure Inv0 (S : NS) : Prop where
  aliveC : S.alive ⊆ S.created
  treeC : ∀ x k, x ++ [k] ∈ S.created → x ≠ [] → x ∈ S.created
  emptyL : ∀ v, v ∉ S.created → S.label v = ∅
  emptyE : ∀ v, v ∉ S.created → S.erole v = ∅
  latC : ∀ u v, ∀ r ∈ S.lat u v, u ∈ S.created ∧ v ∈ S.created
  neqC : ∀ p ∈ S.neq, p.1 ∈ S.created ∧ p.2 ∈ S.created
  indC : ∀ i, S.ind i = [] ∨ S.ind i ∈ S.created

variable {D : Type}

def Realizes (S : NS) (I : XInterp D) (f : QNode → D) : Prop :=
  (∀ x ∈ S.alive, ∀ s ∈ S.label x, I.satS s (f x)) ∧
  (∀ x k, x ∈ S.alive → x ++ [k] ∈ S.alive → ∀ r ∈ S.erole (x ++ [k]),
    I.rel r (f x) (f (x ++ [k]))) ∧
  (∀ x ∈ S.alive, ∀ y ∈ S.alive, ∀ r ∈ S.lat x y, I.rel r (f x) (f y)) ∧
  (∀ p ∈ S.neq, p.1 ∈ S.alive → p.2 ∈ S.alive → f p.1 ≠ f p.2) ∧
  (∀ i, S.ind i ∈ S.alive → f (S.ind i) = I.ind i)

variable {S : NS} {I : XInterp D} {f : QNode → D}

theorem Realizes.addLabel (hR : S.Realizes I f) {x : QNode} {s : XS} (hs : I.satS s (f x)) :
    (S.addLabel x s).Realizes I f := by
  refine ⟨?_, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  intro y hy t ht
  by_cases h : y = x
  · subst h
    simp only [NS.addLabel, Function.update_self, Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact hs
    · exact hR.1 y hy t ht
  · simp only [NS.addLabel, Function.update_of_ne h] at ht
    exact hR.1 y hy t ht

theorem Realizes.nbr {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a) (hR : S.Realizes I f)
    {x y : QNode} {r : Role} (h : S.Nbr H x r y) : I.rel r (f x) (f y) := by
  obtain ⟨hx, hy, ⟨k, rfl, r', hr', hsub⟩ | ⟨k, rfl, r', hr', hsub⟩ | ⟨r', hr', hsub⟩ |
    ⟨rfl, r', hr', hsub⟩⟩ := h
  · exact I.subRole_sound hH hsub _ _ (hR.2.1 x k hx hy r' hr')
  · exact I.subRole_sound hH hsub _ _ ((I.rel_inverse r' _ _).2 (hR.2.1 y k hy hx r' hr'))
  · exact I.subRole_sound hH hsub _ _ (hR.2.2.1 x hx y hy r' hr')
  · have hl := hR.1 _ hx _ hr'
    simp only [XInterp.satS_pos, XInterp.sat] at hl
    rcases hsub with hsub | hsub
    · exact I.subRole_sound hH hsub _ _ hl
    · exact I.subRole_sound hH hsub _ _ ((I.rel_inverse r' _ _).2 hl)

theorem Realizes.addE (hR : S.Realizes I f) {E : QNode → QNode → Finset Role}
    (hE : ∀ u ∈ S.alive, ∀ v ∈ S.alive, ∀ r ∈ E u v, I.rel r (f u) (f v)) :
    (S.addE E).Realizes I f := by
  refine ⟨hR.1, ?_, ?_, hR.2.2.2.1, hR.2.2.2.2⟩
  · intro x k hx hy t ht
    simp only [NS.addE, List.dropLast_concat, Finset.mem_union, Finset.mem_image] at ht hx hy
    rcases ht with (ht | ht) | ⟨t', ht', rfl⟩
    · exact hR.2.1 x k hx hy t ht
    · exact hE x hx _ hy t ht
    · exact (I.rel_inverse t' _ _).2 (hE _ hy x hx t' ht')
  · intro x hx y hy t ht
    simp only [NS.addE] at ht hx hy
    split_ifs at ht
    · exact hR.2.2.1 x hx y hy t ht
    · simp only [Finset.mem_union, Finset.mem_image] at ht
      rcases ht with (ht | ht) | ⟨t', ht', rfl⟩
      · exact hR.2.2.1 x hx y hy t ht
      · exact hE x hx y hy t ht
      · exact (I.rel_inverse t' _ _).2 (hE y hy x hx t' ht')

/-- `mkN` is realized by sending the new nodes to the given elements (in
order): the realization also fixes the value of each new node. -/
theorem Realizes.mkN' (hR : S.Realizes I f) (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive)
    {r : Role} {fl : XS} {ps : List QNode} (hfresh : ∀ v ∈ ps, v ∉ S.created)
    (hne : ∀ v ∈ ps, v ≠ []) {ws : List D} (hws : ws.Nodup) (hlen : ws.length = ps.length)
    (hw : ∀ w ∈ ws, I.rel r (f x) w ∧ I.satS fl w) :
    ∃ f', (S.mkN x r fl ps).Realizes I f' ∧ (∀ v ∈ S.created, f' v = f v) ∧
      ∀ v (hv : v ∈ ps), f' v = ws[ps.idxOf v]'(hlen ▸ List.idxOf_lt_length_iff.2 hv) := by
  classical
  let f' : QNode → D := fun v => if v ∈ ps then (ws[ps.idxOf v]?).getD (f x) else f v
  have hval : ∀ v (hv : v ∈ ps), f' v = ws[ps.idxOf v]'(hlen ▸ List.idxOf_lt_length_iff.2 hv) := by
    intro v hv
    simp only [f', if_pos hv, List.getElem?_eq_getElem (hlen ▸ List.idxOf_lt_length_iff.2 hv),
      Option.getD_some]
  have hmem : ∀ v ∈ ps, f' v ∈ ws := fun v hv => by rw [hval v hv]; exact List.getElem_mem _
  have hinj : ∀ v ∈ ps, ∀ v' ∈ ps, f' v = f' v' → v = v' := by
    intro v hv v' hv' heq
    rw [hval v hv, hval v' hv'] at heq
    have hidx := (List.Nodup.getElem_inj_iff hws).1 heq
    have h1 := List.getElem?_idxOf hv
    have h2 := List.getElem?_idxOf hv'
    rw [hidx, h2] at h1
    exact (Option.some.inj h1).symm
  have hold : ∀ v ∈ S.created, f' v = f v := by
    intro v hv
    have : v ∉ ps := fun h => hfresh v h hv
    simp [f', this]
  have hfx : f' x = f x := hold x (h0.aliveC hx)
  -- alive and created in the old state
  have hold_alive : ∀ v, v ∈ (S.mk0 fl ps).alive → v ∈ S.created → v ∈ S.alive := by
    intro v hv hc
    simp only [NS.mk0, Finset.mem_union, List.mem_toFinset] at hv
    exact hv.resolve_right (fun h => hfresh v h hc)
  have hR0 : (S.mk0 fl ps).Realizes I f' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv t ht
      simp only [NS.mk0] at ht
      by_cases hvp : v ∈ ps
      · rw [if_pos hvp, Finset.mem_singleton] at ht; subst ht
        exact (hw _ (hmem v hvp)).2
      · rw [if_neg hvp] at ht
        have hc : v ∈ S.created := by
          by_contra hc; rw [h0.emptyL v hc] at ht; simp at ht
        rw [hold v hc]; exact hR.1 v (hold_alive v hv hc) t ht
    · intro u k hu hv t ht
      simp only [NS.mk0] at ht
      have hc : u ++ [k] ∈ S.created := by
        by_contra hc; rw [h0.emptyE _ hc] at ht; simp at ht
      have huc : u ∈ S.created := by
        simp only [NS.mk0, Finset.mem_union, List.mem_toFinset] at hu
        rcases hu with hu | hu
        · exact h0.aliveC hu
        · exact h0.treeC u k hc (hne u hu)
      rw [hold _ hc, hold _ huc]
      exact hR.2.1 u k (hold_alive u hu huc) (hold_alive _ hv hc) t ht
    · intro u hu v hv t ht
      simp only [NS.mk0] at ht
      obtain ⟨hu', hv'⟩ := h0.latC u v t ht
      rw [hold _ hu', hold _ hv']
      exact hR.2.2.1 u (hold_alive u hu hu') v (hold_alive v hv hv') t ht
    · intro p hp h1 h2
      simp only [NS.mk0, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        List.mem_toFinset] at hp
      rcases hp with hp | ⟨⟨a, b⟩, hne'⟩
      · have hc := h0.neqC p hp
        rw [hold _ hc.1, hold _ hc.2]
        exact hR.2.2.2.1 p hp (hold_alive _ h1 hc.1) (hold_alive _ h2 hc.2)
      · exact fun heq => hne' (hinj _ a _ b heq)
    · intro i hi
      simp only [NS.mk0] at hi ⊢
      have hc : S.ind i ∈ S.created := by
        rcases h0.indC i with h | h
        · rw [h] at hi ⊢
          simp only [Finset.mem_union, List.mem_toFinset] at hi
          rcases hi with hi | hi
          · exact h0.aliveC hi
          · exact absurd rfl (hne _ hi)
        · exact h
      rw [hold _ hc]; exact hR.2.2.2.2 i (hold_alive _ hi hc)
  refine ⟨f', hR0.addE ?_, hold, hval⟩
  intro u _ v hv t ht
  simp only [NS.newE] at ht
  split_ifs at ht with hc
  · obtain ⟨rfl, hvp⟩ := hc
    rw [Finset.mem_singleton] at ht; subst ht
    rw [hfx]; exact (hw _ (hmem v hvp)).1
  · simp at ht

theorem Realizes.mkN (hR : S.Realizes I f) (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive)
    {r : Role} {fl : XS} {ps : List QNode} (hfresh : ∀ v ∈ ps, v ∉ S.created)
    (hne : ∀ v ∈ ps, v ≠ []) {ws : List D} (hws : ws.Nodup) (hlen : ws.length = ps.length)
    (hw : ∀ w ∈ ws, I.rel r (f x) w ∧ I.satS fl w) :
    ∃ f', (S.mkN x r fl ps).Realizes I f' ∧ ∀ v ∈ S.created, f' v = f v := by
  obtain ⟨f', h1, h2, -⟩ := hR.mkN' h0 hx hfresh hne hws hlen hw
  exact ⟨f', h1, h2⟩

theorem redirect_f (hyz : f y = f z) (v : QNode) : f (redirect y z v) = f v := by
  unfold redirect; split_ifs with h
  · subst h; exact hyz.symm
  · rfl

theorem Realizes.merge (hR : S.Realizes I f) {y z : QNode} (hy : y ∈ S.alive) (hz : z ∈ S.alive)
    (hyz : f y = f z) : (S.merge y z).Realizes I f := by
  classical
  have hsub : ∀ v, v ∈ (S.merge0 y z).alive → v ∈ S.alive := fun v hv =>
    (Finset.mem_filter.1 hv).1
  have hR0 : (S.merge0 y z).Realizes I f := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv t ht
      simp only [NS.merge0] at ht
      by_cases hvz : v = z
      · subst hvz
        simp only [Function.update_self, Finset.mem_union] at ht
        rcases ht with (ht | ht) | ht
        · exact hR.1 v (hsub v hv) t ht
        · rw [← hyz]; exact hR.1 y hy t ht
        · simp only [NS.selfLoops] at ht
          split_ifs at ht with hc
          · obtain ⟨hl, rfl⟩ := hc
            obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 ht
            have hne : y ≠ [] := by intro h; subst h; simp at hl
            have hsplit := (List.dropLast_append_getLast hne).symm
            have := hR.2.1 y.dropLast (y.getLast hne) (hsub _ hv) (hsplit ▸ hy) r' (hsplit ▸ hr')
            rw [← hsplit, hyz] at this
            simpa [XInterp.sat] using this
          · simp at ht
      · rw [Function.update_of_ne hvz] at ht
        exact hR.1 v (hsub v hv) t ht
    · intro u k hu hv t ht
      exact hR.2.1 u k (hsub u hu) (hsub _ hv) t ht
    · intro u hu v hv t ht
      exact hR.2.2.1 u (hsub u hu) v (hsub v hv) t ht
    · intro p hp h1 h2
      simp only [NS.merge0, Finset.mem_image] at hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
      simp only [redirect_f hyz]
      have ha : a ∈ S.alive := by
        by_cases h : a = y
        · rw [h]; exact hy
        · have := hsub _ h1; simp only [redirect, if_neg h] at this; exact this
      have hb : b ∈ S.alive := by
        by_cases h : b = y
        · rw [h]; exact hy
        · have := hsub _ h2; simp only [redirect, if_neg h] at this; exact this
      exact hR.2.2.2.1 _ hab ha hb
    · intro i hi
      simp only [NS.merge0] at hi ⊢
      rw [redirect_f hyz]
      by_cases h : S.ind i = y
      · rw [h]; exact (h ▸ hR.2.2.2.2 i (h ▸ hy))
      · have := hsub _ hi; simp only [redirect, if_neg h] at this
        exact hR.2.2.2.2 i this
  refine hR0.addE ?_
  intro u hu v hv t ht
  have hu' := hsub u hu
  have hv' := hsub v hv
  simp only [NS.mergeE, Finset.mem_union] at ht
  rcases ht with ((h | h) | h) | h
  · split_ifs at h with hc
    · subst hc; rw [← hyz]; exact hR.2.2.1 y hy v hv' t h
    · simp at h
  · split_ifs at h with hc
    · subst hc; rw [← hyz]; exact hR.2.2.1 u hu' y hy t h
    · simp at h
  · split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc; rw [← hyz]; exact hR.2.2.1 y hy y hy t h
    · simp at h
  · split_ifs at h with hc
    · obtain ⟨hl, rfl, rfl, -⟩ := hc
      have hne : y ≠ [] := by intro h; subst h; simp at hl
      have hsplit := (List.dropLast_append_getLast hne).symm
      rw [← hyz]
      have := hR.2.1 y.dropLast (y.getLast hne) hu' (hsplit ▸ hy) t (hsplit ▸ h)
      rwa [← hsplit] at this
    · simp at h

/-! ### The invariant is kept -/

theorem Inv0.addLabel (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.created) (s : XS) :
    (S.addLabel x s).Inv0 where
  aliveC := h0.aliveC
  treeC := h0.treeC
  emptyL := by
    intro v hv
    have : v ≠ x := fun h => hv (h ▸ hx)
    simp only [NS.addLabel, Function.update_of_ne this]; exact h0.emptyL v hv
  emptyE := h0.emptyE
  latC := h0.latC
  neqC := h0.neqC
  indC := h0.indC

theorem Inv0.addE (h0 : S.Inv0) {E : QNode → QNode → Finset Role}
    (hE : ∀ u v, ∀ r ∈ E u v, u ∈ S.created ∧ v ∈ S.created) : (S.addE E).Inv0 where
  aliveC := h0.aliveC
  treeC := h0.treeC
  emptyL := h0.emptyL
  emptyE := by
    intro v hv
    simp only [NS.addE, h0.emptyE v hv, Finset.empty_union]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with hr | ⟨r', hr', _⟩
    · exact hv (hE _ _ r hr).2
    · exact hv (hE _ _ r' hr').1
  latC := by
    intro u v r hr
    simp only [NS.addE] at hr
    split_ifs at hr
    · exact h0.latC u v r hr
    · simp only [Finset.mem_union, Finset.mem_image] at hr
      rcases hr with (hr | hr) | ⟨r', hr', _⟩
      · exact h0.latC u v r hr
      · exact hE u v r hr
      · exact (hE v u r' hr').symm
  neqC := h0.neqC
  indC := h0.indC

theorem Inv0.mkN (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.created) (r : Role) (fl : XS)
    {ps : List QNode}
    (htree : ∀ v ∈ ps, ∀ q k, v = q ++ [k] → q ≠ [] → q ∈ S.created) :
    (S.mkN x r fl ps).Inv0 := by
  have h1 : (S.mk0 fl ps).Inv0 :=
    { aliveC := Finset.union_subset_union h0.aliveC (Finset.Subset.refl _)
      treeC := by
        intro q k hv hq
        simp only [NS.mk0, Finset.mem_union, List.mem_toFinset] at hv ⊢
        rcases hv with hv | hv
        · exact Or.inl (h0.treeC q k hv hq)
        · exact Or.inl (htree _ hv q k rfl hq)
      emptyL := by
        intro v hv
        simp only [NS.mk0, Finset.mem_union, List.mem_toFinset, not_or] at hv ⊢
        rw [if_neg hv.2]; exact h0.emptyL v hv.1
      emptyE := by
        intro v hv
        simp only [NS.mk0, Finset.mem_union, List.mem_toFinset, not_or] at hv ⊢
        exact h0.emptyE v hv.1
      latC := by
        intro u v t ht
        simp only [NS.mk0, Finset.mem_union, List.mem_toFinset] at ht ⊢
        exact ⟨Or.inl (h0.latC u v t ht).1, Or.inl (h0.latC u v t ht).2⟩
      neqC := by
        intro p hp
        simp only [NS.mk0, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          List.mem_toFinset] at hp ⊢
        rcases hp with hp | ⟨⟨a, b⟩, _⟩
        · exact ⟨Or.inl (h0.neqC p hp).1, Or.inl (h0.neqC p hp).2⟩
        · exact ⟨Or.inr a, Or.inr b⟩
      indC := by
        intro i
        rcases h0.indC i with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_union_left _ h) }
  refine h1.addE ?_
  intro u v t ht
  simp only [NS.newE] at ht
  split_ifs at ht with hc
  · obtain ⟨rfl, hv⟩ := hc
    simp only [NS.mk0, Finset.mem_union, List.mem_toFinset]
    exact ⟨Or.inl hx, Or.inr hv⟩
  · simp at ht

theorem Inv0.merge (h0 : S.Inv0) {y z : QNode} (hy : y ∈ S.created) (hz : z ∈ S.created) :
    (S.merge y z).Inv0 := by
  classical
  have hred : ∀ v, v ∈ S.created → redirect y z v ∈ S.created := by
    intro v hv; unfold redirect; split_ifs <;> assumption
  have h1 : (S.merge0 y z).Inv0 :=
    { aliveC := fun v hv => h0.aliveC (Finset.mem_filter.1 hv).1
      treeC := h0.treeC
      emptyL := by
        intro v hv
        have : v ≠ z := fun h => hv (h ▸ hz)
        simp only [NS.merge0, Function.update_of_ne this]; exact h0.emptyL v hv
      emptyE := h0.emptyE
      latC := h0.latC
      neqC := by
        intro p hp
        simp only [NS.merge0, Finset.mem_image] at hp ⊢
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨hred _ (h0.neqC q hq).1, hred _ (h0.neqC q hq).2⟩
      indC := by
        intro i
        simp only [NS.merge0]
        unfold redirect
        split_ifs
        · exact Or.inr hz
        · exact h0.indC i }
  refine h1.addE ?_
  intro u v t ht
  simp only [NS.mergeE, Finset.mem_union] at ht
  simp only [NS.merge0]
  rcases ht with ((h | h) | h) | h
  · split_ifs at h with hc
    · subst hc; exact ⟨hz, (h0.latC y v t h).2⟩
    · simp at h
  · split_ifs at h with hc
    · subst hc; exact ⟨(h0.latC u y t h).1, hz⟩
    · simp at h
  · split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact ⟨hz, hz⟩
    · simp at h
  · split_ifs at h with hc
    · obtain ⟨hl, rfl, rfl, -⟩ := hc
      have hne : y ≠ [] := by intro h; subst h; simp at hl
      have hsplit := (List.dropLast_append_getLast hne).symm
      refine ⟨h0.treeC _ (y.getLast hne) (hsplit ▸ hy) ?_, hz⟩
      intro h; rw [h] at hsplit; rw [hsplit] at hl; simp at hl
    · simp at h

theorem genPosG_mem {x v : QNode} {k g n : Nat} :
    v ∈ genPosG x k g n ↔ ∃ i < n, v = x ++ [Nat.pair k (Nat.pair g i)] := by
  simp [genPosG, eq_comm]

theorem genPosG_length (x : QNode) (k g n : Nat) : (genPosG x k g n).length = n := by
  simp [genPosG]

theorem nnPos_mem {x v : QNode} {k g m : Nat} :
    v ∈ nnPos x k g m ↔ ∃ i < m, v = [Nat.pair (Nat.pair (Nat.pair (x.headD 0) k) g + 1) i] := by
  simp [nnPos, eq_comm]

theorem nnPos_length (x : QNode) (k g m : Nat) : (nnPos x k g m).length = m := by simp [nnPos]

theorem nnPos_mono {x v : QNode} {k g m n : Nat} (hmn : m ≤ n) (hv : v ∈ nnPos x k g m) :
    v ∈ nnPos x k g n := by
  obtain ⟨i, hi, rfl⟩ := nnPos_mem.1 hv; exact nnPos_mem.2 ⟨i, by omega, rfl⟩

theorem nnPos_shape {x v : QNode} {k g m : Nat} (hv : v ∈ nnPos x k g m) : v.length = 1 := by
  obtain ⟨i, _, rfl⟩ := nnPos_mem.1 hv; rfl

theorem mem_nnAlts {S S' : NS} {x : QNode} {k g n : Nat} {r : Role} {c : XC} :
    S' ∈ S.nnAlts x k g n r c ↔ ∃ m, 1 ≤ m ∧ m ≤ n ∧
      S' = (S.mkN x r ⟨c, false⟩ (nnPos x k g m)).addLabel x ⟨.atMost m r c, false⟩ := by
  simp only [NS.nnAlts, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨m, h1, h2, rfl⟩; exact ⟨m - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩

end NS

open NS

variable {D : Type}

theorem NS.Nbr.alive {H : List RIA} {S : NS} {x y : QNode} {r : Role} (h : S.Nbr H x r y) :
    x ∈ S.alive ∧ y ∈ S.alive := ⟨h.1, h.2.1⟩

theorem NStep.inv0 {T : XTerm} {cl : List XS} {S : NS} {Gs : List NS} (h : NStep T cl S Gs)
    (h0 : S.Inv0) : ∀ S' ∈ Gs, S'.Inv0 := by
  intro S' hS'
  have hc : ∀ {x}, x ∈ S.alive → x ∈ S.created := fun hx => h0.aliveC hx
  cases h with
  | or hx => simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel (hc hx) _
  | choose _ _ _ _ hn =>
      simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel (hc hn.2.1) _
  | all _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel (hc hn.2.1) _
  | allTrans _ _ _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel (hc hn.2.1) _
  | gen g hx =>
      simp at hS'; subst hS'
      refine h0.mkN (hc hx) _ _ ?_
      · intro v hv q k hq _
        obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hv
        rw [(List.append_inj' hq rfl).1.symm]; exact hc hx
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, _, _, _, rfl⟩ := honly S' hS'
      exact h0.merge (hc (hall y hy).1.2.1) (hc (hall z hz).1.2.1)
  | nom hx _ _ hi => simp at hS'; subst hS'; exact h0.merge (hc hx) (hc hi)
  | nn g hx =>
      obtain ⟨m, _, _, rfl⟩ := mem_nnAlts.1 hS'
      refine (h0.mkN (hc hx) _ _ ?_).addLabel ?_ _
      · intro v hv q k hq hq'
        have := nnPos_shape hv; rw [hq] at this; simp at this; exact absurd this hq'
      · simp only [NS.mkN, NS.addE, NS.mk0]; exact Finset.mem_union_left _ (hc hx)
  | not hx => simp at hS'; subst hS'; exact h0.addLabel (hc hx) _
  | and hx => simp at hS'; subst hS'; exact h0.addLabel (hc hx) _
  | and₂ hx => simp at hS'; subst hS'; exact h0.addLabel (hc hx) _
  | rule hx => simp at hS'; subst hS'; exact h0.addLabel (hc hx) _
  | domain hx => simp at hS'; subst hS'; exact h0.addLabel (hc hx) _

theorem NStep.sound {T : XTerm} {cl : List XS} {S : NS} {Gs : List NS} (h : NStep T cl S Gs)
    (h0 : S.Inv0) (I : XInterp D) (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' := by
  have hH := hI.2.2.1
  cases h with
  | not hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.notPart_sound I hp (hR.1 _ hx _ hs))⟩
  | and hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).1⟩
  | and₂ hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).2⟩
  | or hx _ hs hp =>
      rcases XS.orParts_sound I hp (hR.1 _ hx _ hs) with h | h
      · exact ⟨_, by simp, f, hR.addLabel h⟩
      · exact ⟨_, by simp, f, hR.addLabel h⟩
  | all hx _ hs hf hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.allFiller_sound I hf (hR.1 _ hx _ hs) (hR.nbr hH hn))⟩
  | allTrans hx _ hs hf htr hsub hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.retarget_sound I hH hf (hI.2.2.2.1 _ htr) hsub (hR.1 _ hx _ hs) (hR.nbr hH hn))⟩
  | rule hx _ hρ htrig => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.1 _ hρ _ fun t ht => hR.1 _ hx _ (htrig t ht))⟩
  | domain hx _ hδ hn => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.2.1 _ hδ _ _ (hR.nbr hH hn))⟩
  | @choose x y s n r c hx _ _ _ hn _ _ =>
      by_cases h : I.sat c (f y)
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, false⟩) ((XInterp.satS_pos I c _).2 h)⟩
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, true⟩) ((XInterp.satS_neg I c _).2 h)⟩
  | gen g hx _ hs hp _ hfresh =>
      obtain ⟨l, hl, hll, hall⟩ := XS.genPart_sound I hp (hR.1 _ hx _ hs)
      obtain ⟨f', hR', -⟩ := hR.mkN h0 hx hfresh
        (by intro v hv; obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hv; simp) hl
        (by rw [hll, genPosG_length]) hall
      exact ⟨_, List.mem_singleton_self _, f', hR'⟩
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
      have hnq : ¬ S.Neq y z := by
        rintro (h | h)
        · exact hR.2.2.2.1 _ h hya hza hfyz
        · exact hR.2.2.2.1 _ h hza hya hfyz.symm
      rcases hcover y hy z hz hne hnq with ⟨_, hm⟩ | ⟨_, hm⟩
      · exact ⟨_, hm, f, hR.merge hya hza hfyz⟩
      · exact ⟨_, hm, f, hR.merge hza hya hfyz.symm⟩
  | @nom x i hx _ hs hi _ =>
      have a := hR.1 _ hx _ hs
      simp only [XInterp.satS_pos, XInterp.sat] at a
      exact ⟨_, List.mem_singleton_self _, f,
        hR.merge hx hi (a.trans (hR.2.2.2.2 i hi).symm)⟩
  | @nn x y s n r c g hx _ hs hp hn _ _ hcy _ hfresh =>
      classical
      have hb := XS.atMostPart_sound I hp (hR.1 _ hx _ hs)
      let P : Nat → Prop := fun k => ∃ l : List D, l.Nodup ∧ l.length = k ∧
        ∀ d ∈ l, I.rel r (f x) d ∧ I.sat c d
      have hP1 : P 1 := ⟨[f y], by simp, rfl, by
        intro d hd; simp at hd; subst hd
        exact ⟨hR.nbr hH hn, by simpa using hR.1 _ hn.2.1 _ hcy⟩⟩
      have hn1 : 1 ≤ n := by
        obtain ⟨l, hl, hll, hall⟩ := hP1; have := hb l hl hall; omega
      set k := Nat.findGreatest P n with hk
      have hk1 : 1 ≤ k := Nat.le_findGreatest hn1 hP1
      have hkn : k ≤ n := Nat.findGreatest_le n
      obtain ⟨l, hl, hll, hall⟩ : P k := Nat.findGreatest_spec (P := P) hn1 hP1
      obtain ⟨f', hR', hold⟩ := hR.mkN (r := r) (fl := ⟨c, false⟩) (ps := nnPos x (cl.idxOf s) g k)
        h0 hx (fun v hv => hfresh v (nnPos_mono hkn hv))
        (by intro v hv h; have := nnPos_shape hv; rw [h] at this; simp at this) hl
        (by rw [hll, nnPos_length]) (by intro w hw; simpa using hall w hw)
      refine ⟨_, mem_nnAlts.2 ⟨k, hk1, hkn, rfl⟩, f', hR'.addLabel ?_⟩
      simp only [XInterp.satS_pos, XInterp.sat]
      intro l' hl' hall'
      rw [hold x (h0.aliveC hx)] at hall'
      exact Nat.le_findGreatest (hb l' hl' hall') ⟨l', hl', rfl, hall'⟩

theorem NS.Realizes.not_clash {H : List RIA} {S : NS} {I : XInterp D} {f : QNode → D}
    (hH : ∀ a ∈ H, I.modelsRIA a) (hR : S.Realizes I f) : ¬ S.Clash H := by
  rintro ⟨x, hx, ⟨c, h1, h2⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, hn⟩ | ⟨s, hs, n, r, c, hp, ys, hys,
    hlen, hneq, hall⟩⟩
  · have a := hR.1 _ hx _ h1; have b := hR.1 _ hx _ h2; simp at a b; exact b a
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · exact hR.2.2.2.1 _ h hx hx rfl
  · have := hR.1 _ hx _ h; simp only [XInterp.satS_neg, XInterp.sat] at this
    exact this (hR.nbr hH hn)
  · have hbound := XS.atMostPart_sound I hp (hR.1 _ hx _ hs)
    have hnd : (ys.map f).Nodup := by
      rw [List.nodup_map_iff_inj_on hys]
      intro y hy z hz hfyz
      by_contra hne
      rcases hneq y hy z hz hne with h | h
      · exact hR.2.2.2.1 _ h (hall y hy).1.2.1 (hall z hz).1.2.1 hfyz
      · exact hR.2.2.2.1 _ h (hall z hz).1.2.1 (hall y hy).1.2.1 hfyz.symm
    have := hbound (ys.map f) hnd (by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      exact ⟨hR.nbr hH (hall y hy).1, by simpa using hR.1 _ (hall y hy).1.2.1 _ (hall y hy).2⟩)
    simp [hlen] at this

theorem NCloses.no_realization {T : XTerm} {cl : List XS} {S : NS} (h : NCloses T cl S)
    (h0 : S.Inv0) (I : XInterp D) (hI : I.modelsTerm T) (f : QNode → D) : ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI.2.2.1 hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR'⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

theorem NS.Inv0.init (A : XABox) (inds : List Nat) : (NS.init A inds).Inv0 where
  aliveC := Finset.Subset.refl _
  treeC := by
    intro q k hv hq
    simp only [NS.init, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨i, _, hi⟩ := hv
    cases q with
    | nil => exact absurd rfl hq
    | cons a q => simp [indPos] at hi
  emptyL := by
    intro v hv
    simp only [NS.init, List.mem_toFinset, List.mem_map, not_exists, not_and] at hv ⊢
    ext t
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Finset.notMem_empty, iff_false, not_or, not_exists, not_and]
    exact ⟨fun i hi _ => hv i (by tauto) (by tauto), fun p hp _ => hv p.1 (by tauto) (by tauto)⟩
  emptyE := fun _ _ => rfl
  latC := by
    intro u v t ht
    simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at ht ⊢
    rcases ht with ⟨p, ⟨_, h1, h2, rfl, rfl⟩, _⟩ | ⟨p, ⟨_, h1, h2, rfl, rfl⟩, _⟩
    · exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
    · exact ⟨⟨_, h2, rfl⟩, ⟨_, h1, rfl⟩⟩
  neqC := by
    intro p hp
    simp only [NS.init, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hp ⊢
    obtain ⟨q, ⟨_, h1, h2⟩, rfl⟩ := hp
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  indC := by
    intro i
    simp only [NS.init]
    split_ifs with h
    · exact Or.inr (by simp only [List.mem_toFinset, List.mem_map]; exact ⟨i, h, rfl⟩)
    · exact Or.inl rfl

theorem NS.init_realizes {A : XABox} {inds : List Nat} {I : XInterp D} (hA : I.modelsABox A) :
    (NS.init A inds).Realizes I (fun v => I.ind (Nat.unpair (v.headD 0)).2) := by
  have hf : ∀ i, I.ind (Nat.unpair ((indPos i).headD 0)).2 = I.ind i := by
    intro i; simp [indPos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v _ t ht
    simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at ht
    rcases ht with ⟨i, ⟨_, rfl⟩, rfl⟩ | ⟨p, ⟨hp, _, rfl⟩, rfl⟩
    · simp only [XInterp.satS_pos, XInterp.sat]; exact hf i
    · simp only [XInterp.satS_pos]; rw [hf]; exact hA.1 p hp
  · intro u k _ _ t ht; simp [NS.init] at ht
  · intro u _ v _ t ht
    simp only [NS.init, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at ht
    rcases ht with ⟨p, ⟨hp, _, _, rfl, rfl⟩, rfl⟩ | ⟨p, ⟨hp, _, _, rfl, rfl⟩, rfl⟩
    · simp only [hf]; exact hA.2.1 p hp
    · simp only [hf]; exact (I.rel_inverse _ _ _).2 (hA.2.1 p hp)
  · intro p hp _ _
    simp only [NS.init, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hp
    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hp
    simp only [hf]; exact hA.2.2 q hq
  · intro i hi
    simp only [NS.init] at hi ⊢
    split_ifs at hi ⊢ with h
    · exact hf i
    · simp [indPos] at hi

/-- **Soundness of the SHOIQ + Self search.**  A closed search over the
initial state of an ABox (over any list of individuals) proves that TBox
and ABox have no model. -/
theorem n_inconsistent_of_closes {T : XTerm} {O : XTBox} (hT : XSound T O) {cl : List XS}
    {A : XABox} {inds : List Nat} (h : NCloses T cl (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A := by
  rintro ⟨D, I, hO, hA⟩
  exact h.no_realization (NS.Inv0.init A inds) I (hT D I hO) _ (NS.init_realizes hA)

end ContextCalculus.KoncludeHT
