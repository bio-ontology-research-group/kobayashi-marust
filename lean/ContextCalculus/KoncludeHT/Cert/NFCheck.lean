import ContextCalculus.KoncludeHT.NOWL
import ContextCalculus.KoncludeHT.Cert.SrcX

/-!
# Graph certificates: a Bool checker for finished pairwise-blocked graphs

Per-run certificate for the negative half when no finite folding of the
port's graph is a model (inverse roles with counting, nominals): the port
writes a finished completion graph (a forest under nominal nodes, lateral
edges, directly blocked nodes with their blockers); the checker builds an
`NGraph` from it and checks the hypotheses of `NFinal (xtop X)` for the
translation `X` of the source (`Cert/SrcX.lean`).  Then `nmodel_of_final`
unravels it into a (possibly infinite) model, so `owl_shoiq_nonsubsumption`
holds for the translation and `Sig.entailsSub_of_tr` carries it to the
source (`fg_nonsub`, `fg_sat`, `fg_consistent`).

Labels are not written: the label of a node is the truth table `tab`
(untrusted, computed by the checker's driver) over a closure list `cl`,
both polarities, read at the node's representative (`rep`, its blocker when
blocked).  The check makes the table locally consistent at every unblocked
node (`evalOne`: Boolean operators, quantifiers and counts over the graph
neighbours, nominals, `Self` loops), which yields every rule field of
`NFinal`; the structural fields (forest, blocking, lateral edges, the NN
condition, transitive roles, pairwise equality of the blocked pair's parent
labels) are checked directly.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.KoncludeHT

/-! ## Role hierarchy -/

/-- Direct super-roles of `s` (also through inverted inclusions). -/
def supStep (H : List RIA) (s : Role) : List Role :=
  H.filterMap fun a => if a.sub = s then some a.sup
    else if a.sub = s.inverse then some a.sup.inverse else none

def growR (H : List RIA) (U : List Role) : List Role :=
  U ++ ((U.flatMap (supStep H)).filter fun t => !U.contains t)

/-- Iterate `growR`, stopping as soon as nothing new is added. -/
def iterR (H : List RIA) : List Role → Nat → List Role
  | U, 0 => U
  | U, n + 1 => if (growR H U).length == U.length then U else iterR H (growR H U) n

/-- The candidate super-roles of `r`. -/
def supsOf (H : List RIA) (r : Role) : List Role := iterR H [r] (2 * H.length + 2)

def closedR (H : List RIA) (U : List Role) : Bool :=
  U.all fun s => (supStep H s).all fun t => U.contains t

theorem supStep_sub {H : List RIA} {r s t : Role} (hs : SubRole H r s) (ht : t ∈ supStep H s) :
    SubRole H r t := by
  simp only [supStep, List.mem_filterMap] at ht
  obtain ⟨a, ha, he⟩ := ht
  split at he
  · cases he; rename_i h; exact .step hs (Or.inl (h ▸ ha))
  · split at he
    · cases he; rename_i _ h
      refine .step hs (Or.inr ?_)
      simp only [Role.inverse_inverse]; rw [← h]; exact ha
    · cases he

theorem mem_supStep {H : List RIA} {s t : Role} (h : ⟨s, t⟩ ∈ H ∨ ⟨s.inverse, t.inverse⟩ ∈ H) :
    t ∈ supStep H s := by
  simp only [supStep, List.mem_filterMap]
  rcases h with h | h
  · exact ⟨_, h, by simp⟩
  · refine ⟨_, h, ?_⟩
    have : ¬ s.inverse = s := by cases s; simp [Role.inverse]
    simp [this]

theorem iterR_sound {H : List RIA} {r : Role} :
    ∀ {U : List Role} (n : Nat), (∀ s ∈ U, SubRole H r s) → ∀ s ∈ iterR H U n, SubRole H r s
  | U, 0, h => h
  | U, n + 1, h => by
      simp only [iterR]
      split
      · exact h
      refine iterR_sound n ?_
      intro s hs
      simp only [growR, List.mem_append, List.mem_filter, List.mem_flatMap] at hs
      rcases hs with hs | ⟨⟨u, hu, hsu⟩, -⟩
      · exact h s hs
      · exact supStep_sub (h u hu) hsu

theorem supsOf_sound {H : List RIA} {r s : Role} (h : s ∈ supsOf H r) : SubRole H r s :=
  iterR_sound _ (by simp; exact .refl r) s h

theorem iterR_mem {H : List RIA} : ∀ {U : List Role} (n : Nat) {s : Role}, s ∈ U → s ∈ iterR H U n
  | U, 0, _, h => h
  | U, n + 1, _, h => by
      simp only [iterR]
      split
      · exact h
      · exact iterR_mem n (List.mem_append_left _ h)

theorem supsOf_complete {H : List RIA} {r s : Role} (hc : closedR H (supsOf H r) = true)
    (h : SubRole H r s) : s ∈ supsOf H r := by
  induction h with
  | refl => exact iterR_mem _ (List.mem_singleton_self _)
  | step _ hst ih =>
      simp only [closedR, List.all_eq_true, List.contains_iff_mem] at hc
      exact hc _ ih _ (mem_supStep hst)

/-! ## The written graph -/

deriving instance Hashable for Role
deriving instance Hashable for XC

/-- A finished completion graph as the checker's driver decodes it.  Every
field is untrusted. -/
structure FG where
  ns : Std.HashSet QNode
  kids : QNode → List QNode
  erole : QNode → List Role
  /-- Lateral edges out of a node. -/
  adj : QNode → List (QNode × Role)
  /-- Directly blocked. -/
  bl : QNode → Bool
  /-- The blocker of a directly blocked node. -/
  blocker : QNode → QNode
  /-- Number of individuals; individual `i < nInd` sits at `indF i`. -/
  nInd : Nat
  indF : Nat → QNode
  /-- A nominal node standing for every other individual name. -/
  dflt : QNode
  /-- The named classes (atoms) of a node. -/
  atm : QNode → Std.HashSet Nat
  /-- The label table over the closure, for concepts other than atoms. -/
  tabO : XC → QNode → Bool

namespace FG

variable (F : FG)

/-- The label table: atoms from `atm` (so the atoms of a node can be listed),
everything else from `tabO`. -/
def tab : XC → QNode → Bool
  | .atom a, x => (F.atm x).contains a
  | c, x => F.tabO c x

theorem tab_atom (a : Nat) (x : QNode) : F.tab (.atom a) x = (F.atm x).contains a := rfl

def nodes : List QNode := F.ns.toList
def mem (x : QNode) : Bool := F.ns.contains x

def blkB (x : QNode) : Bool := x.inits.any F.bl
def rep (x : QNode) : QNode := if F.blkB x then F.blocker x else x
def indN (i : Nat) : QNode := if i < F.nInd then F.indF i else F.dflt

def lab (cl : List XC) (z : QNode) : Finset XS := (cl.map fun c => (⟨c, !F.tab c z⟩ : XS)).toFinset

def latF (x y : QNode) : Finset Role :=
  if F.mem x then (((F.adj x).filter fun p => p.1 == y).map Prod.snd).toFinset else ∅

/-- The graph the theorems are about. -/
def toNG (cl : List XC) : NGraph where
  nodes := F.nodes.toFinset
  label x := F.lab cl (F.rep x)
  erole x := (F.erole x).toFinset
  blk x := F.blkB x = true
  rep := F.rep
  lat := F.latF
  ind := F.indN

/-! ## Local evaluation -/

variable (sup : Role → List Role) (cs : Std.HashSet XC) (sl : List Role)

/-- Every node the graph relation can reach from `x`. -/
def cands (x : QNode) : List QNode := F.kids x ++ [x.dropLast] ++ (F.adj x).map Prod.fst ++ [x]

def selfs (cl : List XC) : List Role := cl.filterMap fun c => match c with | .self r => some r | _ => none

def loopB (x : QNode) (r : Role) : Bool :=
  sl.any fun r' => F.tab (.self r') x && ((sup r').contains r || (sup r'.inverse).contains r)

def treeB (x : QNode) (r : Role) (y : QNode) : Bool :=
  F.mem x && F.mem y &&
    ((y != [] && y.dropLast == x && (F.erole y).any fun r' => (sup r').contains r) ||
     (x != [] && x.dropLast == y && (F.erole x).any fun r' => (sup r'.inverse).contains r))

def latB (x : QNode) (r : Role) (y : QNode) : Bool :=
  F.mem x && (F.adj x).any fun p => p.1 == y && (sup p.2).contains r

def loopE (x : QNode) (r : Role) (y : QNode) : Bool := y == x && F.loopB sup sl x r

def nbB (x : QNode) (r : Role) (y : QNode) : Bool :=
  F.treeB sup x r y || (F.latB sup x r y || F.loopE sup sl x r y)

def succs (x : QNode) (r : Role) (c : XC) : List QNode :=
  ((F.cands x).filter fun y => F.nbB sup sl x r y && F.tab c (F.rep y)).dedup

def evalOne (x : QNode) : XC → Bool
  | .top => true
  | .bottom => false
  | .atom a => F.tab (.atom a) x
  | .nom i => x == F.indN i
  | .not c => !F.tab c x
  | .and c d => F.tab c x && F.tab d x
  | .or c d => F.tab c x || F.tab d x
  | .some r c => (F.cands x).any fun y => F.nbB sup sl x r y && F.tab c (F.rep y)
  | .all r c => (F.cands x).all fun y => !F.nbB sup sl x r y || F.tab c (F.rep y)
  | .atLeast n r c => Decidable.decide (n ≤ (F.succs sup sl x r c).length)
  | .atMost n r c => Decidable.decide ((F.succs sup sl x r c).length ≤ n)
  | .self r => F.nbB sup sl x r x
  | .allw _ _ => false

/-! ## The check -/

/-- Immediate subconcepts. -/
def subs : XC → List XC
  | .not c | .some _ c | .all _ c | .atLeast _ _ c | .atMost _ _ c | .allw _ c => [c]
  | .and c d | .or c d => [c, d]
  | _ => []

def noW : XC → Bool
  | .allw _ _ => false
  | _ => true

def gciC (g : XGCI) : XC := .or (.not g.lhs) g.rhs

def transR (trans : List Nat) : List Role :=
  trans.map (fun n => ⟨n, false⟩) ++ trans.map (fun n => ⟨n, true⟩)

/-- Roles queried on the left of `SubRole`. -/
def leftRoles (trans : List Nat) : List Role :=
  (F.nodes.flatMap fun x => F.erole x ++ (F.adj x).map Prod.snd) ++ sl ++ transR trans

def simpleB (trans : List Nat) (r : Role) : Bool :=
  (transR trans).all fun R => !(sup R).contains r

/-- Roles of number restrictions and `Self` in the closure. -/
def countRoles (cl : List XC) : List Role :=
  cl.filterMap fun c => match c with
    | .atLeast _ r _ | .atMost _ r _ | .self r => some r | _ => none

def chkRoles (X : XTBox) : Bool :=
  (F.leftRoles sl X.trans).all (fun r =>
    (sup r == supsOf X.rias r) && (sup r.inverse == supsOf X.rias r.inverse) &&
    closedR X.rias (supsOf X.rias r) && closedR X.rias (supsOf X.rias r.inverse)) &&
  (countRoles cs.toList).all (simpleB sup X.trans)

def retOK (X : XTBox) : XC → Bool
  | .all S d => (transR X.trans).all fun R => !(sup R).contains S || cs.contains (.all R d)
  | .some S d => (transR X.trans).all fun R => !(sup R).contains S || cs.contains (.some R d)
  | _ => true

def chkClosure (X : XTBox) (A : XABox) : Bool :=
  (sl == selfs cs.toList) &&
  cs.toList.all (fun c => noW c && (subs c).all (fun d => cs.contains d) && retOK sup cs X c) &&
  X.gcis.all (fun g => cs.contains (gciC g)) &&
  A.types.all (fun p => cs.contains p.2)

def chkShape : Bool :=
  !F.mem [] &&
  F.nodes.all (fun y =>
    (y.dropLast == [] || (F.mem y.dropLast && (F.kids y.dropLast).contains y)) &&
    (y.length != 1 || !F.blkB y) &&
    (y.dropLast == [] || F.blkB y.dropLast ||
      (F.mem (F.rep y) && !F.blkB (F.rep y) && 2 ≤ (F.rep y).length))) &&
  F.mem F.dflt && F.dflt.length == 1 &&
  (List.range F.nInd).all (fun i => F.mem (F.indF i) && (F.indF i).length == 1)

/-- Pairwise blocking: equal parent labels and incoming roles. -/
def chkPair : Bool :=
  F.nodes.all fun y =>
    y.dropLast == [] || F.blkB y.dropLast || !F.blkB y ||
      (3 ≤ y.length &&
       cs.toList.all (fun c => F.tab c (F.rep (F.rep y).dropLast) == F.tab c y.dropLast) &&
       (F.erole (F.rep y)).all (fun r => (F.erole y).contains r) &&
       (F.erole y).all (fun r => (F.erole (F.rep y)).contains r))

def chkLat : Bool :=
  F.nodes.all fun x => (F.adj x).all fun p =>
    (F.adj p.1).contains (x, p.2.inverse) && F.mem p.1 &&
    !F.blkB x && !F.blkB p.1 && (x.length == 1 || p.1.length == 1) && p.1 != x.dropLast

/-- The NN condition at nominal nodes. -/
def nnAt (o : QNode) (r : Role) (c : XC) : Bool :=
  (F.adj o).all fun p => p.1.length < 2 || !(sup p.2).contains r || !F.tab c (F.rep p.1)

def nnOK (x : QNode) : XC → Bool
  | .atMost n r d => !F.tab (.atMost n r d) x || F.nnAt sup x r d
  | .atLeast (n + 1) r d => F.tab (.atLeast (n + 1) r d) x || F.nnAt sup x r d
  | _ => true

def transOK (X : XTBox) (x : QNode) : XC → Bool
  | .all S d => !F.tab (.all S d) x || (transR X.trans).all fun R =>
      !(sup R).contains S || (F.cands x).all fun y => !F.nbB sup sl x R y || F.tab (.all R d) (F.rep y)
  | .some S d => F.tab (.some S d) x || (transR X.trans).all fun R =>
      !(sup R).contains S || (F.cands x).all fun y => !F.nbB sup sl x R y || !F.tab (.some R d) (F.rep y)
  | _ => true

def chkNode (X : XTBox) (x : QNode) : Bool :=
  F.blkB x ||
  (cs.toList.all (fun c => F.tab c x == F.evalOne sup sl x c &&
      (x.length != 1 || F.nnOK sup x c) && F.transOK sup sl X x c) &&
   X.gcis.all (fun g => F.tab (gciC g) x))

def chkABox (A : XABox) : Bool :=
  A.types.all (fun p => F.tab p.2 (F.indN p.1)) &&
  A.roles.all (fun p => (F.adj (F.indN p.2.1)).contains (F.indN p.2.2, p.1)) &&
  A.diff.all (fun p => F.indN p.1 != F.indN p.2)

/-- Everything but the blocking condition. -/
def core (X : XTBox) (A : XABox) : Bool :=
  X.chains.isEmpty && F.chkRoles sup cs sl X && chkClosure sup cs sl X A && F.chkShape &&
  F.chkLat && F.chkABox A && F.nodes.all (F.chkNode sup cs sl X)

def check (X : XTBox) (A : XABox) : Bool :=
  F.core sup cs sl X A && F.chkPair cs

/-- `NFinal` without the blocking condition (shared by pairwise and optimized blocking). -/
structure NCore (T : XTerm) (G : NGraph) : Prop where
  root_out : [] ∉ G.nodes
  tree : ∀ x k, x ++ [k] ∈ G.nodes → x ≠ [] → x ∈ G.nodes
  nom_unb : ∀ o ∈ G.nodes, o.length = 1 → ¬ G.blk o
  down : ∀ x k, G.blk x → G.blk (x ++ [k])
  rep_node : ∀ x k, x ≠ [] → ¬ G.blk x → x ++ [k] ∈ G.nodes →
    G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) ∧ 2 ≤ (G.rep (x ++ [k])).length
  rep_self : ∀ y, ¬ G.blk y → G.rep y = y
  lat_symm : ∀ x y r, r ∈ G.lat x y → r.inverse ∈ G.lat y x
  lat_node : ∀ x y r, r ∈ G.lat x y →
    x ∈ G.nodes ∧ y ∈ G.nodes ∧ ¬ G.blk x ∧ ¬ G.blk y ∧ (x.length = 1 ∨ y.length = 1)
  /-- A lateral edge never doubles a tree edge. -/
  lat_tree : ∀ x y r, r ∈ G.lat x y → y ≠ x.dropLast
  ind_node : ∀ i, G.ind i ∈ G.nodes ∧ (G.ind i).length = 1
  noW : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, s.NoW
  /-- `¬∃R.Self`: a simple role (OWL's global restriction) and no `R`-edge
  from the node to itself (no `Self` loop, no reflexive ABox edge). -/
  selfNeg : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ r, (⟨.self r, true⟩ : XS) ∈ G.label x →
    Simple T r ∧ ¬ G.NNbr T.rias x r x
  nomPos : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ i, (⟨.nom i, false⟩ : XS) ∈ G.label x → x = G.ind i
  nomNeg : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ i, (⟨.nom i, true⟩ : XS) ∈ G.label x → x ≠ G.ind i
  clash : ∀ x ∈ G.nodes, ¬ G.blk x →
    (∀ c, ¬ ((⟨c, false⟩ : XS) ∈ G.label x ∧ (⟨c, true⟩ : XS) ∈ G.label x)) ∧
    (⟨.bottom, false⟩ : XS) ∉ G.label x ∧ (⟨.top, true⟩ : XS) ∉ G.label x ∧
    ∀ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∉ G.label x
  not : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p, s.notPart = some p → p ∈ G.label x
  and : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p q, s.andParts = some (p, q) →
    p ∈ G.label x ∧ q ∈ G.label x
  or : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p q, s.orParts = some (p, q) →
    p ∈ G.label x ∨ q ∈ G.label x
  rule : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ t ∈ ρ.trig, t ∈ G.label x) →
    ρ.cons ∈ G.label x
  domain : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ δ ∈ T.domains, ∀ y, G.NNbr T.rias x δ.role y →
    δ.cons ∈ G.label x
  all : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ r f, s.allFiller = some (r, f) →
    ∀ y, G.NNbr T.rias x r y → f ∈ G.label y
  allTrans : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ S f, s.allFiller = some (S, f) →
    ∀ R : Role, R.name ∈ T.trans → SubRole T.rias R S → ∀ y, G.NNbr T.rias x R y →
      s.retarget R ∈ G.label y
  atLeast : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r f, s.atLeastPart = some (n, r, f) →
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, G.NNbr T.rias x r y ∧ f ∈ G.label y
  ex : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ r f, s.exFiller = some (r, f) →
    ∃ y, G.NNbr T.rias x r y ∧ f ∈ G.label y
  atMost : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r c, s.atMostPart = some (n, r, c) →
    Simple T r ∧ ∀ ys : List QNode, ys.Nodup →
      (∀ y ∈ ys, G.NNbr T.rias x r y ∧ (⟨c, true⟩ : XS) ∉ G.label y) → ys.length ≤ n
  /-- What the NN rule establishes at nominal nodes. -/
  nn : ∀ o ∈ G.nodes, o.length = 1 → ∀ s ∈ G.label o, ∀ n r c, s.atMostPart = some (n, r, c) →
    ∀ t, 2 ≤ t.length → ∀ r' ∈ G.lat o t, SubRole T.rias r' r → (⟨c, true⟩ : XS) ∈ G.label t

/-! ## Soundness -/

section Sound

variable {F : FG} {sup : Role → List Role} {cs : Std.HashSet XC} {sl : List Role}
  {X : XTBox} {A : XABox}

theorem mem_nodes {x : QNode} : x ∈ F.nodes ↔ F.mem x = true := by
  simp only [nodes, mem, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]

theorem mem_cl {c : XC} : c ∈ cs.toList ↔ cs.contains c = true := by
  simp only [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]

theorem lab_mem {cl : List XC} {s : XS} {z : QNode} :
    s ∈ F.lab cl z ↔ s.c ∈ cl ∧ s.neg = !F.tab s.c z := by
  rcases s with ⟨c, b⟩
  simp only [lab, List.mem_toFinset, List.mem_map, XS.mk.injEq]
  constructor
  · rintro ⟨d, hd, rfl, rfl⟩; exact ⟨hd, rfl⟩
  · rintro ⟨hc, rfl⟩; exact ⟨c, hc, rfl, rfl⟩

theorem lab_pos {cl : List XC} {c : XC} {z : QNode} :
    (⟨c, false⟩ : XS) ∈ F.lab cl z ↔ c ∈ cl ∧ F.tab c z = true := by
  rw [lab_mem]; simp only; cases F.tab c z <;> simp

theorem lab_neg {cl : List XC} {c : XC} {z : QNode} :
    (⟨c, true⟩ : XS) ∈ F.lab cl z ↔ c ∈ cl ∧ F.tab c z = false := by
  rw [lab_mem]; simp only; cases F.tab c z <;> simp

theorem rep_unb {x : QNode} (h : F.blkB x = false) : F.rep x = x := by simp [rep, h]

theorem rep_eq_of_ne {x : QNode} (h : ¬ F.blkB x = true) : F.rep x = x :=
  rep_unb (Bool.eq_false_iff.2 h)

theorem snoc_iff {x y : QNode} : (∃ k, y = x ++ [k]) ↔ y ≠ [] ∧ y.dropLast = x := by
  constructor
  · rintro ⟨k, rfl⟩; simp
  · rintro ⟨hy, rfl⟩; exact ⟨_, (List.dropLast_append_getLast hy).symm⟩

theorem mem_selfs {cl : List XC} {r : Role} : r ∈ selfs cl ↔ XC.self r ∈ cl := by
  simp only [selfs, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, he⟩; cases c <;> simp at he; subst he; exact hc
  · intro h; exact ⟨_, h, rfl⟩

/-! ### Unpacking the check -/

structure Ok (F : FG) (sup : Role → List Role) (cs : Std.HashSet XC) (sl : List Role)
    (X : XTBox) (A : XABox) : Prop where
  chains : X.chains = []
  roles : ∀ x ∈ F.leftRoles sl X.trans,
    ((sup x = supsOf X.rias x ∧ sup x.inverse = supsOf X.rias x.inverse) ∧
      closedR X.rias (supsOf X.rias x) = true) ∧ closedR X.rias (supsOf X.rias x.inverse) = true
  simple : ∀ x ∈ countRoles cs.toList, simpleB sup X.trans x = true
  hsl : sl = selfs cs.toList
  clo : ∀ x ∈ cs.toList, (noW x = true ∧ ∀ x_1 ∈ subs x, cs.contains x_1 = true) ∧ retOK sup cs X x = true
  gci : ∀ x ∈ X.gcis, cs.contains (gciC x) = true
  types : ∀ x ∈ A.types, cs.contains x.2 = true
  root : F.mem [] = false
  shape : ∀ x ∈ F.nodes,
    ((List.dropLast x = [] ∨ F.mem (List.dropLast x) = true ∧ x ∈ F.kids (List.dropLast x)) ∧
      (¬List.length x = 1 ∨ F.blkB x = false)) ∧
    ((List.dropLast x = [] ∨ F.blkB (List.dropLast x) = true) ∨
      (F.mem (F.rep x) = true ∧ F.blkB (F.rep x) = false) ∧ 2 ≤ List.length (F.rep x))
  dflt1 : F.mem F.dflt = true
  dflt2 : List.length F.dflt = 1
  inds : ∀ x < F.nInd, F.mem (F.indF x) = true ∧ List.length (F.indF x) = 1
  lat : ∀ x ∈ F.nodes, ∀ x_1 ∈ F.adj x,
    (((((x, x_1.2.inverse) ∈ F.adj x_1.1 ∧ F.mem x_1.1 = true) ∧ F.blkB x = false) ∧ F.blkB x_1.1 = false) ∧
      (List.length x = 1 ∨ List.length x_1.1 = 1)) ∧ ¬x_1.1 = List.dropLast x
  atypes : ∀ x ∈ A.types, F.tab x.2 (F.indN x.1) = true
  aroles : ∀ x ∈ A.roles, (F.indN x.2.2, x.1) ∈ F.adj (F.indN x.2.1)
  adiff : ∀ x ∈ A.diff, ¬F.indN x.1 = F.indN x.2
  node : ∀ x ∈ F.nodes, F.blkB x = true ∨
    (∀ x_1 ∈ cs.toList, (F.tab x_1 x = F.evalOne sup sl x x_1 ∧ (¬List.length x = 1 ∨ F.nnOK sup x x_1 = true)) ∧
      F.transOK sup sl X x x_1 = true) ∧ ∀ x_1 ∈ X.gcis, F.tab (gciC x_1) x = true

theorem ok_of_core (h : F.core sup cs sl X A = true) : Ok F sup cs sl X A := by
  simp only [core, chkRoles, chkClosure, chkShape, chkLat, chkABox, chkNode,
    Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq, List.contains_iff_mem,
    List.mem_range] at h
  casesm* _ ∧ _
  constructor <;> assumption

theorem ok_of_check (h : F.check sup cs sl X A = true) : Ok F sup cs sl X A :=
  ok_of_core (by simp only [check, Bool.and_eq_true] at h; exact h.1)

/-- The pairwise blocking condition, unpacked. -/
def PairOk (F : FG) (cs : Std.HashSet XC) : Prop :=
  ∀ x ∈ F.nodes,
    ((List.dropLast x = [] ∨ F.blkB (List.dropLast x) = true) ∨ F.blkB x = false) ∨
      ((3 ≤ List.length x ∧
        ∀ x_1 ∈ cs.toList, F.tab x_1 (F.rep (List.dropLast (F.rep x))) = F.tab x_1 (List.dropLast x)) ∧
        ∀ x_1 ∈ F.erole (F.rep x), x_1 ∈ F.erole x) ∧ ∀ x_1 ∈ F.erole x, x_1 ∈ F.erole (F.rep x)

theorem pair_of_chk (h : F.chkPair cs = true) : PairOk F cs := by
  simp only [chkPair, PairOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at h ⊢
  exact h

theorem pair_of_check (h : F.check sup cs sl X A = true) : PairOk F cs := by
  simp only [check, Bool.and_eq_true] at h; exact pair_of_chk h.2

/-! ### Roles and neighbours -/

variable (hk : Ok F sup cs sl X A)
include hk

theorem sub_iff {r : Role} (hr : r ∈ F.leftRoles sl X.trans) (s : Role) :
    (SubRole X.rias r s ↔ s ∈ sup r) ∧ (SubRole X.rias r.inverse s ↔ s ∈ sup r.inverse) := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk.roles r hr
  rw [h1, h2]
  exact ⟨⟨supsOf_complete h3, supsOf_sound⟩, ⟨supsOf_complete h4, supsOf_sound⟩⟩

omit hk in
theorem left_erole {x : QNode} (hx : x ∈ F.nodes) {r : Role} (hr : r ∈ F.erole x) :
    r ∈ F.leftRoles sl X.trans := by
  simp only [leftRoles, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl ⟨x, hx, Or.inl hr⟩)

omit hk in
theorem left_adj {x : QNode} (hx : x ∈ F.nodes) {p : QNode × Role} (hp : p ∈ F.adj x) :
    p.2 ∈ F.leftRoles sl X.trans := by
  simp only [leftRoles, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl ⟨x, hx, Or.inr ⟨p, hp, rfl⟩⟩)

omit hk in
theorem left_sl {r : Role} (hr : r ∈ sl) : r ∈ F.leftRoles sl X.trans := by
  simp only [leftRoles, List.mem_append]; exact Or.inl (Or.inr hr)

omit hk in
theorem left_trans {R : Role} (hR : R.name ∈ X.trans) : R ∈ F.leftRoles sl X.trans := by
  simp only [leftRoles, transR, List.mem_append, List.mem_map]
  rcases R with ⟨n, b⟩
  cases b
  · exact Or.inr (Or.inl ⟨n, hR, rfl⟩)
  · exact Or.inr (Or.inr ⟨n, hR, rfl⟩)

theorem mem_G {x : QNode} : x ∈ (F.toNG cs.toList).nodes ↔ x ∈ F.nodes := by
  simp [toNG]

theorem lat_iff {x y : QNode} {r : Role} :
    r ∈ (F.toNG cs.toList).lat x y ↔ F.mem x = true ∧ (y, r) ∈ F.adj x := by
  simp only [toNG, latF]
  split
  · rename_i h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, h, true_and]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩; exact hp
    · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
  · rename_i h; simp [h]

theorem label_unb {x : QNode} (hb : F.blkB x = false) :
    (F.toNG cs.toList).label x = F.lab cs.toList x := by
  simp [toNG, rep_unb hb]

theorem tree_iff {x : QNode} (hx : x ∈ F.nodes) (r : Role) (y : QNode) :
    (F.toNG cs.toList).Nbr X.rias x r y ↔ F.treeB sup x r y = true := by
  have e1 : ∀ z, z ∈ (F.toNG cs.toList).toQGraph.nodes ↔ F.mem z = true := fun z => by
    rw [← mem_nodes]; exact mem_G hk
  simp only [QGraph.Nbr, treeB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq, List.contains_iff_mem, e1]
  refine Iff.trans and_assoc.symm (and_congr_right fun hxy => or_congr ?_ ?_)
  all_goals have hy := hxy.2
  · constructor
    · rintro ⟨k, rfl, r', hr', hs⟩
      have hyn : x ++ [k] ∈ F.nodes := mem_nodes.2 hy
      have hr'' : r' ∈ F.erole (x ++ [k]) := by simpa [toNG] using hr'
      exact ⟨⟨by simp, by simp⟩, r', hr'', ((sub_iff hk (left_erole hyn hr'') r).1).1 hs⟩
    · rintro ⟨⟨hy0, hyx⟩, r', hr', hs⟩
      obtain ⟨k, rfl⟩ := snoc_iff.2 ⟨hy0, hyx⟩
      have hyn : x ++ [k] ∈ F.nodes := mem_nodes.2 hy
      exact ⟨k, rfl, r', by simpa [toNG] using hr', ((sub_iff hk (left_erole hyn hr') r).1).2 hs⟩
  · constructor
    · rintro ⟨k, rfl, r', hr', hs⟩
      have hr'' : r' ∈ F.erole (y ++ [k]) := by simpa [toNG] using hr'
      exact ⟨⟨by simp, by simp⟩, r', hr'', ((sub_iff hk (left_erole hx hr'') r).2).1 hs⟩
    · rintro ⟨⟨hx0, hxy⟩, r', hr', hs⟩
      obtain ⟨k, hk'⟩ := snoc_iff.2 ⟨hx0, hxy⟩
      subst hk'
      exact ⟨k, rfl, r', by simpa [toNG] using hr', ((sub_iff hk (left_erole hx hr') r).2).2 hs⟩

theorem latn_iff {x : QNode} (hx : x ∈ F.nodes) (r : Role) (y : QNode) :
    (∃ r' ∈ (F.toNG cs.toList).lat x y, SubRole X.rias r' r) ↔ F.latB sup x r y = true := by
  have hmx : F.mem x = true := mem_nodes.1 hx
  simp only [latB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem, hmx, true_and]
  constructor
  · rintro ⟨r', hr', hs⟩
    obtain ⟨-, hp⟩ := (lat_iff hk).1 hr'
    exact ⟨(y, r'), hp, rfl, ((sub_iff hk (left_adj hx hp) r).1).1 hs⟩
  · rintro ⟨⟨y', r'⟩, hp, hpy, hs⟩
    simp only at hpy hs; subst hpy
    exact ⟨r', (lat_iff hk).2 ⟨hmx, hp⟩, ((sub_iff hk (left_adj hx hp) r).1).2 hs⟩

theorem loop_iff {x : QNode} (hb : F.blkB x = false) (r : Role) (y : QNode) :
    (y = x ∧ (F.toNG cs.toList).Loop X.rias x r) ↔ F.loopE sup sl x r y = true := by
  simp only [NGraph.Loop, loopE, loopB, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    Bool.or_eq_true, List.contains_iff_mem]
  rw [label_unb hk hb]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r', hr', hs⟩
    obtain ⟨hc, ht⟩ := lab_pos.1 hr'
    have hsl : r' ∈ sl := by rw [hk.hsl]; exact mem_selfs.2 hc
    have := sub_iff hk (left_sl hsl) r
    refine ⟨r', hsl, ht, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl (this.1.1 hs)
    · exact Or.inr (this.2.1 hs)
  · rintro ⟨r', hsl, ht, hs⟩
    have hc : XC.self r' ∈ cs.toList := by rw [hk.hsl] at hsl; exact mem_selfs.1 hsl
    have := sub_iff hk (left_sl hsl) r
    refine ⟨r', lab_pos.2 ⟨hc, ht⟩, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl (this.1.2 hs)
    · exact Or.inr (this.2.2 hs)

/-- The graph relation is the checker's `nbB` at unblocked nodes. -/
theorem nnbr_iff {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) (r : Role) (y : QNode) :
    (F.toNG cs.toList).NNbr X.rias x r y ↔ F.nbB sup sl x r y = true := by
  simp only [NGraph.NNbr, nbB, Bool.or_eq_true]
  exact or_congr (tree_iff hk hx r y) (or_congr (latn_iff hk hx r y) (loop_iff hk hb r y))

/-- Every graph neighbour is a candidate. -/
theorem cand_of_nnbr {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) {r : Role} {y : QNode}
    (h : (F.toNG cs.toList).NNbr X.rias x r y) : y ∈ F.cands x := by
  simp only [cands, List.mem_append, List.mem_map, List.mem_singleton]
  rcases h with ⟨-, hy, (⟨k, rfl, -⟩ | ⟨k, rfl, -⟩)⟩ | ⟨r', hr', -⟩ | ⟨rfl, -⟩
  · have hy' : x ++ [k] ∈ F.nodes := (mem_G hk).1 hy
    have := ((hk.shape _ hy').1).1
    have hx0 : x ≠ [] := by
      rintro rfl; have := hk.root; rw [mem_nodes] at hx; rw [hx] at this; cases this
    simp only [List.dropLast_concat] at this
    rcases this with h0 | ⟨-, hkid⟩
    · exact absurd h0 hx0
    · exact Or.inl (Or.inl (Or.inl hkid))
  · exact Or.inl (Or.inl (Or.inr (by simp)))
  · obtain ⟨-, hp⟩ := (lat_iff hk).1 hr'
    exact Or.inl (Or.inr ⟨(y, r'), hp, rfl⟩)
  · exact Or.inr rfl

/-! ### The fields of `NFinal` -/

theorem sub_mem {c d : XC} (hc : c ∈ cs.toList) (hd : d ∈ subs c) : d ∈ cs.toList :=
  mem_cl.2 ((hk.clo c hc).1.2 d hd)

omit hk in
theorem mem_transR {R : Role} {trans : List Nat} (h : R.name ∈ trans) : R ∈ transR trans := by
  simp only [transR, List.mem_append, List.mem_map]
  rcases R with ⟨n, b⟩
  cases b
  · exact Or.inl ⟨n, h, rfl⟩
  · exact Or.inr ⟨n, h, rfl⟩

theorem simple_of {r : Role} (hr : r ∈ countRoles cs.toList) : Simple (xtop X) r := by
  intro R hR hs
  have hR' : R.name ∈ X.trans := hR
  have h1 := ((sub_iff hk (left_trans hR') r).1).1 hs
  have h2 := hk.simple r hr
  simp only [simpleB, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
  have := h2 R (mem_transR hR')
  simp [h1] at this

theorem nodeOK {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) :
    (∀ c ∈ cs.toList, (F.tab c x = F.evalOne sup sl x c ∧ (¬ x.length = 1 ∨ F.nnOK sup x c = true)) ∧
      F.transOK sup sl X x c = true) ∧ ∀ g ∈ X.gcis, F.tab (gciC g) x = true :=
  (hk.node x hx).resolve_left (by simp [hb])

theorem ev {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) {c : XC} (hc : c ∈ cs.toList) :
    F.tab c x = F.evalOne sup sl x c := (((nodeOK hk hx hb).1 c hc).1).1

theorem lab_of_tab {y : QNode} {c : XC} (hc : c ∈ cs.toList) :
    (⟨c, !F.tab c (F.rep y)⟩ : XS) ∈ (F.toNG cs.toList).label y := by
  show _ ∈ F.lab cs.toList (F.rep y)
  rw [lab_mem]; exact ⟨hc, rfl⟩

theorem pos_of_tab {y : QNode} {c : XC} (hc : c ∈ cs.toList) (h : F.tab c (F.rep y) = true) :
    (⟨c, false⟩ : XS) ∈ (F.toNG cs.toList).label y := by
  have := lab_of_tab hk (y := y) hc; rwa [h] at this

theorem neg_of_tab {y : QNode} {c : XC} (hc : c ∈ cs.toList) (h : F.tab c (F.rep y) = false) :
    (⟨c, true⟩ : XS) ∈ (F.toNG cs.toList).label y := by
  have := lab_of_tab hk (y := y) hc; rwa [h] at this

theorem tab_of_not_neg {y : QNode} {c : XC} (hc : c ∈ cs.toList)
    (h : (⟨c, true⟩ : XS) ∉ (F.toNG cs.toList).label y) : F.tab c (F.rep y) = true := by
  cases ht : F.tab c (F.rep y)
  · exact absurd (neg_of_tab hk hc ht) h
  · rfl

theorem succs_spec {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) {r : Role} {c : XC}
    (hc : c ∈ cs.toList) {y : QNode} (hy : y ∈ F.succs sup sl x r c) :
    (F.toNG cs.toList).NNbr X.rias x r y ∧ (⟨c, false⟩ : XS) ∈ (F.toNG cs.toList).label y := by
  simp only [succs, List.mem_dedup, List.mem_filter, Bool.and_eq_true] at hy
  exact ⟨(nnbr_iff hk hx hb r y).2 hy.2.1, pos_of_tab hk hc hy.2.2⟩

theorem atLeast_of {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) {n : Nat} {r : Role}
    {c : XC} (hc : c ∈ cs.toList) (h : n ≤ (F.succs sup sl x r c).length) :
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys,
      (F.toNG cs.toList).NNbr X.rias x r y ∧ (⟨c, false⟩ : XS) ∈ (F.toNG cs.toList).label y := by
  refine ⟨(F.succs sup sl x r c).take n, ?_, ?_, fun y hy => succs_spec hk hx hb hc
    (List.mem_of_mem_take hy)⟩
  · exact (List.nodup_dedup _).sublist (List.take_sublist _ _)
  · simp [List.length_take, Nat.min_eq_left h]

theorem atMost_of {x : QNode} (hx : x ∈ F.nodes) (hb : F.blkB x = false) {n : Nat} {r : Role}
    {c : XC} (hc : c ∈ cs.toList) (h : (F.succs sup sl x r c).length ≤ n) :
    ∀ ys : List QNode, ys.Nodup → (∀ y ∈ ys, (F.toNG cs.toList).NNbr X.rias x r y ∧
      (⟨c, true⟩ : XS) ∉ (F.toNG cs.toList).label y) → ys.length ≤ n := by
  intro ys hnd hys
  have hsub : ys ⊆ F.succs sup sl x r c := by
    intro y hy
    obtain ⟨h1, h2⟩ := hys y hy
    simp only [succs, List.mem_dedup, List.mem_filter, Bool.and_eq_true]
    exact ⟨cand_of_nnbr hk hx hb h1, (nnbr_iff hk hx hb r y).1 h1, tab_of_not_neg hk hc h2⟩
  exact Nat.le_trans (List.subperm_of_subset hnd hsub).length_le h

theorem ncore : NCore (xtop X) (F.toNG cs.toList) := by
  have hG : ∀ z, z ∈ (F.toNG cs.toList).nodes ↔ F.mem z = true := fun z => by
    rw [← mem_nodes]; exact mem_G hk
  have hblk : ∀ z, (F.toNG cs.toList).blk z ↔ F.blkB z = true := fun z => Iff.rfl
  have hunb : ∀ z, ¬ (F.toNG cs.toList).blk z ↔ F.blkB z = false := fun z => by
    rw [hblk]; simp
  have hlab : ∀ {z}, F.blkB z = false → (F.toNG cs.toList).label z = F.lab cs.toList z :=
    fun hz => label_unb hk hz
  have hnod : ∀ {z}, z ∈ (F.toNG cs.toList).nodes → z ∈ F.nodes := fun hz => mem_nodes.2 ((hG _).1 hz)
  have hrias : (xtop X).rias = X.rias := rfl
  constructor
  · intro h; have := hk.root; rw [(hG _).1 h] at this; cases this
  · intro x k hy hx0
    have := ((hk.shape _ (hnod hy)).1).1
    simp only [List.dropLast_concat] at this
    rcases this with h | ⟨h, -⟩
    · exact absurd h hx0
    · exact (hG _).2 h
  · intro o ho hl
    rw [hunb]
    have := ((hk.shape _ (hnod ho)).1).2
    rcases this with h | h
    · exact absurd hl h
    · exact h
  · intro x k h
    rw [hblk] at h ⊢
    simp only [blkB, List.any_eq_true, List.mem_inits] at h ⊢
    obtain ⟨p, hp, hpb⟩ := h
    exact ⟨p, hp.trans (List.prefix_append x [k]), hpb⟩
  · intro x k hx0 hxb hy
    rw [hunb] at hxb
    have := (hk.shape _ (hnod hy)).2
    simp only [List.dropLast_concat] at this
    rcases this with (h | h) | ⟨⟨h1, h2⟩, h3⟩
    · exact absurd h hx0
    · rw [hxb] at h; cases h
    · exact ⟨(hG _).2 h1, (hunb _).2 h2, h3⟩
  · intro y hy; exact rep_unb ((hunb y).1 hy)
  · intro x y r h
    obtain ⟨hmx, hp⟩ := (lat_iff hk).1 h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := hk.lat x (mem_nodes.2 hmx) (y, r) hp
    exact (lat_iff hk).2 ⟨h2, h1⟩
  · intro x y r h
    obtain ⟨hmx, hp⟩ := (lat_iff hk).1 h
    obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := hk.lat x (mem_nodes.2 hmx) (y, r) hp
    exact ⟨(hG _).2 hmx, (hG _).2 h2, (hunb _).2 h3, (hunb _).2 h4, h5⟩
  · intro x y r h
    obtain ⟨hmx, hp⟩ := (lat_iff hk).1 h
    exact (hk.lat x (mem_nodes.2 hmx) (y, r) hp).2
  · intro i
    show F.indN i ∈ (F.toNG cs.toList).nodes ∧ (F.indN i).length = 1
    simp only [indN]
    split
    · rename_i hi; exact ⟨(hG _).2 (hk.inds i hi).1, (hk.inds i hi).2⟩
    · exact ⟨(hG _).2 hk.dflt1, hk.dflt2⟩
  · intro x hx hxb s hs
    rw [hunb] at hxb; rw [hlab hxb, lab_mem] at hs
    have := (hk.clo _ hs.1).1.1
    rcases s with ⟨c, b⟩
    cases c <;> simp_all [XS.NoW, noW]
  · intro x hx hxb r hs
    rw [hunb] at hxb; rw [hlab hxb, lab_neg] at hs
    have hx' := hnod hx
    refine ⟨simple_of hk (by simp only [countRoles, List.mem_filterMap]; exact ⟨_, hs.1, rfl⟩), ?_⟩
    rw [hrias, nnbr_iff hk hx' hxb]
    have := ev hk hx' hxb hs.1
    rw [hs.2] at this; simp only [evalOne] at this
    rw [← this]; simp
  · intro x hx hxb i hs
    rw [hunb] at hxb; rw [hlab hxb, lab_pos] at hs
    have := ev hk (hnod hx) hxb hs.1
    rw [hs.2] at this; simp only [evalOne] at this
    exact (beq_iff_eq.1 this.symm)
  · intro x hx hxb i hs
    rw [hunb] at hxb; rw [hlab hxb, lab_neg] at hs
    have := ev hk (hnod hx) hxb hs.1
    rw [hs.2] at this; simp only [evalOne] at this
    intro he; rw [he] at this; simp [toNG] at this
  · intro x hx hxb
    rw [hunb] at hxb; rw [hlab hxb]
    have hx' := hnod hx
    refine ⟨fun c ⟨h1, h2⟩ => ?_, fun h => ?_, fun h => ?_, fun r c h => ?_⟩
    · rw [lab_pos] at h1; rw [lab_neg] at h2; rw [h1.2] at h2; cases h2.2
    · rw [lab_pos] at h; have := ev hk hx' hxb h.1; rw [h.2] at this; simp [evalOne] at this
    · rw [lab_neg] at h; have := ev hk hx' hxb h.1; rw [h.2] at this; simp [evalOne] at this
    · rw [lab_neg] at h; have := ev hk hx' hxb h.1; rw [h.2] at this; simp [evalOne] at this
  · intro x hx hxb s hs p hp
    rw [hunb] at hxb; rw [hlab hxb] at hs ⊢
    rcases s with ⟨c, b⟩
    cases c <;> simp only [XS.notPart, Option.some.injEq, reduceCtorEq] at hp
    subst hp
    rename_i c
    rw [lab_mem] at hs ⊢
    have := ev hk (hnod hx) hxb hs.1
    simp only [evalOne] at this
    refine ⟨sub_mem hk hs.1 (by simp [subs]), ?_⟩
    simp only at hs ⊢; rw [hs.2, this]; simp
  · intro x hx hxb s hs p q hpq
    rw [hunb] at hxb; rw [hlab hxb] at hs ⊢
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.andParts, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hpq
    all_goals obtain ⟨rfl, rfl⟩ := hpq
    all_goals rename_i c d
    · rw [lab_pos] at hs ⊢; rw [lab_pos]
      have := ev hk (hnod hx) hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have hc := sub_mem hk hs.1 (c := .and c d) (d := c) (by simp [subs])
      have hd := sub_mem hk hs.1 (c := .and c d) (d := d) (by simp [subs])
      replace this := this.symm
      simp only [Bool.and_eq_true] at this
      exact ⟨⟨hc, this.1⟩, hd, this.2⟩
    · rw [lab_neg] at hs ⊢; rw [lab_neg]
      have := ev hk (hnod hx) hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have hc := sub_mem hk hs.1 (c := .or c d) (d := c) (by simp [subs])
      have hd := sub_mem hk hs.1 (c := .or c d) (d := d) (by simp [subs])
      replace this := this.symm
      simp only [Bool.or_eq_false_iff] at this
      exact ⟨⟨hc, this.1⟩, hd, this.2⟩
  · intro x hx hxb s hs p q hpq
    rw [hunb] at hxb; rw [hlab hxb] at hs ⊢
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.orParts, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hpq
    all_goals obtain ⟨rfl, rfl⟩ := hpq
    all_goals rename_i c d
    · rw [lab_neg] at hs; rw [lab_neg, lab_neg]
      have := ev hk (hnod hx) hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have hc := sub_mem hk hs.1 (c := .and c d) (d := c) (by simp [subs])
      have hd := sub_mem hk hs.1 (c := .and c d) (d := d) (by simp [subs])
      cases h1 : F.tab c x
      · exact Or.inl ⟨hc, rfl⟩
      · rw [h1] at this; exact Or.inr ⟨hd, by simpa using this.symm⟩
    · rw [lab_pos] at hs; rw [lab_pos, lab_pos]
      have := ev hk (hnod hx) hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have hc := sub_mem hk hs.1 (c := .or c d) (d := c) (by simp [subs])
      have hd := sub_mem hk hs.1 (c := .or c d) (d := d) (by simp [subs])
      cases h1 : F.tab c x
      · rw [h1] at this; exact Or.inr ⟨hd, by simpa using this.symm⟩
      · exact Or.inl ⟨hc, rfl⟩
  · intro x hx hxb ρ hρ _ _
    rw [hunb] at hxb; rw [hlab hxb]
    simp only [xtop, List.mem_map] at hρ
    obtain ⟨g, hg, rfl⟩ := hρ
    rw [lab_pos]
    exact ⟨mem_cl.2 (hk.gci g hg), (nodeOK hk (hnod hx) hxb).2 g hg⟩
  · intro x _ _ δ hδ; simp [xtop] at hδ
  · intro x hx hxb s hs r f hf y hy
    rw [hunb] at hxb; rw [hlab hxb] at hs
    have hx' := hnod hx
    rw [hrias] at hy
    have hyc := cand_of_nnbr hk hx' hxb hy
    have hyn := (nnbr_iff hk hx' hxb r y).1 hy
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.allFiller, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hf
    all_goals obtain ⟨rfl, rfl⟩ := hf
    all_goals rename_i r0 c
    · rw [lab_neg] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have h1 : ¬ (F.nbB sup sl x r0 y = true ∧ F.tab c (F.rep y) = true) := fun h2 =>
        by have h3 := this.symm; rw [List.any_eq_false] at h3; exact h3 y hyc (by simp [h2.1, h2.2])
      exact neg_of_tab hk (sub_mem hk hs.1 (by simp [subs])) (by simpa [hyn] using h1)
    · rw [lab_pos] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      have h1 := List.all_eq_true.1 this.symm y hyc
      rw [hyn] at h1; simp only [Bool.not_true, Bool.false_or] at h1
      exact pos_of_tab hk (sub_mem hk hs.1 (by simp [subs])) h1
  · intro x hx hxb s hs S f hf R hR hRS y hy
    rw [hunb] at hxb; rw [hlab hxb] at hs
    have hx' := hnod hx
    rw [hrias] at hy hRS
    have hR' : R.name ∈ X.trans := hR
    have hyc := cand_of_nnbr hk hx' hxb hy
    have hyn := (nnbr_iff hk hx' hxb R y).1 hy
    have hSR := ((sub_iff hk (left_trans hR') S).1).1 hRS
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.allFiller, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hf
    all_goals obtain ⟨rfl, rfl⟩ := hf
    all_goals rename_i r0 c
    · rw [lab_neg] at hs
      have ht := ((nodeOK hk hx' hxb).1 _ hs.1).2
      have hret := (hk.clo _ hs.1).2
      simp only [transOK, hs.2, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.contains_iff_mem] at ht
      simp only [retOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hret
      have hm := (hret R (mem_transR hR')).resolve_left (by simp [hSR])
      have h1 := ((ht R (mem_transR hR')).resolve_left (by simp [hSR])) y hyc
      simp only [hyn, Bool.true_eq_false, false_or, reduceCtorEq] at h1
      exact neg_of_tab hk (mem_cl.2 hm) h1
    · rw [lab_pos] at hs
      have ht := ((nodeOK hk hx' hxb).1 _ hs.1).2
      have hret := (hk.clo _ hs.1).2
      simp only [transOK, hs.2, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.contains_iff_mem] at ht
      simp only [retOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hret
      have hm := (hret R (mem_transR hR')).resolve_left (by simp [hSR])
      have h1 := ((ht R (mem_transR hR')).resolve_left (by simp [hSR])) y hyc
      simp only [hyn, Bool.true_eq_false, false_or, reduceCtorEq] at h1
      exact pos_of_tab hk (mem_cl.2 hm) h1
  · intro x hx hxb s hs n r f hf
    rw [hunb] at hxb; rw [hlab hxb] at hs
    have hx' := hnod hx
    rw [hrias]
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.atLeastPart, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hf
    all_goals obtain ⟨rfl, rfl, rfl⟩ := hf
    all_goals rename_i c
    · rw [lab_pos] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      exact atLeast_of hk hx' hxb (sub_mem hk hs.1 (by simp [subs])) (by simpa using this.symm)
    · rw [lab_neg] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      exact atLeast_of hk hx' hxb (sub_mem hk hs.1 (by simp [subs])) (by simp at this; omega)
  · intro x hx hxb s hs r f hf
    rw [hunb] at hxb; rw [hlab hxb] at hs
    have hx' := hnod hx
    rw [hrias]
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp only [XS.exFiller, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hf
    all_goals obtain ⟨rfl, rfl⟩ := hf
    all_goals rename_i r c
    · rw [lab_pos] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      obtain ⟨y, hyc, hy⟩ := List.any_eq_true.1 this.symm
      simp only [Bool.and_eq_true] at hy
      exact ⟨y, (nnbr_iff hk hx' hxb r y).2 hy.1, pos_of_tab hk (sub_mem hk hs.1 (by simp [subs])) hy.2⟩
    · rw [lab_neg] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      obtain ⟨y, hyc, hy⟩ := List.all_eq_false.1 this.symm
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hy
      exact ⟨y, (nnbr_iff hk hx' hxb r y).2 hy.1, neg_of_tab hk (sub_mem hk hs.1 (by simp [subs]))
        (by simpa using hy.2)⟩
  · intro x hx hxb s hs n r c hp
    rw [hunb] at hxb; rw [hlab hxb] at hs
    have hx' := hnod hx
    rw [hrias]
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp only [XS.atMostPart, reduceCtorEq] at hp
    · rename_i m r' d
      cases m with
      | zero => simp at hp
      | succ m =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        rw [lab_neg] at hs
        have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
        refine ⟨simple_of hk (by simp only [countRoles, List.mem_filterMap]; exact ⟨_, hs.1, rfl⟩),
          atMost_of hk hx' hxb (sub_mem hk hs.1 (by simp [subs])) ?_⟩
        simp at this; omega
    · rename_i m r' d
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rw [lab_pos] at hs
      have := ev hk hx' hxb hs.1; rw [hs.2] at this; simp only [evalOne] at this
      exact ⟨simple_of hk (by simp only [countRoles, List.mem_filterMap]; exact ⟨_, hs.1, rfl⟩),
        atMost_of hk hx' hxb (sub_mem hk hs.1 (by simp [subs])) (by simpa using this.symm)⟩
  · intro o ho hl s hs n r c hp t ht r' hr' hsub
    have ho' := hnod ho
    have hob : F.blkB o = false := by
      have := ((hk.shape _ ho').1).2
      rcases this with h | h
      · exact absurd hl h
      · exact h
    rw [hlab hob] at hs
    rw [hrias] at hsub
    obtain ⟨-, hp'⟩ := (lat_iff hk).1 hr'
    have hrr := ((sub_iff hk (left_adj ho' hp') r).1).1 hsub
    have hnn : ∀ c', c' ∈ cs.toList → F.nnOK sup o c' = true := fun c' hc' =>
      (((nodeOK hk ho' hob).1 c' hc').1.2).resolve_left (by simp [hl])
    have key : F.nnAt sup o r c = true → F.tab c (F.rep t) = false := by
      intro h
      simp only [nnAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem, decide_eq_true_eq] at h
      rcases h _ hp' with (h1 | h1) | h1
      · simp at h1; omega
      · simp [hrr] at h1
      · exact h1
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp only [XS.atMostPart, reduceCtorEq] at hp
    · rename_i m r'' d
      cases m with
      | zero => simp at hp
      | succ m =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        rw [lab_neg] at hs
        have h1 := hnn _ hs.1
        simp only [nnOK, hs.2, Bool.false_or] at h1
        exact neg_of_tab hk (sub_mem hk hs.1 (by simp [subs])) (key h1)
    · rename_i m r'' d
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rw [lab_pos] at hs
      have h1 := hnn _ hs.1
      simp only [nnOK, hs.2, Bool.not_true, Bool.false_or] at h1
      exact neg_of_tab hk (sub_mem hk hs.1 (by simp [subs])) (key h1)

theorem nfinal (hp : PairOk F cs) : NFinal (xtop X) (F.toNG cs.toList) := by
  have hc := ncore hk
  have hG : ∀ z, z ∈ (F.toNG cs.toList).nodes ↔ F.mem z = true := fun z => by
    rw [← mem_nodes]; exact mem_G hk
  have hblk : ∀ z, (F.toNG cs.toList).blk z ↔ F.blkB z = true := fun z => Iff.rfl
  have hunb : ∀ z, ¬ (F.toNG cs.toList).blk z ↔ F.blkB z = false := fun z => by
    rw [hblk]; simp
  have hlab : ∀ {z}, F.blkB z = false → (F.toNG cs.toList).label z = F.lab cs.toList z :=
    fun hz => label_unb hk hz
  have hnod : ∀ {z}, z ∈ (F.toNG cs.toList).nodes → z ∈ F.nodes := fun hz => mem_nodes.2 ((hG _).1 hz)
  have hrias : (xtop X).rias = X.rias := rfl
  refine { root_out := hc.root_out, tree := hc.tree, nom_unb := hc.nom_unb, down := hc.down, rep_node := hc.rep_node, rep_self := hc.rep_self, lat_symm := hc.lat_symm, lat_node := hc.lat_node, lat_tree := hc.lat_tree, ind_node := hc.ind_node, noW := hc.noW, selfNeg := hc.selfNeg, nomPos := hc.nomPos, nomNeg := hc.nomNeg, clash := hc.clash, not := hc.not, and := hc.and, or := hc.or, rule := hc.rule, domain := hc.domain, all := hc.all, allTrans := hc.allTrans, atLeast := hc.atLeast, ex := hc.ex, atMost := hc.atMost, nn := hc.nn, pairwise := ?_ }
  intro x k hxb hy hyb
  rw [hunb] at hxb; rw [hblk] at hyb
  have hy' := hnod hy
  have hx0 : x ≠ [] := by
    intro h; subst h
    have := ((hk.shape _ hy').1).2
    simp only [List.nil_append, List.length_singleton, not_true_eq_false, false_or] at this hyb
    rw [this] at hyb; cases hyb
  have hrep := (hk.shape _ hy').2
  simp only [List.dropLast_concat] at hrep
  rcases hrep with (h | h) | ⟨⟨hr1, hr2⟩, hr3⟩
  · exact absurd h hx0
  · rw [hxb] at h; cases h
  rcases hp _ hy' with ((h | h) | h) | ⟨⟨⟨h3, htab⟩, he1⟩, he2⟩
  · simp at h; exact absurd h hx0
  · simp only [List.dropLast_concat] at h; rw [hxb] at h; cases h
  · rw [hyb] at h; cases h
  simp only [List.dropLast_concat] at htab
  refine ⟨?_, ?_, ?_, ?_⟩
  · show F.lab cs.toList (F.rep (F.rep (x ++ [k]))) = F.lab cs.toList (F.rep (x ++ [k]))
    rw [rep_unb hr2]
  · show F.lab cs.toList (F.rep (F.rep (x ++ [k])).dropLast) = F.lab cs.toList (F.rep x)
    rw [rep_unb hxb]
    simp only [lab]
    congr 1
    exact List.map_congr_left fun c hc => by rw [htab c hc]
  · show (F.erole (F.rep (x ++ [k]))).toFinset = (F.erole (x ++ [k])).toFinset
    ext r; simp only [List.mem_toFinset]; exact ⟨he1 r, he2 r⟩
  · simp at h3; omega

/-! ### Against the source -/

theorem abox_types : ∀ p ∈ A.types,
    (⟨p.2, false⟩ : XS) ∈ (F.toNG cs.toList).label ((F.toNG cs.toList).ind p.1) := by
  intro p hp
  show _ ∈ F.lab cs.toList (F.rep (F.indN p.1))
  have hn : F.indN p.1 ∈ F.nodes ∧ (F.indN p.1).length = 1 := by
    simp only [indN]; split
    · rename_i hi; exact ⟨mem_nodes.2 (hk.inds _ hi).1, (hk.inds _ hi).2⟩
    · exact ⟨mem_nodes.2 hk.dflt1, hk.dflt2⟩
  have hb : F.blkB (F.indN p.1) = false := by
    rcases ((hk.shape _ hn.1).1).2 with h | h
    · exact absurd hn.2 h
    · exact h
  rw [rep_unb hb, lab_pos]
  exact ⟨mem_cl.2 (hk.types p hp), hk.atypes p hp⟩

theorem abox_roles : ∀ p ∈ A.roles,
    p.1 ∈ (F.toNG cs.toList).lat ((F.toNG cs.toList).ind p.2.1) ((F.toNG cs.toList).ind p.2.2) := by
  intro p hp
  refine (lat_iff hk).2 ⟨?_, hk.aroles p hp⟩
  show F.mem (F.indN p.2.1) = true
  simp only [indN]; split
  · rename_i hi; exact (hk.inds _ hi).1
  · exact hk.dflt1

theorem abox_diff : ∀ p ∈ A.diff, (F.toNG cs.toList).ind p.1 ≠ (F.toNG cs.toList).ind p.2 :=
  hk.adiff

end Sound

section OWLLink

variable {F : FG} {sup : Role → List Role} {cs : Std.HashSet XC} {sl : List Role}
  {X : XTBox} {A : XABox} {σ : Sig} {O : OWL.Ontology}

/-- The model of a checked graph, as an OWL model of the source (with no data values). -/
theorem fg_model (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.check sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false) :
    ∃ (D : Type) (J : OWL.Interp OWL.DatatypeMap.trivial D) (d : D), OWL.Model O J ∧
      ∀ a, (J.cls (σ.cn a) d ↔ (⟨.atom a, false⟩ : XS) ∈ (F.toNG cs.toList).label x) := by
  have hk := ok_of_check h
  obtain ⟨D, I, hO, hA, hmod⟩ := nmodel_of_final (nfinal hk (pair_of_check h)) hk.chains (xtop_complete X)
    (abox_types hk) (abox_roles hk) (abox_diff hk)
  obtain ⟨d, -, hat⟩ := hmod x ((mem_G hk).2 (mem_nodes.2 hx)) (by simp [toNG, hxb])
  have hm := xtoOWL_modelA (σ.cn_inj hσ) (σ.rn_inj hσ) (σ.inm_inj hσ) I d hO hA
  refine ⟨D, _, d, σ.trOnt_model _ (fun _ _ _ h => h) htr hm, fun a => ?_⟩
  constructor
  · rintro ⟨a', ha', hd⟩
    rw [σ.cn_inj hσ ha'] at hd
    exact (hat a).1 hd
  · intro hl; exact ⟨a, rfl, (hat a).2 hl⟩

/-- **A checked graph refutes a subsumption of the source.** -/
theorem fg_nonsub (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.check sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false)
    {a b : Nat} (ha : cs.contains (.atom a) = true) (hta : F.tab (.atom a) x = true)
    (htb : F.tab (.atom b) x = false) : ¬ OWL.EntailsSub O (σ.cn a) (σ.cn b) := by
  have hk := ok_of_check h
  intro he
  obtain ⟨D, J, d, hm, hat⟩ := fg_model hσ htr h hx hxb
  have hb := (hat b).1 (@he OWL.DatatypeMap.trivial D ⟨d⟩ J hm d ((hat a).2 (by
    rw [label_unb hk hxb, lab_pos]; exact ⟨mem_cl.2 ha, hta⟩)))
  rw [label_unb hk hxb, lab_pos] at hb
  rw [htb] at hb; cases hb.2

/-- **A checked graph shows a source class satisfiable.** -/
theorem fg_sat (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.check sup cs sl X A = true) {x : QNode} (hx : F.mem x = true) (hxb : F.blkB x = false)
    {a : Nat} (ha : cs.contains (.atom a) = true) (hta : F.tab (.atom a) x = true) :
    ¬ OWL.Unsatisfiable O (σ.cn a) := by
  have hk := ok_of_check h
  intro hu
  obtain ⟨D, J, d, hm, hat⟩ := fg_model hσ htr h hx hxb
  exact @hu OWL.DatatypeMap.trivial D ⟨d⟩ J hm d ((hat a).2 (by
    rw [label_unb hk hxb, lab_pos]; exact ⟨mem_cl.2 ha, hta⟩))

/-- **A checked graph shows the source consistent.** -/
theorem fg_consistent (hσ : σ.ok = true) (htr : σ.trOnt O = some (X, A))
    (h : F.check sup cs sl X A = true) : ¬ OWL.Inconsistent O := by
  have hk := ok_of_check h
  intro hi
  have hd : F.mem F.dflt = true := hk.dflt1
  have hdb : F.blkB F.dflt = false := by
    rcases ((hk.shape _ (mem_nodes.2 hd)).1).2 with h' | h'
    · exact absurd hk.dflt2 h'
    · exact h'
  obtain ⟨D, J, d, hm, -⟩ := fg_model hσ htr h hd hdb
  exact @hi OWL.DatatypeMap.trivial D ⟨d⟩ J hm

end OWLLink


end FG

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.FG.fg_nonsub
#print axioms ContextCalculus.KoncludeHT.Cert.FG.fg_sat
#print axioms ContextCalculus.KoncludeHT.Cert.FG.fg_consistent
