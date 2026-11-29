import ContextCalculus.CheckerTerm
import Std.Data.HashMap

/-!
# Per-run frontend check for KM's EL route: the checker (no Mathlib)

`docs/EL-RUST-REFINEMENT.md` section 17. The dump of one run holds

* the interner's names (`names`, id `k` is the string `names[k]`),
* the worker clauses as the interned atom rows and clause bounds that
  `nf_all` reads (`atoms`, `cls`; `srcOf` reads them as `FCL`s exactly as the
  Lean `NfCore.srcOf` of `lean-aeneas` does),
* the source ontology as `normalise` receives it: a node table of EL class
  expressions (`nodes`, children before parents) and the axioms over it (`axs`),
* untrusted readings: for each concept id a list of nodes (`cr`, a
  disjunction; a named class reads as its own `cls` node, a definer as its
  expression, an automaton state as the expressions it stands for) and for
  each Skolem function the existential node it witnesses (`fr`).

`check` accepts only when every clause is valid in every model of the source
under the readings (soundness) and every source axiom holds in the OWL
interpretation read off any model of the clauses (completeness). The proofs are
in `ELFrontCheck.lean`; this file only computes. Hash maps are used as
oracles only: every lookup result is re-checked against the arrays.
-/

namespace ContextCalculus.ELFrontCheck

open ContextCalculus ContextCalculus.CheckerTerm

deriving instance Hashable for FTerm
deriving instance Hashable for FPred
deriving instance Hashable for FLit
deriving instance Hashable for Clause

/-- An EL class expression node; children are node indices. -/
inductive Node where
  | cls (i : Nat)
  | top
  | bot
  | and (cs : List Nat)
  | ex (r : Nat) (c : Nat)
deriving DecidableEq, Repr, Inhabited, Hashable

/-- A source axiom over nodes (classes) and name ids (roles). -/
inductive SAx where
  | sub (c d : Nat)
  | equiv (c d : Nat)
  | disj (c d : Nat)
  | dom (r c : Nat)
  | rsub (r s : Nat)
  | chain (r1 r2 s : Nat)
  | trans (r : Nat)
  | refl (r : Nat)
  | sym (r : Nat)
deriving DecidableEq, Repr, Inhabited, Hashable

/-! ## The worker clauses (mirror of `lean-aeneas/NfCore/Read.lean`) -/

def g (a : List Nat) (j : Nat) : Nat := a.getD j 0

def readT (k x y : Nat) : FTerm :=
  if k = 0 then .var (x : Int) else if k = 1 then .app x (.var (y : Int)) else .const 0

def readA (a : List Nat) : FLit :=
  if g a 0 = 0 then .P (.concept (g a 1) (readT (g a 2) (g a 3) (g a 4)))
  else if g a 0 = 1 then
    .P (.role (g a 1) (readT (g a 2) (g a 3) (g a 4)) (readT (g a 5) (g a 6) (g a 7)))
  else .eq (.const 0) (.const 0)

def seg {α : Type} (l : List α) (lo hi : Nat) : List α := (l.drop lo).take (hi - lo)

def readC (atoms : List (List Nat)) (b0 b1 h1 : Nat) : FCL :=
  ⟨(seg atoms b0 b1).map readA, (seg atoms b1 h1).map readA⟩

def cb (c : List Nat) (j : Nat) : Nat := c.getD j 0

def readK (atoms : List (List Nat)) (cls : List (List Nat)) (k : Nat) : FCL :=
  let c := cls.getD k [0, 0, 0]
  readC atoms (cb c 0) (cb c 1) (cb c 2)

/-- The worker clause set of the rows. -/
def srcOf (atoms : List (List Nat)) (cls : List (List Nat)) : List FCL :=
  (List.range cls.length).map (readK atoms cls)

/-- The same clause, computed on arrays. -/
def readKA (atoms : Array (List Nat)) (cls : Array (List Nat)) (k : Nat) : FCL :=
  let c := cls.getD k [0, 0, 0]
  let b0 := cb c 0
  let b1 := cb c 1
  let h1 := cb c 2
  ⟨((atoms.extract b0 b1).toList).map readA, ((atoms.extract b1 h1).toList).map readA⟩

/-! ## The dump -/

structure Dump where
  names : Array String
  atoms : Array (List Nat)
  cls : Array (List Nat)
  nodes : Array Node
  axs : Array SAx
  cr : Array (List Nat)
  fr : Array Nat
  deriving Inhabited

/-- The last segment of a name, after its last `#` or `/`. -/
def lastSeg (l : List Char) : List Char := (l.reverse.takeWhile fun c => c != '#' && c != '/').reverse

/-- Mirror of `calc::is_internal_concept`: KM's own names (`Q_<digits>`,
`__…`, `_aux…`, `aux_…`, `def_…`, after the last `#` or `/`). -/
def isInternalL (l : List Char) : Bool :=
  let s := lastSeg l
  (match s with
    | 'Q' :: '_' :: rest => !rest.isEmpty && rest.all Char.isDigit
    | _ => false) ||
  s.take 2 == ['_', '_'] || s.take 4 == ['_', 'a', 'u', 'x'] || s.take 4 == ['a', 'u', 'x', '_'] ||
  s.take 4 == ['d', 'e', 'f', '_']

def isInternal (name : String) : Bool := isInternalL name.toList

def v0 : FTerm := .var 0
def v1 : FTerm := .var 1
def v2 : FTerm := .var 2
def cA (k : Nat) (t : FTerm) : FLit := .P (.concept k t)
def rA (k : Nat) (s t : FTerm) : FLit := .P (.role k s t)

/-- The checker's view: the dump with its clause array and oracle indices. -/
structure Ctx where
  d : Dump
  cl : Array FCL
  clIdx : FCL → Option Nat
  axIdx : SAx → Option Nat
  /-- Clauses with body `[C a v0]` (by `a`). -/
  bodyIdx : Nat → List Nat
  /-- Clauses with head `[C q v0]` (by `q`). -/
  headIdx : Nat → List Nat
  /-- Concept ids reading exactly one node (by the node). -/
  inv : Nat → List Nat
  /-- Super-roles by clause `[R s v0 v1] → [R u v0 v1]` (by `s`). -/
  supIdx : Nat → List Nat
  /-- The role axioms of the source. -/
  rax : List SAx
  /-- The propagation table (`s`, filler concept, head concept). -/
  tab : Array (Nat × Option Nat × Nat)
  tabIdx : (Nat × Option Nat × Nat) → Option Nat
  tabBy : (Nat × Option Nat) → List Nat
  /-- Names whose concept is KM's own (search heuristic only). -/
  aux : Nat → Bool
  /-- The id of a name. -/
  nameIdx : String → Option Nat
  /-- The index of a node. -/
  nodeIdx : Node → Option Nat
  /-- Super-roles by source role inclusions (by the role). -/
  rsup : Nat → List Nat
  /-- All super-roles (search only). -/
  rsupStar : Nat → List Nat
  /-- KM's own concepts reachable by at most three unary clauses (search only). -/
  fwdC : Nat → List Nat

namespace Ctx

variable (C : Ctx)

def nd (n : Nat) : Node := C.d.nodes.getD n .top
def crd (k : Nat) : List Nat := C.d.cr.getD k []
def frd (f : Nat) : Nat := C.d.fr.getD f 0

/-- `k` is a named class: it reads as its own `cls` node. -/
def named (k : Nat) : Bool :=
  decide (k < C.d.names.size) && match C.crd k with
    | [n] => C.nd n == .cls k
    | _ => false

/-- `c` is one of the clauses. -/
def findCl (c : FCL) : Bool :=
  match C.clIdx c with
  | some i => C.cl[i]? == some c
  | none => false

/-- `a` is one of the source axioms. -/
def hasAx (a : SAx) : Bool :=
  match C.axIdx a with
  | some i => C.d.axs[i]? == some a
  | none => false

/-! ### Soundness: one-step consequences of the source -/

/-- Role inclusion in the source, through at most `fuel` intermediate roles. -/
def rsF : Nat → Nat → Nat → Bool
  | 0, u, t => u == t || C.hasAx (.rsub u t)
  | fuel + 1, u, t => u == t || C.hasAx (.rsub u t) ||
      (C.rsup u).any fun v => C.hasAx (.rsub u v) && rsF fuel v t

/-- Role inclusion (or equality) in the source (the reachability oracle
`rsupStar` only prunes the search). -/
def rs (u t : Nat) : Bool :=
  u == t || C.hasAx (.rsub u t) || ((C.rsupStar u).contains t && C.rsF 6 u t)

/-- `r1 ∘ r2 ⊑ t` in the source (transitivity included). -/
def chainF (r1 r2 t : Nat) : Bool :=
  C.hasAx (.chain r1 r2 t) || (r1 == t && r2 == t && C.hasAx (.trans t))

def disjF (a b : Nat) : Bool := C.hasAx (.disj a b) || C.hasAx (.disj b a)

/-- `s ∘ u ⊑ t` through one source chain (or transitivity) and role
inclusions on each side. -/
def chainS (s u t : Nat) : Bool :=
  C.chainF s u t || C.rax.any fun ax => match ax with
    | .chain a b c => C.rs s a && C.rs u b && C.rs c t
    | .trans a => C.rs s a && C.rs u a && C.rs a t
    | _ => false

/-- The node `n` is empty in every model of the source. -/
def botOK (n : Nat) : Bool :=
  C.nd n == .bot ||
  (match C.nd n with
    | .and cs => cs.any fun a => cs.any fun b => C.disjF a b
    | _ => false)

/-- Node `n` is contained in node `m` in every model of the source. -/
def impl1 (n m : Nat) : Bool :=
  n == m || C.nd m == .top || C.botOK n ||
  (match C.nd n with | .and cs => cs.contains m | _ => false) ||
  C.hasAx (.sub n m) || C.hasAx (.equiv n m) || C.hasAx (.equiv m n) ||
  (match C.nd n, C.nd m with
    | .ex u c, .ex t c' => c == c' && C.rs u t
    | _, _ => false) ||
  (match C.nd n with | .ex u _ => C.hasAx (.dom u m) | _ => false)

/-- `s(x,y) ∧ n(y) → m(x)` in every model of the source. -/
def backOK (s n m : Nat) : Bool :=
  (match C.nd m with
    | .ex t c =>
        (C.rs s t && (C.nd c == .top || C.impl1 n c)) ||
        (match C.nd n with
          | .ex u c' => C.chainS s u t && C.impl1 c' c
          | _ => false)
    | _ => false) ||
  C.hasAx (.dom s m) || C.nd m == .top

/-- `s(x,y) → m(x)` in every model of the source. -/
def roleOnly (s m : Nat) : Bool :=
  (match C.nd m with
    | .ex t c => C.nd c == .top && C.rs s t
    | _ => false) ||
  C.hasAx (.dom s m) || C.nd m == .top

/-- Every reading of `b` is contained in some reading of `a`. -/
def readImpl (b a : Nat) : Bool :=
  (C.crd b).all fun n => (C.crd a).contains n || (C.crd a).any fun m => C.impl1 n m

/-- A body concept atom on the term `t` whose readings all imply node `c`. -/
def bodyHas (B : List FLit) (t : FTerm) (c : Nat) : Bool :=
  B.any fun l => match l with
    | .P (.concept b t') => t' == t && (C.crd b).all fun n => C.impl1 n c
    | _ => false

/-- The head `C a t` follows from the body `B`. -/
def headC (B : List FLit) (a : Nat) (t : FTerm) : Bool :=
  (C.crd a).any (fun m => C.nd m == .top) ||
  (B.any fun l => match l with
    | .P (.concept b t') => t' == t && C.readImpl b a
    | _ => false) ||
  (match C.crd a with
    | [m] => match C.nd m with
      | .and cs => cs.all fun c => C.nd c == .top || C.bodyHas B t c
      | _ => false
    | _ => false) ||
  (B.any fun l => match l with
    | .P (.role s t1 t2) =>
        t1 == t && t2 != t &&
        ((C.crd a).any (fun m => C.roleOnly s m) ||
          B.any fun l' => match l' with
            | .P (.concept b t') =>
                t' == t2 && (C.crd b).all fun n => (C.crd a).any fun m => C.backOK s n m
            | _ => false)
    | _ => false) ||
  (match t with
    | .app f (.var 0) =>
        let w := C.frd f
        (match C.nd w with
          | .ex _ c =>
              (C.crd a).any (fun m => C.impl1 c m) &&
              B.any fun l => match l with
                | .P (.concept b (.var 0)) => C.crd b == [w]
                | _ => false
          | _ => false)
    | _ => false)

/-- The head `R s t1 t2` follows from the body `B`. -/
def headR (B : List FLit) (s : Nat) (t1 t2 : FTerm) : Bool :=
  (B.any fun l => match l with
    | .P (.role r u1 u2) => u1 == t1 && u2 == t2 && C.rs r s
    | _ => false) ||
  (match t1, t2 with
    | .var 0, .app f (.var 0) =>
        let w := C.frd f
        (match C.nd w with
          | .ex r _ =>
              C.rs r s && B.any fun l => match l with
                | .P (.concept b (.var 0)) => C.crd b == [w]
                | _ => false
          | _ => false)
    | _, _ => false) ||
  (B.isEmpty && t1 == v0 && t2 == v0 && C.hasAx (.refl s))

/-- The empty head: the body is contradictory. -/
def headBot (B : List FLit) : Bool :=
  (B.any fun l => match l with
    | .P (.concept b _) => (C.crd b).all fun n => C.botOK n
    | _ => false) ||
  (B.any fun l => match l with
    | .P (.concept b t) => B.any fun l' => match l' with
      | .P (.concept b' t') => t' == t && (C.crd b).all fun n => (C.crd b').all fun n' => C.disjF n n'
      | _ => false
    | _ => false)

/-- A term of a two-variable clause. -/
def goodT : FTerm → Bool
  | .var 0 => true
  | .var 1 => true
  | .app _ (.var 0) => true
  | _ => false

def goodL : FLit → Bool
  | .P (.concept _ t) => goodT t
  | .P (.role _ s t) => goodT s && goodT t
  | _ => false

/-- The clause holds in every model of the source under the readings. -/
def sndOK (c : FCL) : Bool :=
  (c.body.all goodL && c.head.all goodL &&
    match c.head with
    | [] => C.headBot c.body
    | [.P (.concept a t)] => C.headC c.body a t
    | [.P (.role s t1 t2)] => C.headR c.body s t1 t2
    | _ => false) ||
  (match c with
    | ⟨[.P (.role r (.var 0) (.var 1)), .P (.role t (.var 1) (.var 2))],
        [.P (.role s (.var 0) (.var 2))]⟩ => C.chainF r t s
    | _ => false)

/-! ### Completeness: consequences of the clauses -/

/-- `a ⊑ b` by equality or a clause `[C a v0] → [C b v0]`. -/
def eps (a b : Nat) : Bool := a == b || C.findCl ⟨[cA a v0], [cA b v0]⟩

/-- A path of such clauses, of length at most `fuel`, through KM's own
concepts (the restriction to them is a search heuristic only). -/
def epsR : Nat → Nat → Nat → Bool
  | 0, a, b => C.eps a b
  | fuel + 1, a, b =>
      C.eps a b ||
      ((C.bodyIdx a).any fun i => match (C.cl[i]? : Option FCL) with
        | some (Clause.mk [.P (.concept a' (.var 0))] [.P (.concept c (.var 0))]) =>
            a' == a && C.aux c && epsR fuel c b
        | _ => false)

/-- `s(x,y) ∧ b(y) → a(x)` (`b = none`: no filler atom) is a clause. -/
def backC (b : Option Nat) (s a : Nat) : Bool :=
  match b with
  | none => C.findCl ⟨[rA s v0 v1], [cA a v0]⟩
  | some b => C.findCl ⟨[cA b v0, rA s v1 v0], [cA a v1]⟩ ||
      C.findCl ⟨[rA s v0 v1, cA b v1], [cA a v0]⟩

/-- `s(x,y) ∧ b(y) → a(x)` in every model of the clauses (through role
inclusion clauses, at most `fuel` of them). -/
def baseOK : Nat → Nat → Option Nat → Nat → Bool
  | 0, s, b, a => C.backC b s a
  | fuel + 1, s, b, a =>
      C.backC b s a ||
      (C.supIdx s).any fun u =>
        C.findCl ⟨[rA s v0 v1], [rA u v0 v1]⟩ && baseOK fuel u b a

def inTab (e : Nat × Option Nat × Nat) : Bool :=
  match C.tabIdx e with
  | some i => C.tab[i]? == some e
  | none => false

/-- `b` reaches `b'` (the filler conditions). -/
def epsIn (b b' : Option Nat) : Bool :=
  match b, b' with
  | _, none => true
  | some b, some b' => C.epsR 4 b b'
  | none, some _ => false

/-- Candidate filler concepts reachable from `b` (search only). -/
def fwd (b : Option Nat) : List (Option Nat) :=
  match b with
  | none => [none]
  | some b => some b :: none :: (C.fwdC b).map some

/-- Candidate table entries for role `s` and filler `b` (search only). -/
def cands (s : Nat) (b : Option Nat) : List Nat :=
  (C.fwd b).flatMap fun b' => C.tabBy (s, b')

/-- `∀ x y, Cl s x y → b(y) → a(x)` follows from the table. -/
def der (s : Nat) (b : Option Nat) (a : Nat) : Bool :=
  (C.cands s b).any fun i => match C.tab[i]? with
    | some (s', b', a') => s' == s && C.epsIn b b' && C.epsR 4 a' a
    | none => false

/-- The obligations of table entry `(s, b, a)` for one role axiom. -/
def entryAx (s : Nat) (b : Option Nat) (a : Nat) : SAx → Bool
  | .rsub r s' => s' != s || C.der r b a
  | .chain r1 r2 s' => s' != s ||
      (C.cands r2 b).any fun i => match C.tab[i]? with
        | some (_, _, m) => C.der r2 b m && C.der r1 (some m) a
        | none => false
  | .trans s' => s' != s ||
      (C.cands s b).any fun i => match C.tab[i]? with
        | some (_, _, m) => C.der s b m && C.der s (some m) a
        | none => false
  | .refl s' => s' != s || (match b with | some b => C.epsR 4 b a | none => false)
  | .sym s' => s' != s
  | _ => true

def entryOK (e : Nat × Option Nat × Nat) : Bool :=
  C.baseOK 4 e.1 e.2.1 e.2.2 && C.rax.all (C.entryAx e.1 e.2.1 e.2.2)

/-- Concept ids that may stand for node `n`. -/
def candsOf (n : Nat) : List Nat :=
  match C.nd n with
  | .cls i => [i]
  | _ => C.inv n

/-- `∀ x, J.ext n x → M.conc b x`, for the interpretation `J` read off a
model `M` of the clauses. -/
def lowerTo (n b : Nat) : Bool :=
  match C.nd n with
  | .cls i => C.eps i b
  | .top => C.findCl ⟨[], [cA b v0]⟩ ||
      (C.inv n).any (fun q => C.eps q b && C.findCl ⟨[], [cA q v0]⟩)
  | .bot => true
  | .and cs =>
      cs.any (fun c => decide (c < n) && C.nd c == .bot) ||
      (C.headIdx b).any (fun j => match (C.cl[j]? : Option FCL) with
        | some (Clause.mk body [.P (.concept b' (.var 0))]) =>
            b' == b && body.all fun l => match l with
              | .P (.concept e (.var 0)) => cs.any fun c => if _h : c < n then lowerTo c e else false
              | _ => false
        | _ => false) ||
      (C.inv n).any (fun q => C.eps q b &&
        (C.headIdx q).any (fun j => match (C.cl[j]? : Option FCL) with
        | some (Clause.mk body [.P (.concept b' (.var 0))]) =>
            b' == q && body.all fun l => match l with
              | .P (.concept e (.var 0)) => cs.any fun c => if _h : c < n then lowerTo c e else false
              | _ => false
        | _ => false))
  | .ex t c =>
      if _h : c < n then
        (C.nd c == .top && C.der t none b) || C.nd c == .bot ||
          (C.candsOf c).any fun b' => lowerTo c b' && C.der t (some b') b
      else false
termination_by n
decreasing_by all_goals simp_all

/-- `∀ x, M.conc a x → J.ext m x`. -/
def upperFrom (a m : Nat) : Bool :=
  match C.nd m with
  | .cls i => C.eps a i
  | .top => true
  | .bot => C.findCl ⟨[cA a v0], []⟩
  | .and cs => cs.all fun c => if _h : c < m then
      (C.nd c == .top || upperFrom a c ||
        (C.candsOf c).any fun u => C.eps a u && upperFrom u c) else false
  | .ex t c =>
      if _h : c < m then
      (C.bodyIdx a).any fun i => match (C.cl[i]? : Option FCL) with
        | some (Clause.mk [.P (.concept a' (.var 0))] [.P (.role r (.var 0) (.app f (.var 0)))]) =>
            a' == a && C.rs r t &&
            (C.nd c == .top ||
              (C.bodyIdx a).any fun j => match (C.cl[j]? : Option FCL) with
                | some (Clause.mk [.P (.concept a'' (.var 0))] [.P (.concept u (.app f' (.var 0)))]) =>
                    a'' == a && f' == f && upperFrom u c
                | _ => false)
        | _ => false
      else false
termination_by m
decreasing_by all_goals simp_all

/-- Upper reading through a definer alias. -/
def upperVia (a m : Nat) : Bool :=
  C.upperFrom a m || (C.candsOf m).any fun q => C.eps a q && C.upperFrom q m

/-- `∀ x, J.ext n x → J.ext m x`. -/
def subOK (n m : Nat) : Bool :=
  n == m || C.nd m == .top || C.nd n == .bot ||
  (C.candsOf m).any (fun b => C.upperFrom b m && C.lowerTo n b) ||
  (match C.nd m with
    | .and ms => ms.all fun m' => if _h : m' < m then subOK n m' else false
    | _ => false)
termination_by m
decreasing_by all_goals simp_all

def disjOK (n m : Nat) : Bool :=
  C.nd n == .bot || C.nd m == .bot ||
  ([Node.and [n, m], Node.and [m, n]].any fun e => match C.nodeIdx e with
    | some k => C.nd k == e && (C.candsOf k).any fun q => C.lowerTo k q &&
        match C.nodeIdx .bot with
        | some z => C.nd z == .bot && C.upperVia q z
        | none => false
    | none => false) ||
  (C.candsOf n).any fun a => C.lowerTo n a && (C.candsOf m).any fun b =>
    C.lowerTo m b && (C.findCl ⟨[cA a v0, cA b v0], []⟩ || C.findCl ⟨[cA b v0, cA a v0], []⟩)

/-- The source axiom holds in `J`. -/
def axOK : SAx → Bool
  | .sub n m => C.subOK n m
  | .equiv n m => C.subOK n m && C.subOK m n
  | .disj n m => C.disjOK n m
  | .dom r c => C.nd c == .top || (C.candsOf c).any fun a => C.upperVia a c && C.der r none a
  | _ => true

end Ctx

/-! ## Well-formedness -/

def nodeWF (nn : Nat) (n : Nat) : Node → Bool
  | .cls i => decide (i < nn)
  | .top | .bot => true
  | .and cs => cs.all fun c => decide (c < n)
  | .ex r c => decide (r < nn) && decide (c < n)

def axWF (nn : Nat) : SAx → Bool
  | .rsub r s => decide (r < nn) && decide (s < nn)
  | .chain r1 r2 s => decide (r1 < nn) && decide (r2 < nn) && decide (s < nn)
  | .trans r | .refl r | .sym r => decide (r < nn)
  | .dom r _ => decide (r < nn)
  | _ => true

/-! ## Building the context -/

def isRoleAx : SAx → Bool
  | .rsub .. | .chain .. | .trans _ | .refl _ | .sym _ => true
  | _ => false

/-- KM's own concepts reachable from `b` by at most three unary clauses. -/
def fwdOf (cl : Array FCL) (bodyIdx : Std.HashMap Nat (List Nat)) (aux : Array Bool) (b : Nat) :
    List Nat :=
  let step (xs : List Nat) : List Nat := xs.flatMap fun x => (bodyIdx.getD x []).filterMap fun i =>
    match (cl[i]? : Option FCL) with
    | some (Clause.mk [.P (.concept _ (.var 0))] [.P (.concept c (.var 0))]) =>
        if aux.getD c false then some c else none
    | _ => none
  let one := step [b]
  let two := step one
  one ++ two ++ step two

/-- The super-roles reachable from `todo` (search only). -/
def closeUp (up : Std.HashMap Nat (List Nat)) : List Nat → List Nat → Nat → List Nat
  | _, seen, 0 => seen
  | [], seen, _ => seen
  | x :: todo, seen, fuel + 1 =>
      let next := (up.getD x []).filter fun y => !seen.contains y
      closeUp up (next ++ todo) (next ++ seen) fuel

def push {α : Type} [BEq α] [Hashable α] (m : Std.HashMap α (List Nat)) (k : α) (i : Nat) :
    Std.HashMap α (List Nat) :=
  m.insert k (i :: m.getD k [])

def mkCtx (d : Dump) : Ctx :=
  let cl : Array FCL := (Array.range d.cls.size).map (readKA d.atoms d.cls)
  let (clIdx, bodyIdx, headIdx, supIdx) := cl.foldl (init := ((∅ : Std.HashMap FCL Nat),
      (∅ : Std.HashMap Nat (List Nat)), (∅ : Std.HashMap Nat (List Nat)),
      (∅ : Std.HashMap Nat (List Nat)), 0)) (fun (ci, bi, hi, si, i) c =>
    let ci := ci.insert c i
    let bi := match c.body with
      | [.P (.concept a (.var 0))] => push bi a i
      | _ => bi
    let hi := match c.head with
      | [.P (.concept q (.var 0))] => push hi q i
      | _ => hi
    let si := match c with
      | ⟨[.P (.role s (.var 0) (.var 1))], [.P (.role u (.var 0) (.var 1))]⟩ =>
          si.insert s (u :: si.getD s [])
      | _ => si
    (ci, bi, hi, si, i + 1)) |> fun (a, b, c, e, _) => (a, b, c, e)
  let axIdx := (d.axs.foldl (init := ((∅ : Std.HashMap SAx Nat), 0)) fun (m, i) a =>
    (m.insert a i, i + 1)).1
  let inv := (d.cr.foldl (init := ((∅ : Std.HashMap Nat (List Nat)), 0)) fun (m, k) r =>
    (match r with | [n] => push m n k | _ => m, k + 1)).1
  let aux := d.names.map isInternal
  let fwdArr := (Array.range d.names.size).map (fwdOf cl bodyIdx aux)
  let rsup := d.axs.foldl (init := (∅ : Std.HashMap Nat (List Nat))) fun m a => match a with
    | .rsub r s => m.insert r (s :: m.getD r [])
    | _ => m
  let rstar := rsup.fold (init := (∅ : Std.HashMap Nat (List Nat))) fun m r _ =>
    m.insert r (closeUp rsup [r] [] 64)
  let nodeIdx := (d.nodes.foldl (init := ((∅ : Std.HashMap Node Nat), 0)) fun (m, i) e =>
    (if m.contains e then m else m.insert e i, i + 1)).1
  let names := (d.names.foldl (init := ((∅ : Std.HashMap String Nat), 0)) fun (m, i) s =>
    (m.insert s i, i + 1)).1
  { d, cl, clIdx := fun c => clIdx[c]?, axIdx := fun a => axIdx[a]?,
    bodyIdx := fun a => bodyIdx.getD a [], headIdx := fun a => headIdx.getD a [],
    inv := fun n => inv.getD n [], supIdx := fun s => supIdx.getD s [],
    rax := d.axs.toList.filter isRoleAx, tab := #[], tabIdx := fun _ => none,
    tabBy := fun _ => [], aux := fun k => aux.getD k false, nameIdx := fun s => names[s]?,
    nodeIdx := fun e => nodeIdx[e]?,
    rsup := fun r => rsup.getD r [],
    rsupStar := fun r => rstar.getD r [],
    fwdC := fun b => fwdArr.getD b [] }

/-- Install a table. -/
def withTab (C : Ctx) (tab : Array (Nat × Option Nat × Nat)) : Ctx :=
  let (ti, tb, _) := tab.foldl (init := ((∅ : Std.HashMap (Nat × Option Nat × Nat) Nat),
      (∅ : Std.HashMap (Nat × Option Nat) (List Nat)), 0)) fun (ti, tb, i) e =>
    (ti.insert e i, push tb (e.1, e.2.1) i, i + 1)
  { C with tab, tabIdx := fun e => ti[e]?, tabBy := fun k => tb.getD k [] }

/-- The candidate table (search only): every back and role-only clause, closed
under the source role inclusions (copied down to sub-roles when the clause
set has the inclusion), then pruned to its greatest self-justified part. -/
def candTab (C : Ctx) : Array (Nat × Option Nat × Nat) := Id.run do
  let mut seen : Std.HashMap (Nat × Option Nat × Nat) Unit := ∅
  let mut out : Array (Nat × Option Nat × Nat) := #[]
  for c in C.cl do
    let e? : Option (Nat × Option Nat × Nat) := match c with
      | ⟨[.P (.concept b (.var 0)), .P (.role s (.var 1) (.var 0))], [.P (.concept a (.var 1))]⟩ =>
          some (s, some b, a)
      | ⟨[.P (.role s (.var 0) (.var 1)), .P (.concept b (.var 1))], [.P (.concept a (.var 0))]⟩ =>
          some (s, some b, a)
      | ⟨[.P (.role s (.var 0) (.var 1))], [.P (.concept a (.var 0))]⟩ => some (s, none, a)
      | _ => none
    if let some e := e? then
      if !seen.contains e then
        seen := seen.insert e ()
        out := out.push e
  -- copy down the role hierarchy of the source
  let subs : List (Nat × Nat) := C.rax.filterMap fun a => match a with
    | .rsub r s => some (r, s)
    | _ => none
  let mut i := 0
  let mut fuel := 50000000
  while i < out.size && fuel > 0 do
    fuel := fuel - 1
    let (s, b, a) := out[i]!
    for (r, s') in subs do
      if s' == s then
        let e := (r, b, a)
        if !seen.contains e then
          seen := seen.insert e ()
          out := out.push e
    i := i + 1
  return out

/-- Drop entries that fail their obligations, until none does (search only).
The base condition does not depend on the table and is tested once. -/
def pruneTab (C : Ctx) (tab : Array (Nat × Option Nat × Nat)) (rounds : Nat) :
    Array (Nat × Option Nat × Nat) := Id.run do
  let mut t := tab.filter fun e => C.baseOK 4 e.1 e.2.1 e.2.2
  for _ in [0:rounds] do
    let C' := withTab C t
    let t' := t.filter fun e => C'.rax.all (C'.entryAx e.1 e.2.1 e.2.2)
    if t'.size == t.size then return t
    t := t'
  return t

/-- **The per-run check.** -/
def checkCtx (C : Ctx) : Bool :=
  let d := C.d
  let nn := d.names.size
  -- the names are pairwise distinct
  (List.range nn).all (fun i => C.nameIdx (d.names.getD i "") == some i) &&
  -- the source is well formed
  (List.range d.nodes.size).all (fun n => nodeWF nn n (d.nodes.getD n .top)) &&
  d.axs.all (axWF nn) &&
  -- soundness
  C.cl.all C.sndOK &&
  -- completeness
  C.tab.all C.entryOK &&
  d.axs.all C.axOK &&
  -- every concept of a clause is a named class or one of KM's own names
  C.cl.all (fun c => (c.body ++ c.head).all fun l => match l with
    | .P (.concept k _) => C.named k || isInternal (d.names.getD k "")
    | _ => true)

/-- The checker of one run: build the context, search the table, check. -/
def check (d : Dump) : Bool :=
  let C := mkCtx d
  checkCtx (withTab C (pruneTab C (candTab C) 12))

end ContextCalculus.ELFrontCheck
