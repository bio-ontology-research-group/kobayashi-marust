import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import ContextCalculus.OWL.Parse
import ContextCalculus.KoncludeHT.Cert.RefCert
import ContextCalculus.KoncludeHT.Cert.Decode

/-!
`km-ht-ref-cert-check SOURCE.ofn CLASSIFICATION.json [FUEL] [DEPTH]`

Positive half of a published classification (`km classify --iris full`):
inconsistency, unsatisfiable classes, published subsumptions. For every
positive claim a closed tableau tree is *produced* by the untrusted search
below and then *checked* by `ContextCalculus.KoncludeHT.Cert.checkPos`,
whose soundness theorem `checkPos_sound` says: accepted ⇒ every positive
claim of the publication is entailed by the parsed source under the OWL
direct semantics.

Nothing in this file except the call of `checkPos` (and the classification
decoder `KMHTModelCert.decodeClassification`, which fixes the claims) matters
for soundness: the search may produce any tree; a wrong tree is rejected.
-/

open Lean ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.KoncludeHT.Cert

namespace KMHTRef

/-- Structural hash of facts (the producer's duplicate test; a collision can
only make the search miss a proof, the checker re-checks every step). -/
def hObj : ObjProp → UInt64
  | .named r => mixHash 1 (hash r)
  | .inv r => mixHash 2 (hash r)
  | .top => 3
  | .bot => 4

def hInd : Individual → UInt64
  | .named a => mixHash 5 (hash a)
  | .anon a => mixHash 6 (hash a)

partial def hCE : ClassExpr → UInt64
  | .cls a => mixHash 7 (hash a)
  | .thing => 8
  | .nothing => 9
  | .and cs => cs.foldl (fun h c => mixHash h (hCE c)) 10
  | .or cs => cs.foldl (fun h c => mixHash h (hCE c)) 11
  | .not c => mixHash 12 (hCE c)
  | .some r c => mixHash 13 (mixHash (hObj r) (hCE c))
  | .all r c => mixHash 14 (mixHash (hObj r) (hCE c))
  | .oneOf is => is.foldl (fun h i => mixHash h (hInd i)) 15
  | .hasValue r i => mixHash 16 (mixHash (hObj r) (hInd i))
  | .hasSelf r => mixHash 17 (hObj r)
  | .min n r c => mixHash 18 (mixHash (hash n) (mixHash (hObj r) (hCE c)))
  | .max n r c => mixHash 19 (mixHash (hash n) (mixHash (hObj r) (hCE c)))
  | .exact n r c => mixHash 20 (mixHash (hash n) (mixHash (hObj r) (hCE c)))
  | c => mixHash 21 (hash (reprStr c))

def key : Fact → UInt64
  | .mem x c pos => mixHash 30 (mixHash (hash x) (mixHash (hCE c) (if pos then 1 else 2)))
  | .edge r x y => mixHash 31 (mixHash (hObj r) (mixHash (hash x) (hash y)))
  | .eq x y => mixHash 32 (mixHash (hash x) (hash y))
  | .neq x y => mixHash 33 (mixHash (hash x) (hash y))
  | .ind a x => mixHash 34 (mixHash (hInd a) (hash x))

/-- Memberships that combine with an edge (or an individual). -/
def univLike : ClassExpr → Bool → Bool
  | .all .., true | .some .., false | .hasSelf _, false | .oneOf _, false => true
  | _, _ => false

structure St where
  fs : Array Fact := #[]
  keys : Std.HashSet UInt64 := {}
  cur : Nat := 0
  next : Nat := 1
  byVar : Std.HashMap Nat (Array Nat) := {}
  /-- Membership facts by variable and concept hash (clash partners). -/
  byMem : Std.HashMap (Nat × UInt64) (Array Nat) := {}
  /-- Facts other than plain memberships, by variable (rule partners). -/
  byQ : Std.HashMap Nat (Array Nat) := {}
  inds : Array Nat := #[]
  oneNeg : Array Nat := #[]
  dead : Std.HashMap Nat Nat := {}
  pend : Array Nat := #[]
  parent : Std.HashMap Nat Nat := {}
  depth : Std.HashMap Nat Nat := {}

def St.push (st : St) (f : Fact) : St :=
  let i := st.fs.size
  let byVar := f.vars.eraseDups.foldl (fun m z => m.insert z ((m.getD z #[]).push i)) st.byVar
  let inds := match f with | .ind .. => st.inds.push i | _ => st.inds
  let oneNeg := match f with | .mem _ (.oneOf _) false => st.oneNeg.push i | _ => st.oneNeg
  let (byMem, byQ) := match f with
    | .mem x c pol =>
      let bm := st.byMem.insert (x, hCE c) ((st.byMem.getD (x, hCE c) #[]).push i)
      if univLike c pol then (bm, st.byQ.insert x ((st.byQ.getD x #[]).push i)) else (bm, st.byQ)
    | _ => (st.byMem, f.vars.eraseDups.foldl (fun m z => m.insert z ((m.getD z #[]).push i)) st.byQ)
  { st with fs := st.fs.push f, keys := st.keys.insert (key f), byVar, inds, oneNeg, byMem, byQ }

def St.addAll (st : St) (n : List Fact) : St := n.foldl St.push st
def St.isNew (st : St) (n : List Fact) : Bool := n.any fun f => !st.keys.contains (key f)
def St.has (st : St) (f : Fact) : Bool := st.keys.contains (key f)
def St.live (st : St) (z : Nat) : Bool := !st.dead.contains z
def St.fact (st : St) (i : Nat) : Fact := st.fs[i]!

structure Cfg where
  O : Ontology
  C : Ctx := Ctx.of O
  tbox : Array ClassExpr
  axs : Array Axiom
  maxDepth : Nat
  /-- Indexed partners (untrusted search heuristic; off: every fact sharing a variable). -/
  idx : Bool := true
  /-- Search without the ABox (heuristic for consistent inputs without nominals). -/
  noAbox : Bool := false
  /-- Positions of the RBox and negative assertions in `axs`. -/
  rbx : Array Nat := #[]

abbrev M := StateM Nat

def mkChain (steps : Array Step) (last : Proof) : Proof :=
  steps.foldr (fun s p => .node s [p]) last

inductive Sat1 where
  | closed (acc : Array Step) (s : Step)
  | done (acc : Array Step) (st : St)

instance : Inhabited Sat1 := ⟨.closed #[] default⟩
instance : Inhabited St := ⟨{}⟩

/-- Edges `r x y` at live successors. -/
def succs (st : St) (r : ObjProp) (x : Nat) : List Nat :=
  ((st.byVar.getD x #[]).toList.filterMap fun j => match st.fact j with
    | .edge r' x' y => if r' == r && x' == x && st.live y then some y else none
    | _ => none).eraseDups

partial def possiblyTrue (st : St) (x : Nat) : ClassExpr → Nat → Bool
  | _, 0 => true
  | .cls a, _ => st.has (.mem x (.cls a) true)
  | .nothing, _ => false
  | .and cs, d => cs.all (possiblyTrue st x · d)
  | .or cs, d => cs.any (possiblyTrue st x · d)
  | .some r c, d => (succs st r x).any fun y => possiblyTrue st y c (d - 1)
  | .min n r c, d => n == 0 || (succs st r x).any fun y => possiblyTrue st y c (d - 1)
  | .hasValue r _, _ => !(succs st r x).isEmpty
  | _, _ => true

def holdsT (st : St) (x : Nat) (c : ClassExpr) : Bool :=
  st.has (.mem x c true) || match c with
    | .not c' => st.has (.mem x c' false) || !possiblyTrue st x c' 3
    | _ => false

def refutedT (st : St) (x : Nat) (c : ClassExpr) : Bool :=
  st.has (.mem x c false) || match c with
    | .not c' => st.has (.mem x c' true)
    | .nothing => true
    | _ => false

def holdsF (st : St) (x : Nat) (c : ClassExpr) : Bool :=
  st.has (.mem x c false) || match c with
    | .not c' => st.has (.mem x c' true)
    | _ => false

/-- Add a deterministic step if it adds something new. -/
def det (st : St) (acc : Array Step) (s : Step) (n : List Fact) : St × Array Step :=
  if st.isNew n then (st.addAll n, acc.push s) else (st, acc)

/-- Apply one rule result. -/
def handle (st : St) (acc : Array Step) (s : Step) (r : Option (List (List Fact))) :
    Option Step ⊕ (St × Array Step) :=
  match r with
  | some [] => .inl (some s)
  | some [n] => .inr (det st acc s n)
  | _ => .inr (st, acc)

def isEdge : Fact → Bool | .edge .. => true | _ => false

/-- Process the fact at `st.cur` (deterministic rules, closing rules, and
recording branching / generating candidates). -/
def processOne (cfg : Cfg) (st0 : St) (acc0 : Array Step) : Option Step ⊕ (St × Array Step) := Id.run do
  let i := st0.cur
  let f := st0.fact i
  let mut st := { st0 with cur := i + 1 }
  let mut acc := acc0
  -- facts on a merged variable are renamed and otherwise ignored
  match f.vars.find? (st.dead.contains ·) with
  | some z =>
      let e := st.dead.getD z 0
      match handle st acc (.pair e i) (pairF (st.fact e) f) with
      | .inl s => return .inl s
      | .inr p => return .inr p
  | none => pure ()
  match f with
  | .eq x y =>
      if x == y then return .inr (st, acc)
      st := { st with dead := st.dead.insert x i }
      for j in st.byVar.getD x #[] do
        if j < i then
          match st.fact j with
          | .eq .. => pure ()
          | g =>
            match handle st acc (.pair i j) (pairF f g) with
            | .inl s => return .inl s
            | .inr p => (st, acc) := p
      return .inr (st, acc)
  | _ => pure ()
  -- one-premise rules
  match decF f with
  | some [] => return .inl (some (.dec i))
  | some [n] => (st, acc) := det st acc (.dec i) n
  | some (_ :: _ :: _) => st := { st with pend := st.pend.push i }
  | none => pure ()
  match f with
  | .mem _ (.some ..) true | .mem _ (.all ..) false | .mem _ (.min ..) true
  | .mem _ (.max ..) false | .mem _ (.max ..) true | .mem _ (.min ..) false =>
      st := { st with pend := st.pend.push i }
  | _ => pure ()
  -- two-premise rules with facts sharing a variable
  let mut partners : Array Nat := #[]
  if cfg.idx then
    match f with
    | .mem x c pol =>
      partners := st.byMem.getD (x, hCE c) #[]
      if univLike c pol then partners := partners ++ (st.byQ.getD x #[])
    | _ => for z in f.vars.eraseDups do partners := partners ++ (st.byQ.getD z #[])
  else
    for z in f.vars.eraseDups do
      partners := partners ++ (st.byVar.getD z #[])
  match f with
  | .ind .. => partners := partners ++ st.inds ++ st.oneNeg
  | .mem _ (.oneOf _) false => partners := partners ++ st.inds
  | _ => pure ()
  for j in partners do
    if j < i then
      let g := st.fact j
      if g.vars.any (st.dead.contains ·) then continue
      let bothInd := match f, g with | .ind .., .ind .. => true | _, _ => false
      if bothInd then
        match handle st acc (.pair i j) (pairF f g) with
        | .inl s => return .inl s
        | .inr p => (st, acc) := p
        continue
      match handle st acc (.pair j i) (pairF g f) with
      | .inl s => return .inl s
      | .inr p => (st, acc) := p
      match g with
      | .eq .. => continue
      | _ => pure ()
      match handle st acc (.pair i j) (pairF f g) with
      | .inl s => return .inl s
      | .inr p => (st, acc) := p
  -- RBox and negative assertions on edges
  if isEdge f then
    let edgeNb := partners.filter fun j => j < i && isEdge (st.fact j) &&
      !(st.fact j).vars.any (st.dead.contains ·)
    for k in (if cfg.idx then cfg.rbx else (Array.range cfg.axs.size)) do
      let a := cfg.axs[k]!
      let mut tries : Array (List Nat) := #[]
      match a with
      | .equivalentObjectProperties _ | .inverseObjectProperties .. | .symmetric _ =>
          tries := #[[i]]
      | .subObjectPropertyOf ch _ =>
          if ch.length == 1 then tries := #[[i]]
          else if ch.length == 2 then tries := edgeNb.flatMap fun j => #[[i, j], [j, i]]
      | .transitive _ | .disjointObjectProperties _ | .asymmetric _ =>
          tries := edgeNb.flatMap fun j => #[[i, j], [j, i]]
      | .negativeObjectPropertyAssertion _ _ _ =>
          tries := st.inds.flatMap fun ja => st.inds.map fun jb => [ja, jb, i]
      | _ => pure ()
      for t in tries do
        match handle st acc (.ax k t) (axF a (t.map st.fact)) with
        | .inl s => return .inl s
        | .inr p => (st, acc) := p
  return .inr (st, acc)

partial def saturate (cfg : Cfg) (st : St) (acc : Array Step) : M Sat1 := do
  if st.cur ≥ st.fs.size then return .done acc st
  let fuel ← get
  if fuel == 0 then return .done acc st
  set (fuel - 1)
  match processOne cfg st acc with
  | .inl (some s) => return .closed acc s
  | .inl none => return .done acc st
  | .inr (st', acc') => saturate cfg st' acc'

/-- Internalised TBox at a new variable. -/
def gciAll (cfg : Cfg) (st : St) (acc : Array Step) (x : Nat) : St × Array Step := Id.run do
  let mut st := st
  let mut acc := acc
  for k in [0:cfg.tbox.size] do
    (st, acc) := det st acc (.gci k x) [.mem x cfg.tbox[k]! true]
  return (st, acc)

def labelKey (st : St) (x : Nat) : List UInt64 :=
  ((st.byVar.getD x #[]).toList.filterMap fun j => match st.fact j with
    | f@(.mem x' _ _) => if x' == x then some (key (f.rename fun _ => 0)) else none
    | _ => none).eraseDups.mergeSort (· ≤ ·)

/-- Pairwise-blocking heuristic for the search (no soundness role). -/
def blocked (st : St) (x : Nat) : Bool := Id.run do
  let some px := st.parent.get? x | return false
  let lx := labelKey st x
  let lpx := labelKey st px
  let mut a := px
  for _ in [0:64] do
    match st.parent.get? a with
    | none => return false
    | some pa =>
      if labelKey st a == lx && labelKey st pa == lpx then return true
      a := pa
  return false

inductive Cand where
  | branch (s : Step) (score : Nat)
  | gen (i x : Nat)

def candOf (st : St) (i : Nat) : Option Cand := Id.run do
  let f := st.fact i
  if f.vars.any (st.dead.contains ·) then return none
  match f with
  | .mem x (.or cs) true =>
      if cs.any (holdsT st x) then return none
      return some (.branch (.dec i) (cs.filter (!refutedT st x ·)).length)
  | .mem x (.and cs) false =>
      if cs.any (holdsF st x) then return none
      return some (.branch (.dec i) (cs.filter (fun c => !st.has (.mem x c true))).length)
  | .mem x (.oneOf as) true =>
      if as.any (fun a => st.has (.ind a x)) then return none
      return some (.branch (.dec i) as.length)
  | .mem x (.exact n r c) false =>
      if st.has (.mem x (.min n r c) false) || st.has (.mem x (.max n r c) false) then return none
      return some (.branch (.dec i) 2)
  | .mem x (.some r c) true =>
      if (succs st r x).any (fun y => st.has (.mem y c true)) then return none
      return some (.gen i x)
  | .mem x (.all r c) false =>
      if (succs st r x).any (fun y => st.has (.mem y c false)) then return none
      return some (.gen i x)
  | .mem x (.min n r c) true =>
      if ((succs st r x).filter (fun y => st.has (.mem y c true))).length ≥ n then return none
      return some (.gen i x)
  | .mem x (.max n r c) false =>
      if ((succs st r x).filter (fun y => st.has (.mem y c true))).length ≥ n + 1 then return none
      return some (.gen i x)
  | .mem x (.max n r c) true =>
      let ys := succs st r x
      for y in ys do
        if !(st.has (.mem y c true) || st.has (.mem y c false)) then
          return some (.branch (.cut y c) (if c matches .thing then 1 else 2))
      let ts := (ys.filter fun y => st.has (.mem y c true)).mergeSort (· ≥ ·)
      if ts.length > n then
        let ts := ts.take (n + 1)
        return some (.branch (.merge i ts) (pairs ts).length)
      return none
  | .mem x (.min n r c) false =>
      if n == 0 then return none
      let ys := succs st r x
      for y in ys do
        if !(st.has (.mem y c true) || st.has (.mem y c false)) then
          return some (.branch (.cut y c) 2)
      let ts := (ys.filter fun y => st.has (.mem y c true)).mergeSort (· ≥ ·)
      if ts.length ≥ n then
        let ts := ts.take n
        return some (.branch (.merge i ts) (pairs ts).length)
      return none
  | _ => return none

def stepResult (cfg : Cfg) (st : St) (s : Step) : Option (List (List Fact)) :=
  apply cfg.C st.fs.toList s

mutual
partial def search (cfg : Cfg) (st : St) : M (Option Proof) := do
  match ← saturate cfg st #[] with
  | .closed acc s => return some (mkChain acc (.node s []))
  | .done acc st =>
    if (← get) == 0 then return none
    match ← choose cfg st with
    | none => return none
    | some p => return some (mkChain acc p)
partial def branchOn (cfg : Cfg) (st : St) (s : Step) : M (Option Proof) := do
  match stepResult cfg st s with
  | none => return none
  | some news =>
      let mut kids : Array Proof := #[]
      for n in news do
        match ← search cfg (st.addAll n) with
        | none => return none
        | some p => kids := kids.push p
      return some (.node s kids.toList)
partial def choose (cfg : Cfg) (st : St) : M (Option Proof) := do
  -- best branching candidate (fewest open alternatives), else a generating one
  let mut best : Option (Step × Nat) := none
  let mut genC : Option (Nat × Nat) := none
  for i in st.pend do
    match candOf st i with
    | some (.branch s sc) =>
        match best with
        | some (_, b) => if sc < b then best := some (s, sc)
        | none => best := some (s, sc)
    | some (.gen i x) =>
        if genC.isNone && (st.depth.getD x 0) < cfg.maxDepth && !blocked st x then
          genC := some (i, x)
    | none => pure ()
  let bestAll := best
  -- effectively deterministic branchings first, then generating rules, then the rest
  let pick := match best, genC with
    | some (s, sc), some _ => if sc ≤ 1 then some (s, sc) else none
    | b, _ => b
  match pick with
  | some (s, _) => branchOn cfg st s
  | none =>
    match genC with
    | none =>
        -- no generating rule left: take the best remaining branching
        match bestAll with
        | none => return none
        | some (s, _) => branchOn cfg st s
    | some (i, x) =>
        let y := st.next
        match stepResult cfg st (.gen i y) with
        | some [n] =>
            let cnt := match st.fact i with
              | .mem _ (.min k _ _) true => k
              | .mem _ (.max k _ _) false => k + 1
              | _ => 1
            let mut st := { st.addAll n with next := y + cnt }
            let mut acc : Array Step := #[]
            for z in [y:y + cnt] do
              st := { st with parent := st.parent.insert z x,
                              depth := st.depth.insert z (st.depth.getD x 0 + 1) }
              (st, acc) := gciAll cfg st acc z
            match ← search cfg st with
            | none => return none
            | some p => return some (.node (.gen i y) [mkChain acc p])
        | _ => return none
end

/-- Root state: the goal facts, one variable per individual, ABox, TBox. -/
def root (cfg : Cfg) (goal : List Fact) : St × Array Step := Id.run do
  let mut st : St := ({} : St).addAll goal
  let mut acc : Array Step := #[]
  let names := if cfg.noAbox then [] else (cfg.O.namedIndividuals.eraseDups.map Individual.named)
  let mut idx : Std.HashMap String Nat := {}
  for a in names do
    let x := st.next
    match a with
    | .named iri => idx := idx.insert iri st.fs.size
    | _ => pure ()
    acc := acc.push (.name a x)
    st := { st.push (.ind a x) with next := x + 1 }
  for x in [0:st.next] do
    (st, acc) := gciAll cfg st acc x
  let ix := fun (a : Individual) => match a with
    | .named iri => idx.get? iri
    | _ => none
  for k in [0:cfg.axs.size] do
    let a := cfg.axs[k]!
    let tries : List (List Nat) := match a with
      | .classAssertion _ b => (ix b).toList.map ([·])
      | .objectPropertyAssertion _ b c => match ix b, ix c with
          | some i, some j => [[i, j]]
          | _, _ => []
      | .sameIndividual as | .differentIndividuals as =>
          (pairs as).filterMap fun (b, c) => match ix b, ix c with
            | some i, some j => some [i, j]
            | _, _ => none
      | _ => []
    for t in tries do
      match axF a (t.map st.fact) with
      | some [n] => (st, acc) := det st acc (.ax k t) n
      | _ => pure ()
  return (st, acc)

partial def proofSize : Proof → Nat
  | .node _ kids => 1 + (kids.map proofSize).foldl (· + ·) 0

def prove (cfg : Cfg) (goal : List Fact) (fuel : Nat) : Option Proof :=
  let (st, acc) := root cfg goal
  let (r, _) := (search cfg st).run fuel
  r.map (mkChain acc)

/-- Split plan for the published pairs (untrusted): `(a, b)` goes through
`m`, a published superclass of `a` with fewer superclasses than `a` that has
`b` strictly above it (not equivalent to `b`; the one with most
superclasses), so `rank x - rank y` falls on every split and no split
cycles; pairs without such an `m` are proved directly. Returns the direct pairs and the split table. -/
partial def plan (supers : Std.HashMap String (List String)) :
    List (String × String) × Std.HashMap (String × String) String := Id.run do
  let rank := fun (x : String) => ((supers.get? x).getD []).length
  let above := fun (x y : String) => ((supers.get? x).getD []).contains y
  let mut direct : Std.HashSet (String × String) := {}
  let mut via : Std.HashMap (String × String) String := {}
  let mut todo : List (String × String) :=
    supers.toList.flatMap fun (a, bs) => bs.map (a, ·)
  let mut seen : Std.HashSet (String × String) := {}
  while true do
    match todo with
    | [] => break
    | (a, b) :: rest =>
      todo := rest
      if seen.contains (a, b) then continue
      seen := seen.insert (a, b)
      let cands := ((supers.get? a).getD []).filter fun m =>
        m != a && m != b && rank m < rank a && above m b && !(above b m)
      match cands.foldl (fun (acc : Option String) m => match acc with
          | some m' => if rank m > rank m' then some m else some m'
          | none => some m) none with
      | some m =>
        via := via.insert (a, b) m
        todo := (a, m) :: (m, b) :: todo
      | none => direct := direct.insert (a, b)
  return (direct.toList, via)

end KMHTRef

open KMHTRef in
def main (args : List String) : IO UInt32 := do
  match args with
  | source :: classification :: rest =>
    let fuel := ((rest.head?).bind String.toNat?).getD 200000
    let depth := (((rest.drop 1).head?).bind String.toNat?).getD 8
    let splitOn := (rest.drop 2).head? != some "nosplit"
    let text ← IO.FS.readFile source
    let cl ← IO.FS.readFile classification
    match (do
        let O ← ContextCalculus.OWL.parse text
        let p ← KMHTModelCert.decodeClassification O (← Json.parse cl)
        pure (O, p) : Except String _) with
    | .error e => IO.eprintln s!"refutation certificate declined: {e}"; return 3
    | .ok (O, p) =>
      let axs := O.axioms.toArray
      let rbx := (Array.range axs.size).filter fun k => match axs[k]! with
        | .equivalentObjectProperties _ | .inverseObjectProperties .. | .symmetric _
        | .subObjectPropertyOf .. | .transitive _ | .disjointObjectProperties _ | .asymmetric _
        | .negativeObjectPropertyAssertion .. => true
        | _ => false
      let C := Ctx.of O
      let cfg : Cfg := { O, C, tbox := C.tb, axs, maxDepth := depth, rbx }
      -- untrusted: indexed search first, the unindexed search when it finds nothing
      -- untrusted: without nominals the ABox of a consistent input cannot
      -- matter for a class claim, so search without it first
      let tryNoAbox := p.consistent && !(text.contains "ObjectOneOf" || text.contains "ObjectHasValue")
        && !O.namedIndividuals.isEmpty
      let prove := fun (cfg : Cfg) (g : List Fact) (fuel : Nat) =>
        let r1 := if tryNoAbox then prove { cfg with noAbox := true } g fuel else none
        match r1 with
        | some pr => some pr
        | none =>
          match prove cfg g fuel with
          | some pr => some pr
          | none => prove { cfg with idx := false } g fuel
      let mut incons : Option Proof := none
      let mut unsat : Std.HashMap String Proof := {}
      let mut sub : Std.HashMap (String × String) Proof := {}
      let mut missing : Array String := #[]
      let mut nclaims := 0
      if !p.consistent then
        nclaims := 1
        incons := prove cfg [] fuel
        if incons.isNone then missing := missing.push "inconsistency"
      let mut supersOf : Std.HashMap String (List String) := {}
      if p.consistent then
        for row in p.rows do
          match row.supers with
          | none =>
              nclaims := nclaims + 1
              match prove cfg (unsatGoal row.iri) fuel with
              | some pr => unsat := unsat.insert row.iri pr
              | none => missing := missing.push s!"unsat {row.iri}"
          | some supers =>
              nclaims := nclaims + supers.length
              supersOf := supersOf.insert row.iri supers
      let (direct, via) := if splitOn then plan supersOf else
        (supersOf.toList.flatMap (fun (a, bs) => bs.map (a, ·)), {})
      -- independent goals in parallel (KM_REF_THREADS, default 6)
      let nth := (((← IO.getEnv "KM_REF_THREADS").bind String.toNat?).getD 6).max 1
      let darr := direct.toArray
      let chunk := (darr.size + nth - 1) / nth
      let tasks := (List.range nth).map fun t =>
        Task.spawn fun _ => (darr.extract (t * chunk) ((t + 1) * chunk)).toList.map fun (a, b) =>
          ((a, b), prove cfg (subGoal a b) fuel)
      for tk in tasks do
        for ((a, b), r) in tk.get do
          match r with
          | some pr => sub := sub.insert (a, b) pr
          | none => missing := missing.push s!"sub {a} {b}"
      let cert : PosCert := { incons, unsat := (unsat.get? ·), sub := fun a b => sub.get? (a, b),
                              via := fun a b => via.get? (a, b),
                              direct := direct.filter (sub.contains ·) }
      let ok := checkPosC C cert p
      let steps := (incons.map proofSize).getD 0 + (unsat.toList.map (proofSize ·.2)).foldl (· + ·) 0 +
        (sub.toList.map (proofSize ·.2)).foldl (· + ·) 0
      if ok then
        IO.println s!"refutation certificate accepted ({nclaims} positive claims, {direct.length} proved directly, {steps} steps)"
        return 0
      else
        IO.eprintln s!"refutation certificate rejected ({nclaims} positive claims, {missing.size} without a proof)"
        for m in missing.toList.take 20 do IO.eprintln s!"  no proof: {m}"
        return 1
  | _ =>
    IO.eprintln "usage: km-ht-ref-cert-check SOURCE.ofn CLASSIFICATION.json [FUEL] [DEPTH] [nosplit]"
    return 2
