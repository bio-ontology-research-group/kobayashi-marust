import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import ContextCalculus.OWL.Parse
import ContextCalculus.KoncludeHT.Cert.ModelCert
import ContextCalculus.KoncludeHT.Cert.Decode
import ContextCalculus.KoncludeHT.Cert.NegFast

/-!
`km-ht-model-cert-check SOURCE.ofn EXPORT.jsonl CLASSIFICATION.json [EXPORT.jsonl ...]`

Further export files (for example the per-fixpoint files that
`KM_HT_CERT_DIR` makes the port write) add models.

Reads the source ontology with the Lean OWL parser, the model export of the
Konclude port (`km classify --export-model`, format `km-model-v1`: the
primary model from `element`/`edge`/`same` lines, the auxiliary base model
from `aux_*` lines) and the published classification (`km classify --iris
full` JSON: `consistent`, `unsatisfiable`, `subsumptions` with `sub`/`sup`
lists, see `decodeClassification`). Accepts exactly when
`ContextCalculus.KoncludeHT.Cert.checkNeg` holds, whose soundness theorem
`checkNeg_sound` says: the ontology is consistent, every class published as
satisfiable is satisfiable, and no inclusion between source class names
outside the published taxonomy is entailed.

The decoders below are not trusted for the meaning of the result: any table
they build is an interpretation that is checked against every source axiom.
The classification decoder *is* part of what is checked: it fixes which
claims the theorem is about, so it reads the output fields literally.
-/

open Lean ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.KoncludeHT.Cert

namespace KMHTModelCert

structure Raw where
  index : Std.HashMap String Nat := {}
  cls : Std.HashSet (String × Nat) := {}
  role : Std.HashSet (String × Nat × Nat) := {}
  ind : Std.HashMap String Nat := {}
  pendingEdges : Array (String × String × String) := #[]
  pendingInds : Array (String × String) := #[]

/-- Prefix declarations `Prefix(p:=<iri>)` of the source text. -/
def prefixes (text : String) : List (String × String) :=
  (text.splitOn "Prefix(").drop 1 |>.filterMap fun chunk =>
    match chunk.splitOn ":=<" with
    | p :: rest :: _ => some (p.trimAscii.toString, (rest.splitOn ">").headD "")
    | _ => none

/-- Expand an abbreviated name of the export to a full IRI. -/
def expand (pfx : List (String × String)) (s : String) : String :=
  if s.startsWith "<" && s.endsWith ">" then ((s.drop 1).dropEnd 1).toString
  else if s.startsWith "_:" || s.startsWith "http://" || s.startsWith "https://" || s.startsWith "urn:" then s
  else match s.splitOn ":" with
    | p :: rest@(_ :: _) =>
      match pfx.lookup p with
      | some iri => iri ++ ":".intercalate rest
      | none => s
    | _ => s

def addLine (pfx : List (String × String)) (aux : Bool) (r : Raw) (j : Json) : Except String Raw := do
  let strArr := fun j k => do let a ← strArr j k; pure (a.map (expand pfx))
  let kind ← (← j.getObjVal? "kind").getStr?
  let pre := if aux then "aux_" else ""
  if kind == pre ++ "element" then
    let id ← (← j.getObjVal? "id").getStr?
    if r.index.contains id then throw s!"duplicate element {id}"
    let k := r.index.size
    let cs ← strArr j "classes"
    let is ← strArr j "individuals"
    pure { r with index := r.index.insert id k,
                  cls := cs.foldl (fun s c => s.insert (c, k)) r.cls,
                  pendingInds := r.pendingInds ++ is.map (·, id) }
  else if kind == pre ++ "edge" then
    let ro := expand pfx (← (← j.getObjVal? "role").getStr?)
    let f ← (← j.getObjVal? "from").getStr?
    let t ← (← j.getObjVal? "to").getStr?
    pure { r with pendingEdges := r.pendingEdges.push (ro, f, t) }
  else if kind == pre ++ "same" then
    let e ← (← j.getObjVal? "element").getStr?
    let is ← strArr j "individuals"
    pure { r with pendingInds := r.pendingInds ++ is.map (·, e) }
  else pure r

def elem (r : Raw) (id : String) : Except String Nat :=
  match r.index.get? id with
  | some k => pure k
  | none => throw s!"unknown element {id}"

/-- Build one finite structure from the lines of one model. -/
def build (pfx : List (String × String)) (aux : Bool) (lines : Array Json) :
    Except String (Option FModel) := do
  let mut r : Raw := {}
  for j in lines do
    r ← addLine pfx aux r j
  if r.index.size == 0 then return none
  for (ro, f, t) in r.pendingEdges do
    let a ← elem r f
    let b ← elem r t
    r := { r with role := r.role.insert (ro, a, b) }
  for (i, e) in r.pendingInds do
    let k ← elem r e
    match r.ind.get? i with
    | some k' => if k' != k then throw s!"individual {i} on two elements"
    | none => r := { r with ind := r.ind.insert i k }
  let n := r.index.size - 1
  let fin : Nat → Fin (n + 1) := fun k => ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let cls := r.cls
  let role := r.role
  let ind := r.ind
  let I : FiniteInterpretation (n + 1) := {
    cls := fun a x => cls.contains (a, x.val)
    role := fun ro x y => role.contains (ro, x.val, y.val)
    ind := fun i => match i with
      | .named iri => fin ((ind.get? iri).getD 0)
      | .anon l => fin ((ind.get? ("_:" ++ l)).getD 0)
  }
  return some ⟨n, I⟩

def readExport (pfx : List (String × String)) (text : String) : Except String (String × List FModel) := do
  let js ← (text.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty) |>.mapM Json.parse
  let header ← match js.find? (fun j => (j.getObjValAs? String "kind").toOption == some "model") with
    | some h => pure h
    | none => throw "no model header line"
  let status ← header.getObjValAs? String "status"
  let arr := js.toArray
  let m0 ← build pfx false arr
  let m1 ← build pfx true arr
  pure (status, m0.toList ++ m1.toList)

/-- Why a certificate was rejected (reporting only; not part of the check). -/
def diagnose (O : Ontology) (ms : List FModel) (p : Publication) : List String := Id.run do
  let mut out : List String := []
  let mut i := 0
  for M in ms do
    match O.axioms.find? (fun ax => !(supportedAxiom ax && M.2.evalAxiom ax)) with
    | some ax => out := out ++ [s!"structure {i} is not a model (dropped): fails {((toString (repr ax)).replace "\n" " ").take 300}"]
    | none => pure ()
    i := i + 1
  let ms := goodModels O ms
  if !signatureB O p then out := out ++ ["published rows do not cover the source class signature"]
  for row in p.rows do
    match row.supers with
    | none => pure ()
    | some supers =>
      if !witB ms row.iri then out := out ++ [s!"no element in satisfiable class {row.iri}"]
      else
        for b in O.classNames do
          if !(b == row.iri || supers.contains b || sepB ms row.iri b) then
            out := out ++ [s!"unseparated: {row.iri} not published below {b}"]
  return out

/-- Read one export file; a header field `"base"` names a file in the same
directory whose element and edge lines are prepended (the port writes the
lines of nominal nodes shared by many fixpoints once). Untrusted like the
other decoders: the result is only an interpretation to be checked. -/
def readWithBase (path : String) : IO String := do
  let text ← IO.FS.readFile path
  let first := ((text.splitOn "\n").find? (fun l => !l.trimAscii.isEmpty)).getD ""
  match (Json.parse first).toOption.bind (fun j => (j.getObjValAs? String "base").toOption) with
  | none => pure text
  | some b =>
    let dir := match (System.FilePath.mk path).parent with
      | some d => d
      | none => System.FilePath.mk "."
    let baseText ← IO.FS.readFile (dir / b)
    let body := (baseText.splitOn "\n").filter (fun l =>
      !l.trimAscii.isEmpty &&
      ((Json.parse l).toOption.bind (fun j => (j.getObjValAs? String "kind").toOption)) != some "model")
    pure (text ++ "\n" ++ "\n".intercalate body)

end KMHTModelCert


/-! ## Graph certificates (`km-graph-v1`): decoding and the label table (untrusted) -/

namespace KMHTGraph

open ContextCalculus.KoncludeHT ContextCalculus.KoncludeHT.Cert

structure Acc where
  cls : Array IRI := #[]
  roles : Array IRI := #[]
  inds : Array IRI := #[]

def accR (a : Acc) : ObjProp → Acc
  | .named r | .inv r => { a with roles := a.roles.push r }
  | _ => a

def accI (a : Acc) : Individual → Acc
  | .named i => { a with inds := a.inds.push i }
  | _ => a

partial def accC (a : Acc) : ClassExpr → Acc
  | .cls c => { a with cls := a.cls.push c }
  | .and cs | .or cs => cs.foldl accC a
  | .not c => accC a c
  | .some r c | .all r c | .min _ r c | .max _ r c | .exact _ r c => accC (accR a r) c
  | .oneOf is => is.foldl accI a
  | .hasValue r i => accI (accR a r) i
  | .hasSelf r => accR a r
  | _ => a

def accAx (a : Acc) : Axiom → Acc
  | .subClassOf c d => accC (accC a c) d
  | .equivalentClasses cs | .disjointClasses cs => cs.foldl accC a
  | .disjointUnion c cs => cs.foldl accC { a with cls := a.cls.push c }
  | .domain r c | .range r c => accC (accR a r) c
  | .subObjectPropertyOf rs r => accR (rs.foldl accR a) r
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.foldl accR a
  | .inverseObjectProperties r s => accR (accR a r) s
  | .transitive r | .symmetric r | .functional r | .inverseFunctional r | .reflexive r
  | .irreflexive r | .asymmetric r => accR a r
  | .declareClass c => { a with cls := a.cls.push c }
  | .declareObjectProperty r => { a with roles := a.roles.push r }
  | .declareNamedIndividual i => { a with inds := a.inds.push i }
  | .sameIndividual is | .differentIndividuals is => is.foldl accI a
  | .classAssertion c i => accI (accC a c) i
  | .objectPropertyAssertion r i j | .negativeObjectPropertyAssertion r i j => accI (accI (accR a r) i) j
  | _ => a

def dedupA (xs : Array IRI) : List IRI := Id.run do
  let mut seen : Std.HashSet IRI := {}
  let mut out : Array IRI := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

def sigOf (O : Ontology) : Sig :=
  let a := O.axioms.foldl accAx { cls := O.classNames.toArray }
  ⟨dedupA a.cls, dedupA a.roles, dedupA a.inds⟩

def xsize : XC → Nat
  | .not c | .some _ c | .all _ c | .atLeast _ _ c | .atMost _ _ c | .allw _ c => xsize c + 1
  | .and c d | .or c d => xsize c + xsize d + 1
  | _ => 1

def supTable (X : XTBox) (nRoles : Nat) : Std.HashMap Role (List Role) := Id.run do
  let mut t : Std.HashMap Role (List Role) := {}
  for n in List.range nRoles do
    for b in [false, true] do
      let r : Role := ⟨n, b⟩
      t := t.insert r (supsOf X.rias r)
  return t

/-- The closure: subconcepts, retargets over transitive sub-roles. -/
def closure (X : XTBox) (A : XABox) (sup : Role → List Role) (nCls : Nat) : Std.HashSet XC := Id.run do
  let mut set : Std.HashSet XC := {}
  let mut work : Array XC := (X.gcis.map FG.gciC ++ A.types.map (·.2) ++
    (List.range nCls).map XC.atom).toArray
  let tr := FG.transR X.trans
  while h : work.size > 0 do
    let c := work[work.size - 1]
    work := work.pop
    if set.contains c then continue
    set := set.insert c
    for d in FG.subs c do work := work.push d
    match c with
    | .all S d => for R in tr do if (sup R).contains S then work := work.push (.all R d)
    | .some S d => for R in tr do if (sup R).contains S then work := work.push (.some R d)
    | _ => pure ()
  return set

structure GRaw where
  ns : Std.HashSet QNode := {}
  order : Array QNode := #[]
  kids : Std.HashMap QNode (List QNode) := {}
  erole : Std.HashMap QNode (List Role) := {}
  adj : Std.HashMap QNode (List (QNode × Role)) := {}
  bl : Std.HashSet QNode := {}
  blocker : Std.HashMap QNode QNode := {}
  atoms : Std.HashMap QNode (Std.HashSet Nat) := {}
  selfr : Std.HashMap QNode (List Role) := {}
  ind : Std.HashMap Nat QNode := {}

def natList (j : Json) : Except String (List Nat) := do
  let a ← j.getArr?
  a.toList.mapM fun x => x.getNat?

def decode (pfx : List (String × String)) (σ : Sig) (lines : Array Json) : Except String GRaw := do
  let ci : Std.HashMap IRI Nat := σ.cls.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let ri : Std.HashMap IRI Nat := σ.roles.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let ii : Std.HashMap IRI Nat := σ.inds.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let roleO := fun (s : String) (inv : Bool) => (ri.get? (KMHTModelCert.expand pfx s)).map fun n => (⟨n, inv⟩ : Role)
  -- nodes reached over a role outside the signature (data roles): dropped with their subtrees
  let mut drop : Std.HashSet QNode := {}
  for j in lines do
    if (j.getObjValAs? String "kind").toOption == some "gnode" then
      let p ← natList (← j.getObjVal? "pos")
      let er ← (← j.getObjVal? "erole").getArr?
      for e in er do
        let a ← e.getArr?
        if h : a.size = 2 then
          if (roleO (← a[0].getStr?) false).isNone then drop := drop.insert p
  let dropped := fun (p : QNode) => p.inits.any drop.contains
  let role := fun (s : String) (inv : Bool) => match roleO s inv with
    | some r => pure r
    | none => throw s!"unknown role {s}"
  let mut g : GRaw := {}
  for j in lines do
    let pos? := (j.getObjVal? "pos").toOption.bind (fun v => (natList v).toOption)
    if pos?.any dropped then continue
    let kind := (j.getObjValAs? String "kind").toOption.getD ""
    if kind == "gnode" then
      let p ← natList (← j.getObjVal? "pos")
      g := { g with ns := g.ns.insert p, order := g.order.push p }
      if p.dropLast != [] then
        g := { g with kids := g.kids.insert p.dropLast (p :: g.kids.getD p.dropLast []) }
      let cls ← j.getObjValAs? (Array String) "cls"
      let mut atm : Std.HashSet Nat := {}
      for c in cls do
        match ci.get? (KMHTModelCert.expand pfx c) with
        | some k => atm := atm.insert k
        | none => pure ()
      g := { g with atoms := g.atoms.insert p atm }
      let inds ← j.getObjValAs? (Array String) "inds"
      for i in inds do
        match ii.get? (KMHTModelCert.expand pfx i) with
        | some k => g := { g with ind := g.ind.insert k p }
        | none => pure ()
      let er ← (← j.getObjVal? "erole").getArr?
      let mut rs : List Role := []
      for e in er do
        let a ← e.getArr?
        if h : a.size = 2 then
          rs := (← role (← a[0].getStr?) (← a[1].getBool?)) :: rs
      g := { g with erole := g.erole.insert p rs }
      let sr ← j.getObjValAs? (Array String) "selfr"
      let mut ss : List Role := []
      for s in sr do ss := (← role s false) :: ss
      g := { g with selfr := g.selfr.insert p ss }
      match j.getObjVal? "blocker" with
      | .ok .null | .error _ => pure ()
      | .ok b =>
        let bp ← natList b
        g := { g with bl := g.bl.insert p, blocker := g.blocker.insert p bp }
    else if kind == "glat" then
      let f ← natList (← j.getObjVal? "from")
      let t ← natList (← j.getObjVal? "to")
      if dropped f || dropped t then continue
      let some r := roleO (← j.getObjValAs? String "role") false | continue
      g := { g with adj := (g.adj.insert f ((t, r) :: g.adj.getD f [])) }
      g := { g with adj := (g.adj.insert t ((f, r.inverse) :: g.adj.getD t [])) }
  return g

/-- Individuals the port identified with another one (`SameIndividual`) have no
node of their own: give them the node of a partner (untrusted, checked). -/
def sameFill (O : Ontology) (σ : Sig) (g : GRaw) : GRaw := Id.run do
  let ii : Std.HashMap IRI Nat := σ.inds.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let mut g := g
  for _ in [0:3] do
    for ax in O.axioms do
      if let .sameIndividual is := ax then
        let ks := is.filterMap fun i => match i with | .named a => ii.get? a | _ => none
        match ks.find? (fun k => g.ind.contains k) with
        | some k0 =>
          let p := g.ind.getD k0 []
          for k in ks do
            if !g.ind.contains k then g := { g with ind := g.ind.insert k p }
        | none => pure ()
  return g

def mkFG (g : GRaw) (nInd : Nat) (dflt : QNode) (cid : Std.HashMap XC Nat)
    (T : Std.HashSet (Nat × QNode)) : FG where
  ns := g.ns
  kids x := g.kids.getD x []
  erole x := g.erole.getD x []
  adj x := g.adj.getD x []
  bl x := g.bl.contains x
  blocker x := g.blocker.getD x x
  nInd := nInd
  indF i := g.ind.getD i dflt
  dflt := dflt
  atm x := g.atoms.getD x {}
  tabO c x := match cid.get? c with
    | some k => T.contains (k, x)
    | none => false

/-- Build the graph certificate: the label table by evaluation, smallest concepts first. -/
def build (σ : Sig) (sup : Role → List Role) (cs : Std.HashSet XC) (g : GRaw) : Except String GC := do
  let dflt ← match g.order.toList.find? (·.length == 1) with
    | some d => pure d
    | none => throw "graph without a root"
  let cl := cs.toList
  let sl := FG.selfs cl
  let sorted := (cl.toArray.qsort fun a b => xsize a < xsize b).toList
  let cid : Std.HashMap XC Nat := sorted.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let F0 := mkFG g σ.inds.length dflt cid {}
  let unb := g.order.toList.filter fun x => !F0.blkB x
  -- one flat set of (concept id, node) pairs: a nested set per node would be
  -- copied on every insertion (it is shared with the map), quadratic per node
  let mut T : Std.HashSet (Nat × QNode) := {}
  -- atoms and written Self roles
  for x in unb do
    let atm := g.atoms.getD x {}
    let sr := g.selfr.getD x []
    for c in sorted do
      match c with
      | .atom a => if atm.contains a then T := T.insert (cid.getD c 0, x)
      | .self r => if sr.any (fun r0 => (sup r0).contains r || (sup r0.inverse).contains r) then
          T := T.insert (cid.getD c 0, x)
      | _ => pure ()
  -- Self concepts through lateral loops, to a fixpoint
  for _ in [0:3] do
    let F := mkFG g σ.inds.length dflt cid T
    for c in sorted do
      if let .self _ := c then
        for x in unb do
          if F.evalOne sup sl x c then T := T.insert (cid.getD c 0, x)
  for c in sorted do
    match c with
    | .atom _ | .self _ => pure ()
    | _ =>
      let F := mkFG g σ.inds.length dflt cid T
      let k := cid.getD c 0
      let trues := unb.filter fun x => F.evalOne sup sl x c
      for x in trues do T := T.insert (k, x)
  return ⟨mkFG g σ.inds.length dflt cid T, sup, cs, sl⟩

/-- The graph without a label table (atoms and `Self` concepts only): the
proved lazy check evaluates everything else (`NLazy.lean`). -/
def buildL (σ : Sig) (sup : Role → List Role) (sl : List Role) (g : GRaw) : Except String FG := do
  let dflt ← match g.order.toList.find? (·.length == 1) with
    | some d => pure d
    | none => throw "graph without a root"
  let selfC : List XC := sl.map XC.self
  let cid : Std.HashMap XC Nat := selfC.foldl (fun (m, k) c => (m.insert c k, k + 1)) ({}, 0) |>.1
  let F0 := mkFG g σ.inds.length dflt cid {}
  let unb := g.order.toList.filter fun x => !F0.blkB x
  let mut T : Std.HashSet (Nat × QNode) := {}
  for x in unb do
    let sr := g.selfr.getD x []
    for c in selfC do
      match c with
      | .self r => if sr.any (fun r0 => (sup r0).contains r || (sup r0.inverse).contains r) then
          T := T.insert (cid.getD c 0, x)
      | _ => pure ()
  for _ in [0:3] do
    let F := mkFG g σ.inds.length dflt cid T
    for c in selfC do
      for x in unb do
        if F.evalOne sup sl x c then T := T.insert (cid.getD c 0, x)
  return mkFG g σ.inds.length dflt cid T

/-- Atoms of a concept. -/
def atomsOf : XC → List Nat
  | .atom a => [a]
  | .not c | .some _ c | .all _ c | .atLeast _ _ c | .atMost _ _ c | .allw _ c => atomsOf c
  | .and c d | .or c d => atomsOf c ++ atomsOf d
  | _ => []

/-- Top-level conjuncts. -/
def conjs : XC → List XC
  | .and c d => conjs c ++ conjs d
  | c => [c]

/-- Untrusted repair of the port's lazy unfolding: the port never adds a
defined class `A ≡ ∀S.D ⊓ P` from its definition (Konclude refutes such a
candidate by model merging, not in the graph), so a node with `P` and no
`S`-neighbour fails the GCI `∀S.D ⊓ P ⊑ A`.  For every unblocked node failing
a GCI whose left side holds through a universal `∀S.D`, add a fresh
`S`-child carrying only the atoms that universals of the node force on it.
The checker then evaluates and checks the extended graph like any other. -/
def repairOnce (X : XTBox) (sup : Role → List Role) (cs : Std.HashSet XC) (sepAt : QNode → Bool)
    (gix : Std.HashMap Nat (List XGCI)) (rest : List XGCI)
    (g : GRaw) (gc : GC) : GRaw × Nat := Id.run do
  let F := gc.F
  let g0 := g
  let mut g := g
  let mut added := 0
  let mut fresh := (g.order.toList.map fun x => x.getLastD 0).foldl max 0 + 1
  for x in g.order.toList do
    if F.blkB x then continue
    -- only GCIs whose left side can hold at `x` (indexed by a needed atom)
    let gs := rest ++ (F.atm x).toList.flatMap (fun a => gix.getD a [])
    for gi in gs do
      if F.tab (FG.gciC gi) x then continue
      -- away from the separation nodes: the defined class by its definition
      -- (lazy unfolding), when the right side is a conjunction of atoms
      let ra := conjs gi.rhs
      if !sepAt x && ra.all (fun c => match c with | .atom _ => true | _ => false) then
        g := { g with atoms := g.atoms.insert x (ra.foldl (fun st c => match c with
          | .atom a => st.insert a | _ => st) (g.atoms.getD x {})) }
        added := added + 1
        continue
      if !sepAt x then continue
      match (conjs gi.lhs).find? (fun c => match c with | .all _ _ => F.tab c x | _ => false) with
      | some (.all S D) =>
        let y := x ++ [fresh]
        fresh := fresh + 1
        added := added + 1
        let forced : Std.HashSet Nat := cs.toList.foldl (fun st c => match c with
          | .all S' (.atom a) =>
            if F.tab c x && (sup S).contains S' && !(atomsOf D).contains a then st.insert a else st
          | _ => st) {}
        g := { g with ns := g.ns.insert y, order := g.order.push y, kids := g.kids.insert x ((g.kids.getD x []) ++ [y]), erole := g.erole.insert y [S] }
        -- prefer an existing unblocked node `z` without `D` that has the forced atoms:
        -- `y` is blocked by it (below a blockable node) or a copy of it whose
        -- children are blocked by `z`'s children (below a nominal node)
        let zs := g0.order.toList.filter fun z => 2 ≤ z.length && !F.blkB z && !F.tab D z &&
          forced.toList.all (fun a => (g0.atoms.getD z {}).contains a)
        match zs.head? with
        | some z =>
          if 2 ≤ x.length then
            g := { g with bl := g.bl.insert y, blocker := g.blocker.insert y z }
          else
            g := { g with atoms := g.atoms.insert y (g0.atoms.getD z {}), selfr := g.selfr.insert y (g0.selfr.getD z []) }
            for c in g0.kids.getD z [] do
              let yc := y ++ [fresh]
              fresh := fresh + 1
              let bc := if g0.bl.contains c then g0.blocker.getD c c else c
              g := { g with ns := g.ns.insert yc, order := g.order.push yc, kids := g.kids.insert y ((g.kids.getD y []) ++ [yc]), erole := g.erole.insert yc (g0.erole.getD c []), bl := g.bl.insert yc, blocker := g.blocker.insert yc bc }
            for (o, r) in g0.adj.getD z [] do
              if o != x then
                g := { g with adj := (g.adj.insert y ((g.adj.getD y []) ++ [(o, r)])).insert o ((g.adj.getD o []) ++ [(y, r.inverse)]) }
        | none => g := { g with atoms := g.atoms.insert y forced }
        break
      | _ => pure ()
  return (g, added)

/-- Why a graph fails the check (reporting only). -/
def why (σinds : List IRI) (X : XTBox) (A : XABox) (gc : GC) : String := Id.run do
  let F := gc.F
  if !X.chains.isEmpty then return "role chains"
  if !F.chkRoles gc.sup gc.cs gc.sl X then return "roles (super-role table or a non-simple role in a count)"
  if !FG.chkClosure gc.sup gc.cs gc.sl X A then return "closure"
  if !F.chkShape then return "shape (forest, blockers, individuals)"
  if !F.chkPair gc.cs && !F.chkOpt gc.sup gc.cs gc.sl X.trans then
    let badO := F.nodes.find? fun y => !(y.dropLast == [] || F.blkB y.dropLast || !F.blkB y ||
      (3 ≤ y.length && gc.cs.toList.all (F.optC gc.sup gc.cs gc.sl X.trans y y.dropLast (F.rep y))))
    let cO := match badO with
      | some y => (gc.cs.toList.find? fun c => !F.optC gc.sup gc.cs gc.sl X.trans y y.dropLast (F.rep y) c).map
          (fun c => s!"{F.tab c (F.rep y)} {(toString (repr c)).take 120}")
      | none => none
    return s!"optimized blocking fails at {badO} blocked by {badO.map F.rep} ({cO})"
  if false then
    let bad := F.nodes.find? fun y => !(y.dropLast == [] || F.blkB y.dropLast || !F.blkB y ||
      (3 ≤ y.length && gc.cs.toList.all (fun c => F.tab c (F.rep (F.rep y).dropLast) == F.tab c y.dropLast) &&
       (F.erole (F.rep y)).all (fun r => (F.erole y).contains r) &&
       (F.erole y).all (fun r => (F.erole (F.rep y)).contains r)))
    let c := match bad with
      | some y => (gc.cs.toList.find? fun c => F.tab c (F.rep (F.rep y).dropLast) != F.tab c y.dropLast).map
          (fun c => (toString (repr c)).take 120)
      | none => none
    return s!"pairwise blocking fails at {bad} ({c})"
  if !F.chkLat then return "lateral edges"
  if !F.chkABox A then
    if let some p := A.types.find? (fun p => !F.tab p.2 (F.indN p.1)) then
      return s!"ABox: individual {σinds.getD p.1 "?"} at node {F.indN p.1} lacks {(toString (repr p.2)).take 160}"
    if let some p := A.roles.find? (fun p => !(F.adj (F.indN p.2.1)).contains (F.indN p.2.2, p.1)) then
      return s!"ABox: no lateral edge for the role assertion {repr p}"
    return "ABox: individuals on one node that are different"
  for x in F.nodes do
    if !F.chkNode gc.sup gc.cs gc.sl X x then
      if let some g := X.gcis.find? (fun g => !F.tab (FG.gciC g) x) then
        return s!"node {x} fails a GCI: {(toString (repr (FG.gciC g))).take 200}"
      if let some c := gc.cs.toList.find? (fun c => F.tab c x != F.evalOne gc.sup gc.sl x c) then
        return s!"node {x}: table differs from evaluation at {(toString (repr c)).take 160}"
      if let some c := gc.cs.toList.find? (fun c => x.length == 1 && !F.nnOK gc.sup x c) then
        return s!"node {x}: NN condition at {(toString (repr c)).take 160}"
      return s!"node {x}: transitive role condition"
  return "?"

end KMHTGraph

/-- The accepted lazily checked graphs, computed once (`goodLazy`; sound by
`checkNegC_lazy_sound`, and `checkNegC_nil_sound` without graphs). -/
def lazyGraphs (O : ContextCalculus.OWL.Ontology) (σ : Sig) (lc : Option LCom) (fs : List FG) : List GC :=
  match lc with
  | some lc => goodLazy O σ lc fs
  | none => []

def main (args : List String) : IO UInt32 := do
  match args with
  | source :: exportFile :: classification :: more =>
    try
      let text ← IO.FS.readFile source
      let ex ← IO.FS.readFile exportFile
      let cl ← IO.FS.readFile classification
      -- `@FILE` stands for the paths listed in FILE, one per line
      let more ← more.flatMapM fun a =>
        if a.startsWith "@" then do
          let t ← IO.FS.readFile (a.drop 1).toString
          pure ((t.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty))
        else pure [a]
      let exs ← more.mapM KMHTModelCert.readWithBase
      let isGraph := fun (t : String) =>
        let first := ((t.splitOn "\n").find? (fun l => !l.trimAscii.isEmpty)).getD ""
        ((Json.parse first).toOption.bind (fun j => (j.getObjValAs? String "kind").toOption)) == some "graph"
      let gtexts := exs.filter isGraph
      let exs := exs.filter (!isGraph ·)
      let result : Except String (String × String × Bool × List String) := do
        let O ← ContextCalculus.OWL.parse text
        let pfx := KMHTModelCert.prefixes text
        let (status, ms0) ← KMHTModelCert.readExport pfx ex
        let p ← KMHTModelCert.decodeClassification O (← Json.parse cl)
        -- the finite structures are decoded and checked only when the graphs
        -- alone do not certify the claim (untrusted selection)
        let allMs : Unit → Except String (List _) := fun _ => do
          let extra ← exs.mapM (KMHTModelCert.readExport pfx)
          return ms0 ++ (extra.map (·.2)).flatten
        if gtexts.isEmpty then
          let ms ← allMs ()
          let ok := checkNeg O ms p
          return (status, s!"{(goodModels O ms).length} of {ms.length}", ok, if ok then [] else KMHTModelCert.diagnose O ms p)
        let σ := KMHTGraph.sigOf O
        let mut notes : List String := []
        let mut gs : List GC := []
        let mut fsL : List FG := []
        let mut lcO : Option LCom := none
        match σ.trOnt O with
        | none =>
          let bad := (O.axioms.filter (fun ax => (σ.trAx ax).isNone)).take 3
          notes := notes ++ ["graphs ignored: the source is outside the translation: " ++
            " / ".intercalate (bad.map fun ax => s!"{((toString (repr ax)).replace "\n" " ").take 160}")]
        | some (X, A) =>
          let st := KMHTGraph.supTable X σ.roles.length
          let sup : ContextCalculus.KoncludeHT.Role → List ContextCalculus.KoncludeHT.Role := fun r => match st.get? r with | some l => l | none => supsOf X.rias r
          let cs := KMHTGraph.closure X A sup σ.cls.length
          let sl := FG.selfs cs.toList
          let mut gixM : Std.HashMap Nat (List ContextCalculus.KoncludeHT.XGCI) := {}
          for g in X.gcis do
            if let some a := FG.key g.lhs then gixM := gixM.insert a (g :: gixM.getD a [])
          let gix := gixM
          -- untrusted: every role (and inverse) of the signature, checked once in `lzGlob`
          let good : Std.HashSet ContextCalculus.KoncludeHT.Role := (List.range σ.roles.length).foldl (fun st n =>
            let r : ContextCalculus.KoncludeHT.Role := ⟨n, false⟩
            let st := if FG.roleOK sup X r then st.insert r else st
            if FG.roleOK sup X r.inverse then st.insert r.inverse else st) {}
          let lc : LCom := ⟨sup, cs, sl, gix, good⟩
          lcO := some lc
          if !FG.lzGlob sup sl cs X A gix good then
            notes := notes ++ ["closure check failed"]
          let cl := cs.toList
          let cnt := cl.filter FG.isCnt
          let qs := cl.filter FG.isQ
          let rest := X.gcis.filter fun g => (FG.key g.lhs).isNone
          let qt := qs.filter (FG.transRel sup X.trans)
          let lzOk := fun (F : FG) => F.lzOK sup sl cs X A cnt qs qt gix rest good
          let mut k := 0
          -- untrusted selection: a graph none of whose written node types (named
          -- classes of unblocked nodes) is new w.r.t. the accepted graphs is skipped
          let mut covered : Std.HashSet (List Nat) := {}
          let mut skipped := 0
          let mut repTried := 0
          let mut repWon := 0
          for t in gtexts do
            if k % 500 == 0 then
              dbg_trace s!"graphs {k} of {gtexts.length}: {fsL.length} accepted, {skipped} skipped, {notes.length} notes"
            let lines ← (t.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty) |>.mapM Json.parse
            match (KMHTGraph.decode pfx σ lines.toArray).map (KMHTGraph.sameFill O σ) with
            | .error e => notes := notes ++ [s!"graph {k} declined: {e}"]
            | .ok raw =>
              let types := raw.order.toList.filter (fun x => !raw.bl.contains x) |>.map fun x =>
                ((raw.atoms.getD x {}).toList.toArray.qsort (· < ·)).toList
              if types.all covered.contains then skipped := skipped + 1
              else
                -- untrusted: up to three rounds of `repairOnce` on a rejected graph
                -- (repairs stop being tried once 20 rejected graphs had none that helped)
                let maxRounds := if repTried ≥ 20 && repWon == 0 then 0 else 4
                let rep := fun (sepAt : ContextCalculus.KoncludeHT.QNode → Bool) (raw : KMHTGraph.GRaw) => Id.run do
                  let mut r := KMHTGraph.buildL σ sup sl raw
                  let mut cur := raw
                  let mut rounds := 0
                  let mut okG := false
                  for i in [0:maxRounds+1] do
                    match r with
                    | .ok F0 =>
                      if lzOk F0 then okG := true; break
                      if i == maxRounds then break
                      let (nr, added) := KMHTGraph.repairOnce X sup cs sepAt gix rest cur ⟨F0.lazy sup sl, sup, cs, sl⟩
                      if added == 0 then break
                      rounds := rounds + 1
                      match KMHTGraph.buildL σ sup sl nr with
                      | .ok F1 => cur := nr; r := .ok F1
                      | .error _ => break
                    | .error _ => break
                  return (r, rounds, okG)
                let indNodes := raw.ind.toList.map Prod.snd
                let isRoot := fun (x : ContextCalculus.KoncludeHT.QNode) => x.length == 1 && !indNodes.contains x
                let mut firstErr : Option String := none
                let mut acc := false
                let mut unrepaired := false
                for sepAt in [fun (_ : ContextCalculus.KoncludeHT.QNode) => false, isRoot] do
                  if unrepaired || maxRounds == 0 then
                    if !acc && maxRounds == 0 && firstErr.isNone then
                      if let .ok F := KMHTGraph.buildL σ sup sl raw then
                        if lzOk F then fsL := F :: fsL; acc := true
                    break
                  match rep sepAt raw with
                  | (.ok F, rounds, okG) =>
                    if okG then
                      fsL := F :: fsL
                      acc := true
                      if rounds == 0 then unrepaired := true
                    else if firstErr.isNone && notes.length < 25 then
                      firstErr := some s!"graph {k} rejected ({F.nodes.length} nodes): {KMHTGraph.why σ.inds X A ⟨F.lazy sup sl, sup, cs, sl⟩}"
                  | (.error e, _, _) => if firstErr.isNone then firstErr := some s!"graph {k} declined: {e}"
                if maxRounds > 0 && !unrepaired then
                  repTried := repTried + 1
                  if acc then repWon := repWon + 1
                if acc then covered := types.foldl (fun c t => c.insert t) covered
                else if let some e := firstErr then
                  dbg_trace e.take 300
                  notes := notes ++ [e]
            k := k + 1
          fsL := fsL.reverse
          gs := fsL.map fun F => ⟨F.lazy sup sl, sup, cs, sl⟩
          if skipped > 0 then notes := notes ++ [s!"{skipped} graphs skipped (no new node type)"]
        -- untrusted indexes for the proved `checkNegF`
        let ca := σ.cls.toArray
        let ix : Std.HashMap IRI Nat := σ.cls.foldl (fun (m, k) c => (m.insertIfNew c k, k + 1)) ({}, 0) |>.1
        let mut wl : Std.HashMap Nat (Array (Nat × Nat × ContextCalculus.KoncludeHT.QNode)) := {}
        let mut gi := 0
        for g in gs do
          for x in g.F.nodes do
            if g.F.blkB x then continue
            let ats := g.F.atm x
            for a in ats.toList do
              -- erase first so that the array is unshared and `push` is in place
              let cur := wl.getD a #[]
              wl := wl.erase a
              wl := wl.insert a (cur.push (ats.size, gi, x))
          gi := gi + 1
        -- every witness per atom (for the rows the capped index leaves open)
        dbg_trace s!"all graphs read: {gs.length}"
        let wAll := wl
        wl := wl.fold (fun m a arr => if arr.size ≤ 32 then m else m.insert a (arr.extract 0 32)) wl
        let wix : Std.HashMap Nat (List (Nat × ContextCalculus.KoncludeHT.QNode)) := wl.fold (fun m a arr =>
          m.insert a ((arr.qsort fun u v => u.1 < v.1).toList.map fun u => u.2)) {}
        let mut wix := wix
        -- rows the capped index does not certify: all witnesses of the row's
        -- class, then a greedy choice (smallest atom set first, then one
        -- witness per atom still common to all chosen ones); untrusted
        let names0 := O.classNames
        let hs0 := gs.toArray
        let fs0 := goodModels O ms0
        dbg_trace s!"graph loop done; {p.rows.length} rows"
        for row in p.rows do
          if rowF names0 fs0 ca ix hs0 wix row then continue
          let some supers := row.supers | continue
          let some i := lkI ca ix row.iri | continue
          let all := wAll.getD i #[]
          if all.isEmpty then continue
          let srt := all.qsort fun u v => u.1 < v.1
          let w0 := srt[0]!
          let mut chosen : Array (Nat × ContextCalculus.KoncludeHT.QNode) := #[w0.2]
          let tabAt := fun (u : Nat × ContextCalculus.KoncludeHT.QNode) (j : Nat) =>
            match hs0[u.1]? with
            | some g => g.F.tab (.atom j) u.2
            | none => true
          let atoms0 := match hs0[w0.2.1]? with
            | some g => (g.F.atm w0.2.2).toList
            | none => []
          for j in atoms0 do
            if j == i || supers.contains ((ca[j]?).getD "") then continue
            if chosen.all (fun u => tabAt u j) then
              if let some u := srt.find? (fun u => !tabAt u.2 j) then chosen := chosen.push u.2
          wix := wix.insert i chosen.toList
        dbg_trace s!"witness index done ({gs.length} graphs)"
        let nx : NIx := ⟨ca, ix, wix⟩
        let gl := lazyGraphs O σ lcO fsL
        dbg_trace s!"graphs re-checked: {gl.length}"
        if !gs.isEmpty && checkNegC O ms0 σ gl p nx then
          return (status, s!"{gs.length} of {gtexts.length} graphs (finite structures not needed:", true, [])
        let ms ← allMs ()
        let ok := checkNegC O ms σ gl p nx
        let fs := goodModels O ms
        let mut out := notes
        if !ok then
          let names := O.classNames
          let hs := gs.toArray
          let mut nbad := 0
          for row in p.rows do
            if nbad ≥ 60 then break
            if rowF names fs ca ix hs wix row then continue
            nbad := nbad + 1
            match row.supers with
            | none => pure ()
            | some supers =>
              match lkI ca ix row.iri with
              | none => out := out ++ [s!"no element in satisfiable class {row.iri} (not in the signature)"]
              | some i =>
                match wsOf hs wix i with
                | [] => if !witB fs row.iri then out := out ++ [s!"no element in satisfiable class {row.iri}"]
                        else out := out ++ [s!"unseparated (finite models only): {row.iri}"]
                | w0 :: ws' =>
                  for j in (w0.1.F.atm w0.2).toList do
                    if (w0 :: ws').all (fun w => w.1.F.tab (.atom j) w.2) then
                      let n := (ca[j]?).getD "?"
                      if !(n == row.iri || supers.contains n || sepB fs row.iri n) then
                        out := out ++ [s!"unseparated: {row.iri} not published below {n}"]
        return (status, s!"{fs.length} of {ms.length} structures, {gs.length} of {gtexts.length} graphs", ok, out)
      match result with
      | .ok (st, k, true, _) =>
        IO.println s!"model certificate accepted ({k} structures are models, export status {st})"
        return (0 : UInt32)
      | .ok (st, k, false, why) =>
        IO.eprintln s!"model certificate rejected ({k} structures are models, export status {st})"
        -- claims left without a witness first, then the rejected graphs
        let (gl, cl) := why.partition (·.startsWith "graph ")
        for w in cl.take 40 do IO.eprintln s!"  {w}"
        if cl.length > 40 then IO.eprintln s!"  ... {cl.length - 40} more claims"
        for w in gl.take 20 do IO.eprintln s!"  {w}"
        if gl.length > 20 then IO.eprintln s!"  ... {gl.length - 20} more"
        return (1 : UInt32)
      | .error e =>
        IO.eprintln s!"model certificate declined: {e}"
        return (3 : UInt32)
    catch e =>
      IO.eprintln s!"model certificate IO error: {e}"
      return (2 : UInt32)
  | _ =>
    IO.eprintln "usage: km-ht-model-cert-check SOURCE.ofn EXPORT.jsonl CLASSIFICATION.json [EXPORT.jsonl ...]"
    return (2 : UInt32)
