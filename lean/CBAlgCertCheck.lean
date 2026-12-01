import ContextCalculus.CBAlg.CertHist
import ContextCalculus.CBAlg.CertCheckE
import ContextCalculus.CBAlg.CertHistE
import ContextCalculus.CBAlg.FrontCheck
import ContextCalculus.CBAlg.FrontCheckE
import ContextCalculus.CBAlg.FrontCheckT
import ContextCalculus.CBAlg.FrontCheckR
import ContextCalculus.CBAlg.FrontCheckQ
import ContextCalculus.CBAlg.FrontCheckA
import ContextCalculus.CBAlg.FrontCheckN
import ContextCalculus.CBAlg.FrontNom
import ContextCalculus.CBAlg.FrontNomQ
import ContextCalculus.CBAlg.FrontSelfN
import ContextCalculus.CBAlg.FrontSelfNQ

/-!
# `cbalg-cert-check SNAPSHOT.json [ENGINE_OUT.json]`

Reads KM's CB terminal snapshot (`KM_CB_LIVE_STATE`, version 6), decodes the
equality-free, individual-free part into `CBAlg.Check.Snap`, and runs the
proved checker `Snap.check` with KM's order.  On acceptance the theorems
`Snap.check_entails`, `check_unsat`, `check_consistent` hold for the decoded
ontology clauses: every subsumption `A ⊑ B` they entail has the empty clause
or `→ B(x)` in the root context of `A`.  With the worker's output
(`km engine` stdout), it then compares: every such unit must be published in
the row of `A`, and `owl:Nothing` wherever the root holds the empty clause.
Decoding and that comparison are the trusted glue; the snapshot itself is
only a witness.
-/

open Lean
open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.Check

deriving instance Hashable for ContextCalculus.CBAlg.NT, ContextCalculus.CBAlg.LA
deriving instance Repr for ContextCalculus.CBAlg.NT, ContextCalculus.CBAlg.OT, ContextCalculus.CBAlg.OA
deriving instance Hashable for ContextCalculus.CBAlg.FrontCheck.DR, ContextCalculus.CBAlg.FrontCheck.DC

namespace CBAlgCertCheck

def X : Nat := 65535
def Y : Nat := 65534
def FBASE : Nat := 1 <<< 20
def CBASE : Nat := 1 <<< 22

def toFin (n k : Nat) (what : String) : Except String (Fin n) :=
  if h : k < n then .ok ⟨k, h⟩ else .error s!"{what} id {k} out of range {n}"

def getNat (j : Json) (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
def getArr (j : Json) (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?

section
variable (nf nc nr : Nat)

def decNT (t : Nat) : Except String (NT (Fin nf)) :=
  if t == Y then .ok .y
  else if FBASE ≤ t ∧ t < CBASE then do return .f (← toFin nf (t - FBASE) "function")
  else .error s!"unsupported context term {t}"

def decLA (p : Json) : Except String (LA (Fin nf) (Fin nc) (Fin nr)) := do
  let kind ← (← p.getObjVal? "kind").getStr?
  match kind with
  | "concept" =>
    let b ← toFin nc (← getNat p "iri") "concept"
    let t ← getNat p "first"
    if t == X then return .cx b else return .cn b (← decNT nf t)
  | "role" =>
    let r ← toFin nr (← getNat p "iri") "role"
    let s ← getNat p "first"
    let t ← getNat p "second"
    if s == X ∧ t != X then return .out r (← decNT nf t)
    else if t == X ∧ s != X then return .inn r (← decNT nf s)
    else throw s!"unsupported role atom {s} {t}"
  | k => throw s!"unsupported literal kind {k}"

def decOT (t : Nat) : Except String (OT (Fin nf)) :=
  if t ≤ Y then .ok (.z (Y - t))
  else if FBASE ≤ t ∧ t < CBASE then do return .f (← toFin nf (t - FBASE) "function")
  else .error s!"unsupported ontology term {t}"

def decOA (p : Json) : Except String (OA (Fin nf) (Fin nc) (Fin nr)) := do
  let kind ← (← p.getObjVal? "kind").getStr?
  match kind with
  | "concept" =>
    let b ← toFin nc (← getNat p "iri") "concept"
    let t ← getNat p "first"
    if t == X then return .cx b else return .cn b (← decOT nf t)
  | "role" =>
    let r ← toFin nr (← getNat p "iri") "role"
    let s ← getNat p "first"
    let t ← getNat p "second"
    if s == X ∧ t != X then return .out r (← decOT nf t)
    else if t == X ∧ s != X then return .inn r (← decOT nf s)
    else throw s!"unsupported ontology role atom {s} {t}"
  | k => throw s!"unsupported ontology literal kind {k}"

def decClause (c : Json) : Except String (LCl (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decLA nf nc nr)
  let h ← (← getArr c "head").toList.mapM (decLA nf nc nr)
  return (b, h)

def decOClause (c : Json) : Except String (OClause (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decOA nf nc nr)
  let h ← (← getArr c "head").toList.mapM (decOA nf nc nr)
  return ⟨b, h⟩

/-- An atom of the run's loop source (`FrontSelf.SAt`): `R(x, x)` is the loop. -/
def decSAt (p : Json) : Except String (FrontSelf.SAt (Fin nf) (Fin nc) (Fin nr)) := do
  let kind ← (← p.getObjVal? "kind").getStr?
  if kind == "role" then
    let s ← getNat p "first"
    let t ← getNat p "second"
    if s == X ∧ t == X then return .self (← toFin nr (← getNat p "iri") "role")
  return .o (← decOA nf nc nr p)

def decSClause (c : Json) : Except String (FrontSelf.SClause (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decSAt nf nc nr)
  let h ← (← getArr c "head").toList.mapM (decSAt nf nc nr)
  return ⟨b, h⟩

/-! Renaming hints for `FrontSelfN.coverAll` (untrusted search). -/

def eraseOA : OA (Fin nf) (Fin nc) (Fin nr) → String
  | .cx b => s!"c{b.val}"
  | .cn b (.z _) => s!"c{b.val}z"
  | .cn b (.f i) => s!"c{b.val}f{i.val}"
  | .out r (.z _) => s!"o{r.val}z"
  | .out r (.f i) => s!"o{r.val}f{i.val}"
  | .inn r (.z _) => s!"i{r.val}z"
  | .inn r (.f i) => s!"i{r.val}f{i.val}"

def ckey (c : OClause (Fin nf) (Fin nc) (Fin nr)) : String :=
  let k := fun (as : List (OA (Fin nf) (Fin nc) (Fin nr))) =>
    ",".intercalate ((as.map (eraseOA nf nc nr)).eraseDups.toArray.qsort (· < ·)).toList
  k c.body ++ "|" ++ k c.head

def zOf : OA (Fin nf) (Fin nc) (Fin nr) → Option Nat
  | .cn _ (.z j) => some j
  | .out _ (.z j) => some j
  | .inn _ (.z j) => some j
  | _ => none

def renFn (π : List (Nat × Nat)) : Nat → Nat := fun j => (π.lookup j).getD j

partial def findRenGo (ok : (Nat → Nat) → Bool) (c' : OClause (Fin nf) (Fin nc) (Fin nr)) :
    List (Bool × OA (Fin nf) (Fin nc) (Fin nr)) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], π => if ok (renFn π) then some π else none
  | (side, a) :: rest, π =>
    match zOf nf nc nr a with
    | none => findRenGo ok c' rest π
    | some j =>
      if (π.lookup j).isSome then findRenGo ok c' rest π else
      let tgt := if side then c'.body else c'.head
      (tgt.filter (fun a' => eraseOA nf nc nr a' == eraseOA nf nc nr a)).findSome? (fun a' =>
        match zOf nf nc nr a' with
        | some k => findRenGo ok c' rest ((j, k) :: π)
        | none => none)

def coverHints (L : Array (OClause (Fin nf) (Fin nc) (Fin nr))) (E : List (OClause (Fin nf) (Fin nc) (Fin nr))) :
    List (List (Nat × (Nat → Nat))) := Id.run do
  let mut idx : Std.HashMap String (Array Nat) := {}
  for h : i in [0:L.size] do
    let k := ckey nf nc nr L[i]
    idx := idx.insert k ((idx.getD k #[]).push i)
  return E.map (fun c' =>
    ((idx.getD (ckey nf nc nr c') #[]).toList.findSome? (fun i => match L[i]? with
      | some c => (findRenGo nf nc nr (fun π => FrontSelfN.subsB π c c') c'
          (c.body.map (true, ·) ++ c.head.map (false, ·)) []).map (fun π => (i, renFn π))
      | none => none)).toList)

def ckeyE (c : OClauseE (Fin nf) (Fin nc) (Fin nr)) : String :=
  ckey nf nc nr ⟨c.body, c.head⟩ ++ s!"|{decide (c.heq.length > 0)}|{decide (c.hne.length > 0)}"

def coverHintsE (L : Array (OClauseE (Fin nf) (Fin nc) (Fin nr))) (E : List (OClauseE (Fin nf) (Fin nc) (Fin nr))) :
    List (List (Nat × (Nat → Nat))) := Id.run do
  let mut idx : Std.HashMap String (Array Nat) := {}
  for h : i in [0:L.size] do
    let k := ckeyE nf nc nr L[i]
    idx := idx.insert k ((idx.getD k #[]).push i)
  return E.map (fun c' =>
    ((idx.getD (ckeyE nf nc nr c') #[]).toList.findSome? (fun i => match L[i]? with
      | some c => (findRenGo nf nc nr (fun π => FrontSelfNQ.subsE π c c') ⟨c'.body, c'.head⟩
          (c.body.map (true, ·) ++ c.head.map (false, ·)) []).map (fun π => (i, renFn π))
      | none => none)).toList)

/-- A clause of the loop source with equality. -/
def decSClauseE (c : Json) : Except String (FrontSelfE.SClauseE (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decSAt nf nc nr)
  let mut head := #[]
  let mut heq := #[]
  let mut hne := #[]
  for p in (← getArr c "head") do
    let kind ← (← p.getObjVal? "kind").getStr?
    if kind == "equality" then
      heq := heq.push ((← decOT nf (← getNat p "first")), (← decOT nf (← getNat p "second")))
    else if kind == "inequality" then
      hne := hne.push ((← decOT nf (← getNat p "first")), (← decOT nf (← getNat p "second")))
    else head := head.push (← decSAt nf nc nr p)
  return ⟨b, head.toList, heq.toList, hne.toList⟩

/-- An injective code of symbols, for the ontology index. -/
def symCode (nc nr : Nat) : Sym (Fin nc) (Fin nr) → Nat
  | .cx b => 4 * b.val
  | .cn b => 4 * b.val + 1
  | .out r => 4 * r.val + 2
  | .inn r => 4 * r.val + 3

/-- The decoded snapshot and, per context, the query concept id. -/
def decSnap (j : Json) (ontO : Option (List (OClause (Fin nf) (Fin nc) (Fin nr))) := none) :
    Except String (Snap (Fin nf) (Fin nc) (Fin nr) × List (Option Nat)) := do
  let ont ← match ontO with
    | some o => pure o
    | none => (← getArr j "source_ontology").toList.mapM (decOClause nf nc nr)
  let ordA ← getArr j "ordinary_clause_arena"
  let rootA ← getArr j "root_clause_arena"
  let ordD ← ordA.mapM (decClause nf nc nr)
  let rootD ← rootA.mapM (decClause nf nc nr)
  let ctxs ← getArr j "contexts"
  let mut out : Array (CtxD (Fin nf) (Fin nc) (Fin nr)) := #[]
  let mut qs : Array (Option Nat) := #[]
  for c in ctxs do
    if (← (← c.getObjVal? "nominal_ground").getBool?) then throw "ground context"
    let root ← (← c.getObjVal? "root").getBool?
    let arena := if root then rootD else ordD
    let ids ← getArr c "retained_clause_ids"
    let S ← ids.toList.mapM (fun i => do
      let k ← i.getNat?
      match arena[k]? with
      | some l => pure l
      | none => throw s!"clause id {k} out of range")
    let core ← (← getArr c "core").toList.mapM (decLA nf nc nr)
    let succ ← (← getArr c "successors").toList.mapM (fun e => do
      let lab ← getNat e "label"
      let t ← getNat e "target_context"
      if FBASE ≤ lab ∧ lab < CBASE then
        return ((← toFin nf (lab - FBASE) "function"), t)
      else throw s!"unsupported successor label {lab}")
    let q := match (c.getObjVal? "query_concept") with
      | .ok v => v.getNat?.toOption
      | .error _ => none
    out := out.push ⟨S, core, succ, root⟩
    qs := qs.push q
  -- untrusted lookup data, checked by `nthOKB` and `idxOK`
  let oa := ont.toArray
  let mut nthA : Array Bool := Array.replicate nc false
  let mut tbl : Array (Array Nat) := Array.replicate (4 * (nc + nr) + 4) #[]
  let mut pos : Array Nat := #[]
  let mut empties : Array Nat := #[]
  let mut k := 0
  for oc in oa do
    match oc.body, oc.head with
    | [.cx b], [] => nthA := nthA.set! b.val true
    | _, _ => pure ()
    match oc.body with
    | [] => empties := empties.push k; pos := pos.push 0
    | b :: _ =>
      let code := symCode nc nr (osym b)
      pos := pos.push (tbl.getD code #[]).size
      tbl := tbl.modify code (·.push k)
    k := k + 1
  let nthF : Fin nc → Bool := fun b => nthA.getD b.val false
  return (⟨oa, out, true, nthF, fun x => tbl.getD (symCode nc nr x) #[], pos, empties.toList⟩, qs.toList)

end

/-- Decode the insertion history into checked events.  Premise clause ids
are mapped to the latest earlier event of that clause in that context; the
mapping is untrusted (the checker re-checks every premise's clause). -/
def decHist (nf nc nr : Nat) (j : Json) (s : Snap (Fin nf) (Fin nc) (Fin nr))
    (omap : Nat → Except String Nat := fun k => pure k) :
    Except String (Array (Ev (Fin nf) (Fin nc) (Fin nr)) × List (List Nat)) := do
  let ordD ← (← getArr j "ordinary_clause_arena").mapM (decClause nf nc nr)
  let rootD ← (← getArr j "root_clause_arena").mapM (decClause nf nc nr)
  let ctxJ ← getArr j "contexts"
  let roots ← ctxJ.mapM (fun c => do (← c.getObjVal? "root").getBool?)
  let hist ← getArr j "insertion_history"
  let mut last : Std.HashMap (Nat × Nat) Nat := {}
  let mut byCtx : Array (Array Nat) := Array.replicate ctxJ.size #[]
  -- receiver ↦ (sender, edge label): every predecessor edge the snapshot records
  let mut senders : Array (Array (Nat × Fin nf)) := Array.replicate ctxJ.size #[]
  let mut widx := 0
  for c in ctxJ do
    for pe in (← getArr c "predecessors") do
      let u ← getNat pe "predecessor_context"
      let lab ← getNat pe "label"
      if FBASE ≤ lab ∧ lab < CBASE then
        let i ← toFin nf (lab - FBASE) "function"
        senders := senders.modify u (·.push (widx, i))
    widx := widx + 1
  let mut evs : Array (Ev (Fin nf) (Fin nc) (Fin nr)) := #[]
  for e in hist do
    let v ← getNat e "context_index"
    let cid ← getNat e "clause_id"
    let root := roots[v]!
    let cl ← match (if root then rootD else ordD)[cid]? with
      | some l => pure l
      | none => throw s!"history clause {cid} out of range"
    let k := evs.size
    let origin ← (← e.getObjVal? "origin_hint").getStr?
    let hint := match e.getObjVal? "rule_hint" with
      | .ok (.str h) => h
      | _ => ""
    let evid := match e.getObjVal? "rule_evidence" with
      | .ok Json.null => none
      | .ok x => some x
      | .error _ => none
    let premOf (ctx id : Nat) : Except String Nat :=
      match last.get? (ctx, id) with
      | some i => pure i
      | none => throw s!"premise clause {id} of context {ctx} has no earlier event"
    let search := fun (_ : Unit) => (show Except String (Just (Fin nf) (Fin nc) (Fin nr)) from do
          -- untrusted search for a Pred derivation; `evOK` re-checks it
          let sub (a b : List (LA (Fin nf) (Fin nc) (Fin nr))) := a.all (fun x => b.contains x)
          let provFor (m : LA (Fin nf) (Fin nc) (Fin nr)) : Option Nat :=
            (byCtx.getD v #[]).toList.reverse.find? (fun j => match evs[j]? with
              | some g => g.cl.2.contains m && sub g.cl.1 cl.1 && sub (g.cl.2.erase m) cl.2
              | none => false)
          let found := (senders.getD v #[]).toList.findSome? (fun (w, i) =>
            let kw : List (LA (Fin nf) (Fin nc) (Fin nr)) := match s.ctxs[w]? with
              | some cw => cw.core
              | none => []
            (byCtx.getD w #[]).toList.reverse.findSome? (fun j => match evs[j]? with
              | some f =>
                if f.cl.1.all LA.isV && f.cl.2.all LA.isV && sub (f.cl.2.map (up i)) cl.2 then
                  match (f.cl.1 ++ kw).mapM (fun a => (provFor (up i a)).map (fun p => (a, p))) with
                  | some prem => some (Just.pred j i prem)
                  | none => none
                else none
              | none => none))
          match found with
          | some jst => pure jst
          | none => throw s!"event {k}: no justification found (rule {hint})")
    let just0 ← match evid with
      | some ev =>
        let kind ← (← ev.getObjVal? "kind").getStr?
        match kind with
        | "hyper" =>
          let ko ← omap (← getNat ev "ontology_index")
          let σl ← (← getArr ev "substitution").toList.filterMapM (fun p => do
            let var ← getNat p "variable_id"
            let val ← getNat p "value"
            if var == X then return none
            return some (Y - var, ← decNT nf val))
          let ids ← (← getArr ev "context_clause_ids").toList.mapM (·.getNat?)
          let ms ← (← getArr ev "matched_predicates").toList.mapM (decLA nf nc nr)
          let prem ← (ms.zip ids).mapM (fun (m, i) => do return (m, ← premOf v i))
          pure (Just.hyper ko σl prem)
        | "pred" =>
          let su ← getNat ev "sender_context_index"
          let sid ← getNat ev "sender_clause_id"
          let lab ← getNat ev "edge_label"
          let i ← toFin nf (lab - FBASE) "function"
          let sj ← premOf su sid
          let f ← match evs[sj]? with
            | some f => pure f
            | none => throw "pred: sender event missing"
          let kw : List (LA (Fin nf) (Fin nc) (Fin nr)) := match s.ctxs[f.ctx]? with
            | some cf => cf.core
            | none => []
          let atoms := f.cl.1 ++ kw
          let ids ← (← getArr ev "provider_clause_ids").toList.mapM (·.getNat?)
          let ms ← (← getArr ev "matched_predicates").toList.mapM (decLA nf nc nr)
          let prem ← (ms.zip ids).mapM (fun (m, pid) => do
            match atoms.find? (fun a => up i a == m) with
            | some a => return (a, ← premOf v pid)
            | none => throw s!"pred: matched atom without a successor atom")
          pure (Just.pred sj i prem)
        | other => throw s!"unsupported rule evidence {other}"
      | none =>
        if origin == "core" then pure Just.core
        else if origin == "ontology_fact" then
          pure (Just.hyper (← omap (← (← e.getObjVal? "origin_index").getNat?)) [] [])
        else if cl.1.any (fun a => cl.2.contains a) then pure Just.taut
        else if cl.1.isEmpty then pure Just.core
        else if hint == "pred-arrival" || hint == "pred-local" then search ()
        else throw s!"event {k}: no justification (origin {origin}, rule {hint})"
    let isPred := hint == "pred-arrival" || hint == "pred-local"
    let just ← if !isPred || s.evOK evs k ⟨v, cl, just0⟩ then pure just0
      else if hint == "pred-arrival" || hint == "pred-local" then search ()
      else pure just0
    evs := evs.push ⟨v, cl, just⟩
    last := last.insert (v, cid) k
    byCtx := byCtx.modify v (·.push k)
  -- the event of every final clause
  let mut wit : Array (List Nat) := #[]
  let mut idx := 0
  for c in ctxJ do
    let ids ← (← getArr c "retained_clause_ids").toList.mapM (·.getNat?)
    let ws ← ids.mapM (fun i => match last.get? (idx, i) with
      | some k => pure k
      | none => throw s!"final clause {i} of context {idx} has no event")
    wit := wit.push ws
    idx := idx + 1
  return (evs, wit.toList)

/-- Published rows of `km engine` output: name ↦ superclass names. -/
def published (j : Json) : Except String (Std.HashMap String (Array String)) := do
  let subs ← j.getObjVal? "subsumptions"
  let obj ← subs.getObj?
  let mut m : Std.HashMap String (Array String) := {}
  for ⟨k, v⟩ in obj.toArray do
    let arr ← v.getArr?
    m := m.insert k (← arr.mapM (·.getStr?))
  return m

/-- What the comparison needs of one context: root flag, empty clause,
concepts of the core (`none` for another atom), concepts with a unit `→ B(x)`. -/
structure RootInfo where
  root : Bool
  bot : Bool
  core : List (Option Nat)
  units : List Nat

def rootInfo (nf nc nr : Nat) (c : CtxD (Fin nf) (Fin nc) (Fin nr)) : RootInfo :=
  ⟨c.root, c.S.any (fun l => l.1.isEmpty && l.2.isEmpty),
    c.core.map (fun x => match x with | .cx b => some b.val | _ => none),
    c.S.filterMap (fun l => if l.1.isEmpty then match l.2 with
      | [.cx b] => some b.val
      | _ => none else none)⟩

open ContextCalculus.CBAlg.EqPred ContextCalculus.CBAlg.EqGlobal in
def rootInfoE (nf nc nr : Nat) (c : CheckE.ECtxD (Fin nf) (Fin nc) (Fin nr)) : RootInfo :=
  ⟨c.root, c.S.any (fun l => l.1.isEmpty && l.2.isEmpty),
    c.core.map (fun x => match x with | .p (.c b) none => some b.val | _ => none),
    c.S.filterMap (fun l => if l.1.isEmpty then match l.2 with
      | [.p (.c b) none] => some b.val
      | _ => none else none)⟩

/-- Compare the published rows with the units: `complete` lists the roots
of the proved completeness half, `sound` those of the proved positive half
(`none`: not checked). -/
def compare (names : Array String) (complete : List RootInfo) (sound : Option (List RootInfo))
    (qs : List (Option Nat)) (outJ : Option Json) (nctx nO : Nat) :
    Except String (Bool × String) := do
  let pub ← match outJ with
    | some o => do pure (some (← published o))
    | none => pure none
  let mut roots := 0
  let mut consistentWitness := false
  let mut missing : Array String := #[]
  let mut idx := 0
  let sl := match sound with | some l => l.map some | none => complete.map (fun _ => none)
  for ((c, cs), q) in (complete.zip sl).zip qs do
    if c.root then
      roots := roots + 1
      if !c.bot then consistentWitness := true
      match q with
      | some a =>
        -- a nominal proxy's root is read by `nomCheck` only; its row is internal
        if (names.getD a "").startsWith "__nom__" then pure () else
        if c.core != [some a] then
          missing := missing.push s!"root {idx}: core is not the query concept"
        let aname := names[a]!
        match pub with
        | some m =>
          let row := m.getD aname #[]
          if c.bot then
            if !row.contains "owl:Nothing" then
              missing := missing.push s!"{aname}: empty clause but owl:Nothing not published"
          else
            for b in c.units do
              let bn := names[b]!
              if b != a && bn != "owl:Thing" && !row.contains bn then
                missing := missing.push s!"{aname} ⊑ {bn} entailed (unit) but not published"
          match cs with
          | some cs =>
            if cs.root != c.root || cs.core != c.core then
              missing := missing.push s!"root {idx}: the two decodings differ"
            if !cs.bot then
              for bn in row do
                if !(cs.units.any (fun b => names[b]! == bn)) then
                  missing := missing.push s!"{aname} ⊑ {bn} published but no unit (not shown entailed)"
          | none => pure ()
        | none => pure ()
      | none => pure ()
    idx := idx + 1
  -- every published row needs a root context (an alias row restored from an
  -- equivalent name is not checked by anything above)
  match pub with
  | some m =>
    let rootNames : Std.HashSet String := (complete.zip qs).foldl (fun acc (c, q) =>
      match q with
      | some a => if c.root then acc.insert (names.getD a "") else acc
      | none => acc) {}
    for (k, _) in m.toList do
      let short := ((k.splitOn "#").getLast?.getD k).splitOn "/" |>.getLast?.getD k
      let internal := short.startsWith "__" || (short.startsWith "Q_" && (short.drop 2).all Char.isDigit)
      if !internal && k != "owl:Thing" && k != "owl:Nothing" && !rootNames.contains k then
        missing := missing.push s!"{k}: published row without a root context"
  | none => pure ()
  let msg := s!"accepted: {nctx} contexts, {roots} roots, ontology {nO} clauses; " ++
    s!"consistent witness {consistentWitness}; positive half checked {sound.isSome}; problems {missing.size}" ++
    (if missing.isEmpty then "" else "\n" ++ "\n".intercalate (missing.toList.take 20))
  return (missing.isEmpty, msg)

/-- Run the history check on a decoded snapshot. -/
def histCheck (nf nc nr : Nat) (snapJ : Json) (s : Snap (Fin nf) (Fin nc) (Fin nr))
    (omap : Nat → Except String Nat := fun k => pure k) : Except String (Option Bool) :=
  match snapJ.getObjVal? "insertion_history" with
  | .ok (.arr a) => if a.isEmpty then pure none else do
      let (evs, wit) ← decHist nf nc nr snapJ s omap
      if s.histOK evs && s.finalOK evs wit then return some true
      -- report the first failing event (diagnostic only)
      let bad := (List.range evs.size).find? (fun k => match evs[k]? with
        | some e => !(s.evOK evs k e)
        | none => false)
      match bad with
      | some k =>
        let kind := match evs[k]? with
          | some e => match e.just with
            | .core => "core" | .taut => "taut" | .hyper ko _ _ => s!"hyper {ko}" | .pred j _ _ => s!"pred from event {j}"
          | none => "?"
        throw s!"event {k} ({kind}) fails its check"
      | none => throw "a final clause has no matching event"
  | _ => pure none

/-! ## Snapshots with equality -/

section E
open ContextCalculus.CBAlg.EqPred ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.CheckE
variable (nf nc nr : Nat)

def decLT (t : Nat) : Except String (EqGlobal.LT (Fin nf)) :=
  if t == X then .ok none else do return some (← decNT nf t)

/-- A context literal: `(true, a)` goes to the head (positive part),
`(false, a)` to the negative part. -/
def decLitE (inHead : Bool) (p : Json) : Except String (Bool × GA (Fin nf) (Fin nc) (Fin nr)) := do
  let kind ← (← p.getObjVal? "kind").getStr?
  match kind with
  | "concept" =>
    let b ← toFin nc (← getNat p "iri") "concept"
    return (inHead, .p (.c b) (← decLT nf (← getNat p "first")))
  | "role" =>
    let r ← toFin nr (← getNat p "iri") "role"
    let s ← getNat p "first"
    let t ← getNat p "second"
    if s == X ∧ t != X then return (inHead, .p (.o r) (← decLT nf t))
    else if t == X ∧ s != X then return (inHead, .p (.i r) (← decLT nf s))
    else throw s!"unsupported role atom {s} {t}"
  | "equality" =>
    return (inHead, .e (← decLT nf (← getNat p "first")) (← decLT nf (← getNat p "second")))
  | "inequality" =>
    if inHead then
      return (false, .e (← decLT nf (← getNat p "first")) (← decLT nf (← getNat p "second")))
    else throw "inequality in a body"
  | k => throw s!"unsupported literal kind {k}"

def decClauseE (c : Json) : Except String (ECl (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decLitE nf nc nr false)
  let h ← (← getArr c "head").toList.mapM (decLitE nf nc nr true)
  let all := b ++ h
  return (all.filterMap (fun x => if x.1 then none else some x.2),
    all.filterMap (fun x => if x.1 then some x.2 else none))

def decOClauseE (c : Json) : Except String (OClauseE (Fin nf) (Fin nc) (Fin nr)) := do
  let b ← (← getArr c "body").toList.mapM (decOA nf nc nr)
  let mut head := #[]
  let mut heq := #[]
  let mut hne := #[]
  for p in (← getArr c "head") do
    let kind ← (← p.getObjVal? "kind").getStr?
    if kind == "equality" then
      heq := heq.push ((← decOT nf (← getNat p "first")), (← decOT nf (← getNat p "second")))
    else if kind == "inequality" then
      hne := hne.push ((← decOT nf (← getNat p "first")), (← decOT nf (← getNat p "second")))
    else head := head.push (← decOA nf nc nr p)
  return ⟨b, head.toList, heq.toList, hne.toList⟩

def decSnapE (j : Json) : Except String (SnapE (Fin nf) (Fin nc) (Fin nr)) := do
  let ont ← (← getArr j "source_ontology").toList.mapM (decOClauseE nf nc nr)
  let ordD ← (← getArr j "ordinary_clause_arena").mapM (decClauseE nf nc nr)
  let rootD ← (← getArr j "root_clause_arena").mapM (decClauseE nf nc nr)
  let mut out : Array (ECtxD (Fin nf) (Fin nc) (Fin nr)) := #[]
  for c in (← getArr j "contexts") do
    if (← (← c.getObjVal? "nominal_ground").getBool?) then throw "ground context"
    let root ← (← c.getObjVal? "root").getBool?
    let arena := if root then rootD else ordD
    let S ← (← getArr c "retained_clause_ids").toList.mapM (fun i => do
      let k ← i.getNat?
      match arena[k]? with
      | some l => pure l
      | none => throw s!"clause id {k} out of range")
    let core ← (← getArr c "core").toList.mapM (fun p => do return (← decLitE nf nc nr true p).2)
    let succ ← (← getArr c "successors").toList.mapM (fun e => do
      let lab ← getNat e "label"
      let t ← getNat e "target_context"
      if FBASE ≤ lab ∧ lab < CBASE then
        return ((← toFin nf (lab - FBASE) "function"), t)
      else throw s!"unsupported successor label {lab}")
    out := out.push ⟨S, core, succ, root⟩
  return ⟨ont, out⟩

/-- Concepts with an ontology clause `B(x) → ⊥` (untrusted; `nthOKEB` checks it). -/
def nthE (O : List (OClauseE (Fin nf) (Fin nc) (Fin nr))) : Fin nc → Bool := fun b =>
  O.any (fun oc => decide (oc.body = [.cx b]) && oc.head.isEmpty && oc.heq.isEmpty && oc.hne.isEmpty)

def hasEq (j : Json) : Except String Bool := do
  let isE (p : Json) : Except String Bool := do
    let k ← (← p.getObjVal? "kind").getStr?
    return k == "equality" || k == "inequality"
  for c in (← getArr j "source_ontology") do
    for p in (← getArr c "head") ++ (← getArr c "body") do
      if ← isE p then return true
  return false

/-- The concept tie of the run's order (calc.rs `pred_lteq_base`), read
from the snapshot's concept order modes. -/
def concTie (nc : Nat) (snapJ : Json) : Except String (Fin nc → Fin nc → Bool) := do
  let rmode ← (← snapJ.getObjVal? "root_concept_order_mode").getStr?
  let nmode ← (← snapJ.getObjVal? "non_root_concept_order_mode").getStr?
  if rmode != nmode then throw s!"concept order modes differ: root {rmode}, non-root {nmode}"
  let internalA ← (← getArr snapJ "concept_internal").mapM (·.getBool?)
  if rmode != "incomparable" && rmode != "sequoia" then throw s!"unsupported concept order mode {rmode}"
  return (if rmode == "sequoia"
    then Cert.seqB (fun b => internalA.getD b.val false) Fin.val else fun _ _ => false)

/-- Decode the insertion history into events over the clauses with equality
(`CertHistE`).  As `decHist`: premise ids map to the latest earlier event of
that clause in that context; the mapping is untrusted. -/
def decHistE (j : Json) (s : SnapE (Fin nf) (Fin nc) (Fin nr)) :
    Except String (Array (EvE (Fin nf) (Fin nc) (Fin nr)) × List (List Nat)) := do
  let ordD ← (← getArr j "ordinary_clause_arena").mapM (decClauseE nf nc nr)
  let rootD ← (← getArr j "root_clause_arena").mapM (decClauseE nf nc nr)
  let ctxJ ← getArr j "contexts"
  let roots ← ctxJ.mapM (fun c => do (← c.getObjVal? "root").getBool?)
  let hist ← getArr j "insertion_history"
  let mut last : Std.HashMap (Nat × Nat) Nat := {}
  let mut byCtx : Array (Array Nat) := Array.replicate ctxJ.size #[]
  let mut senders : Array (Array (Nat × Fin nf)) := Array.replicate ctxJ.size #[]
  let mut widx := 0
  for c in ctxJ do
    for pe in (← getArr c "predecessors") do
      let u ← getNat pe "predecessor_context"
      let lab ← getNat pe "label"
      if FBASE ≤ lab ∧ lab < CBASE then
        let i ← toFin nf (lab - FBASE) "function"
        senders := senders.modify u (·.push (widx, i))
    widx := widx + 1
  let mut evs : Array (EvE (Fin nf) (Fin nc) (Fin nr)) := #[]
  for e in hist do
    let v ← getNat e "context_index"
    let cid ← getNat e "clause_id"
    let root := roots[v]!
    let cl ← match (if root then rootD else ordD)[cid]? with
      | some l => pure l
      | none => throw s!"history clause {cid} out of range"
    let k := evs.size
    let origin ← (← e.getObjVal? "origin_hint").getStr?
    let hint := match e.getObjVal? "rule_hint" with
      | .ok (.str h) => h
      | _ => ""
    let evid := match e.getObjVal? "rule_evidence" with
      | .ok Json.null => none
      | .ok x => some x
      | .error _ => none
    let premOf (ctx id : Nat) : Except String Nat :=
      match last.get? (ctx, id) with
      | some i => pure i
      | none => throw s!"premise clause {id} of context {ctx} has no earlier event"
    let search := fun (_ : Unit) => (show Except String (JustE (Fin nf) (Fin nc) (Fin nr)) from do
          -- untrusted search for a Pred derivation; `evOKE` re-checks it
          let sub (a b : List (GA (Fin nf) (Fin nc) (Fin nr))) := a.all (fun x => b.contains x)
          let provFor (m : GA (Fin nf) (Fin nc) (Fin nr)) : Option Nat :=
            (byCtx.getD v #[]).toList.reverse.find? (fun j => match evs[j]? with
              | some g => g.cl.2.contains m && sub g.cl.1 cl.1 && sub (g.cl.2.erase m) cl.2
              | none => false)
          let found := (senders.getD v #[]).toList.findSome? (fun (w, i) =>
            let kw := s.coreL w
            (byCtx.getD w #[]).toList.reverse.findSome? (fun j => match evs[j]? with
              | some f =>
                if (f.cl.1 ++ f.cl.2).all SnapE.ifB && sub (f.cl.2.map (upA i)) cl.2 then
                  match (f.cl.1 ++ kw).mapM (fun a => (provFor (upA i a)).map (fun p => (a, p))) with
                  | some prem => some (JustE.pred j i prem)
                  | none => none
                else none
              | none => none))
          match found with
          | some jst => pure jst
          | none => throw s!"event {k}: no justification found (rule {hint})")
    let just0 ← match evid with
      | some ev =>
        let kind ← (← ev.getObjVal? "kind").getStr?
        match kind with
        | "hyper" =>
          let ko ← getNat ev "ontology_index"
          let σl ← (← getArr ev "substitution").toList.filterMapM (fun p => do
            let var ← getNat p "variable_id"
            let val ← getNat p "value"
            if var == X then return none
            return some (Y - var, ← decNT nf val))
          let ids ← (← getArr ev "context_clause_ids").toList.mapM (·.getNat?)
          let ms ← (← getArr ev "matched_predicates").toList.mapM (fun p => do
            return (← decLitE nf nc nr false p).2)
          let prem ← (ms.zip ids).mapM (fun (m, i) => do return (m, ← premOf v i))
          pure (JustE.hyper ko σl prem)
        | "pred" =>
          let su ← getNat ev "sender_context_index"
          let sid ← getNat ev "sender_clause_id"
          let lab ← getNat ev "edge_label"
          let i ← toFin nf (lab - FBASE) "function"
          let sj ← premOf su sid
          let f ← match evs[sj]? with
            | some f => pure f
            | none => throw "pred: sender event missing"
          let atoms := f.cl.1 ++ s.coreL f.ctx
          let ids ← (← getArr ev "provider_clause_ids").toList.mapM (·.getNat?)
          let ms ← (← getArr ev "matched_predicates").toList.mapM (fun p => do
            return (← decLitE nf nc nr false p).2)
          let prem ← (ms.zip ids).mapM (fun (m, pid) => do
            match atoms.find? (fun a => upA i a == m) with
            | some a => return (a, ← premOf v pid)
            | none => throw s!"pred: matched atom without a successor atom")
          pure (JustE.pred sj i prem)
        | "paramodulate" =>
          let j₀ ← premOf v (← getNat ev "equality_clause_id")
          let j₁ ← premOf v (← getNat ev "other_clause_id")
          let a ← decLT nf (← getNat ev "left")
          let b ← decLT nf (← getNat ev "right")
          let lit ← ev.getObjVal? "literal"
          let lk ← (← lit.getObjVal? "kind").getStr?
          let lt := (← decLitE nf nc nr true lit).2
          pure (match lt with
            | .p q _ => JustE.supR j₀ j₁ a b q
            | .e _ u => if lk == "inequality" then JustE.supN j₀ j₁ a b u else JustE.supP j₀ j₁ a b u)
        | "factor" =>
          let j ← premOf v (← getNat ev "source_clause_id")
          pure (JustE.fact j (← decLT nf (← getNat ev "common")) (← decLT nf (← getNat ev "first"))
            (← decLT nf (← getNat ev "second")))
        | other => throw s!"unsupported rule evidence {other}"
      | none =>
        if origin == "core" then pure JustE.core
        else if origin == "ontology_fact" then
          pure (JustE.hyper (← (← e.getObjVal? "origin_index").getNat?) [] [])
        else if cl.1.any (fun a => cl.2.contains a) then pure JustE.taut
        else if cl.1.isEmpty then pure JustE.core
        else if hint == "pred-arrival" || hint == "pred-local" then search ()
        else throw s!"event {k}: no justification (origin {origin}, rule {hint})"
    let isPred := hint == "pred-arrival" || hint == "pred-local"
    let just ← if !isPred || s.evOKE Fin.val (nthE nf nc nr s.O) evs k ⟨v, cl, just0⟩ then pure just0
      else search ()
    evs := evs.push ⟨v, cl, just⟩
    last := last.insert (v, cid) k
    byCtx := byCtx.modify v (·.push k)
  let mut wit : Array (List Nat) := #[]
  let mut idx := 0
  for c in ctxJ do
    let ids ← (← getArr c "retained_clause_ids").toList.mapM (·.getNat?)
    let ws ← ids.mapM (fun i => match last.get? (idx, i) with
      | some k => pure k
      | none => throw s!"final clause {i} of context {idx} has no event")
    wit := wit.push ws
    idx := idx + 1
  return (evs, wit.toList)

/-- The history check with equality (`SnapE.histOKE`, `finalOKE`). -/
def histCheckE (snapJ : Json) (s : SnapE (Fin nf) (Fin nc) (Fin nr)) : Except String (Option Bool) :=
  match snapJ.getObjVal? "insertion_history" with
  | .ok (.arr a) => if a.isEmpty then pure none else do
      let (evs, wit) ← decHistE nf nc nr snapJ s
      let nth := nthE nf nc nr s.O
      if s.histOKE Fin.val nth evs && s.finalOKE evs wit then return some true
      let bad := (List.range evs.size).find? (fun k => match evs[k]? with
        | some e => !(s.evOKE Fin.val nth evs k e)
        | none => false)
      match bad with
      | some k =>
        let kind := match evs[k]? with
          | some e => match e.just with
            | .core => "core" | .taut => "taut" | .hyper ko _ _ => s!"hyper {ko}"
            | .pred j _ _ => s!"pred from event {j}" | .supR .. => "eq (predicate)"
            | .supP .. => "eq (equation)" | .supN .. => "eq (inequation)" | .fact .. => "factor"
          | none => "?"
        throw s!"event {k} ({kind}) fails its check"
      | none => throw (if !(nthOKEB s.O nth) then "nothing table" else "a final clause has no matching event")
  | _ => pure none

def runE (snapJ : Json) (outJ : Option Json) : Except String (Bool × String) := do
  let names ← (← getArr snapJ "concept_names").mapM (·.getStr?)
  if (← getNat snapJ "pending_messages") != 0 then throw "pending messages"
  if (← (← snapJ.getObjVal? "message_truncated").getBool?) then throw "message cap truncated"
  let sE ← decSnapE nf nc nr snapJ
  let ct ← concTie nc snapJ
  if !(sE.checkE Fin.val Fin.val ct) then
    -- diagnostic only: the first failing part
    let fr : Fin nf → ℕ := Fin.val
    let rid : Fin nr → ℕ := Fin.val
    let mut why := if !(sE.O.all guardedEB) then "unguarded ontology clause"
      else if !(ineqOKB sE.O) then "IneqOK" else ""
    for u in List.finRange sE.ctxs.size do
      if why != "" then break
      let c := sE.ctx u
      let parts := [("core", SnapE.coreOK c), ("coreFact", sE.coreFactOK c),
        ("hyper", sE.hyperAll fr rid ct c), ("eq", eqOK fr rid ct c.S), ("pred", sE.predAll fr rid ct c),
        ("succ", sE.succAll fr rid ct u), ("shape", sE.shapeOK fr c)]
      match parts.find? (fun p => !p.2) with
      | some (n, _) => why := s!"context {u.val} (root {c.root}): {n}"
      | none => pure ()
    if why == "" then
      let bad := (List.finRange sE.ctxs.size).find? (fun u => !(sE.rsuccAll fr rid ct (sE.ctx u)))
      let badY := (List.finRange sE.ctxs.size).find? (fun u => !(SnapE.noOutYB (sE.ctx u)))
      why := s!"rsucc (context {bad.map (·.val)}) and not offer-free (backward ontology atom: {!(SnapE.noInnB sE.O)}, head R(x,y) in context {badY.map (·.val)})"
    return (false, s!"closure or shape check (with equality) failed: {why}")
  let qs ← (← getArr snapJ "contexts").toList.mapM (fun c => pure (match (c.getObjVal? "query_concept") with
      | .ok v => v.getNat?.toOption
      | .error _ => none))
  -- positive half: the equality-free part of the ontology, when the run used only it
  let O' := eqFree sE.O
  let mut omapA : Array (Option Nat) := #[]
  let mut n := 0
  for oc in sE.O do
    if oc.heq.isEmpty && oc.hne.isEmpty then
      omapA := omapA.push (some n); n := n + 1
    else omapA := omapA.push none
  let omap := fun (k : Nat) => match omapA[k]? with
    | some (some m) => (pure m : Except String Nat)
    | _ => throw s!"derivation uses ontology clause {k} with equality"
  let viaFree : Except String (Option (List RootInfo)) := match decSnap nf nc nr snapJ (some O') with
    | .error e => if (snapJ.getObjVal? "insertion_history" |>.toOption |>.isSome) then
        throw s!"snapshot not equality-free ({e})" else pure none
    | .ok (s, _) => match histCheck nf nc nr snapJ s omap with
      | .ok (some true) => pure (some (s.ctxs.toList.map (rootInfo nf nc nr)))
      | .ok (some false) => throw "history check failed"
      | .ok none => pure none
      | .error e => throw e
  -- else the history over the clauses with equality (`CertHistE`)
  let sound ← match viaFree with
    | .ok r => pure r
    | .error e1 => match histCheckE nf nc nr snapJ sE with
      | .ok (some true) => pure (some (sE.ctxs.toList.map (rootInfoE nf nc nr)))
      | .ok (some false) => return (false, s!"history check (with equality) failed")
      | .ok none => pure none
      | .error e2 => return (false, s!"history: {e1}; with equality: {e2}")
  compare names (sE.ctxs.toList.map (rootInfoE nf nc nr)) sound qs outJ sE.ctxs.size sE.O.length

end E

/-- The nominal check of `FrontNom` for an equality-free run: the names
`τ n` (the proxy and the units of every context whose core is `{n(x)}` or
empty; the history proves them entailed by `n`), the uniformity clauses
`n(x) ∧ P(x) → ⊥` for every other name, every clause of `Op = O ++ U`
merge-safe, the run closed for `Op` (`check` on the same contexts), and a
root of each proxy without the empty clause (`check_unsat` for `Op`). -/
def nomCheck (nf nc nr : Nat) (snapJ : Json) (s : Snap (Fin nf) (Fin nc) (Fin nr))
    (qs : List (Option Nat)) (infos : List RootInfo) (noms : List (Fin nc))
    (ct : Fin nc → Fin nc → Bool) : Except String Unit := do
  let mut U : Array (OClause (Fin nf) (Fin nc) (Fin nr)) := #[]
  for n in noms do
    let hasRoot := (infos.zip qs).any (fun (c, q) => c.root && q == some n.val && c.core == [some n.val] && !c.bot)
    if !hasRoot then throw s!"no root of the nominal proxy {n.val} without the empty clause"
    let tau := infos.filter (fun c => c.core.all (· == some n.val)) |>.flatMap (·.units)
    for P in List.finRange nc do
      if P != n && !tau.contains P.val then U := U.push (FrontNom.uCl n P)
  let Op := s.O ++ U.toList
  match Op.find? (fun oc => !FrontNom.msB oc) with
  | some _ => throw "a clause is not merge-safe"
  | none => pure ()
  let (s', _) ← decSnap nf nc nr snapJ (some Op)
  if !(s'.check Fin.val Fin.val ct) then throw s!"the run is not closed for the {U.size} uniformity clauses"

/-- The snapshot `s` with ontology `ont` and contexts `ctxs` (lookup tables
rebuilt as in `decSnap`; untrusted, checked by `check`). -/
def withOnt (nf nc nr : Nat) (s : Snap (Fin nf) (Fin nc) (Fin nr))
    (ont : List (OClause (Fin nf) (Fin nc) (Fin nr))) (ctxs : Array (CtxD (Fin nf) (Fin nc) (Fin nr))) :
    Snap (Fin nf) (Fin nc) (Fin nr) := Id.run do
  let oa := ont.toArray
  let mut nthA : Array Bool := Array.replicate nc false
  let mut tbl : Array (Array Nat) := Array.replicate (4 * (nc + nr) + 4) #[]
  let mut pos : Array Nat := #[]
  let mut empties : Array Nat := #[]
  let mut k := 0
  for oc in oa do
    match oc.body, oc.head with
    | [.cx b], [] => nthA := nthA.set! b.val true
    | _, _ => pure ()
    match oc.body with
    | [] => empties := empties.push k; pos := pos.push 0
    | b :: _ =>
      let code := symCode nc nr (osym b)
      pos := pos.push (tbl.getD code #[]).size
      tbl := tbl.modify code (·.push k)
    k := k + 1
  let nthF : Fin nc → Bool := fun b => nthA.getD b.val false
  return ⟨oa, ctxs, s.offer, nthF, fun x => tbl.getD (symCode nc nr x) #[], pos, empties.toList⟩

/-- Indices of the contexts reachable from `start` along successor edges. -/
def reachIdx {α β γ : Type} (ctxs : Array (CtxD α β γ)) (start : List Nat) : Array Nat := Id.run do
  let mut seen : Array Bool := Array.replicate ctxs.size false
  let mut out : Array Nat := #[]
  let mut stack := start
  let fuel := ctxs.foldl (fun a c => a + c.succ.length) 0 + start.length + 1
  for _ in [0:fuel] do
    match stack with
    | [] => break
    | i :: rest =>
      stack := rest
      match ctxs[i]? with
      | some c =>
        if !seen.getD i true then
          seen := seen.set! i true
          out := out.push i
          stack := c.succ.map (·.2) ++ stack
      | none => pure ()
  return out

/-- The query-relative nominal check (`FrontNomQ`), tried when the run is
not closed for the uniformity clauses of `nomCheck`.  For every root `q`
(other than a proxy's): the contexts `S` reachable from `q`, plus those
reachable from the root of every proxy that no context of `S` has in its
core; `τ n` = the units of every context of `S` (without the empty clause)
that has the unit `n(x)`; `Op = O ++` the forcing clauses `n(x) → P(x)`
(`P ∈ τ n`) and the uniformity clauses (`P ∉ τ n`), all merge-safe; the
snapshot of `S` (successor edges renumbered) plus, for each proxy without
a root in `S`, a root copy of a context of `S` with the unit `n(x)` (its y-free clauses
and core atoms, `n(x)` added to the core), is
closed for `Op` (`check`), and every proxy `n` has a root without the
empty clause holding `n(x)` (a copy: in its core, by `check_unsat`; a root of the run: as a
unit, entailed by the history, so `n` unsatisfiable in `Op` would make the
root's core unsatisfiable, against `check_unsat`).  Then `NomOK.of_forcing` holds for `Op`, `check_entails` and
`check_unsat` read `q`'s units (the same clauses as in the run). -/
def nomCheckQ (nf nc nr : Nat) (names : Array String) (s : Snap (Fin nf) (Fin nc) (Fin nr))
    (qs : List (Option Nat)) (noms : List (Fin nc)) (ct : Fin nc → Fin nc → Bool) :
    Except String Unit := do
  let qa := qs.toArray
  let hasUnit (c : CtxD (Fin nf) (Fin nc) (Fin nr)) (n : Fin nc) : Bool :=
    c.S.any (fun l => l.1.isEmpty && l.2 == [.cx n])
  let isBot (c : CtxD (Fin nf) (Fin nc) (Fin nr)) : Bool :=
    c.S.any (fun l => l.1.isEmpty && l.2.isEmpty)
  let inCore (c : CtxD (Fin nf) (Fin nc) (Fin nr)) (n : Fin nc) : Bool := c.core.contains (.cx n)
  let nomRoot (n : Fin nc) : Option Nat :=
    (List.range s.ctxs.size).find? (fun i => match s.ctxs[i]?, qa[i]? with
      | some c, some (some a) => c.root && a == n.val && c.core == [.cx n]
      | _, _ => false)
  let mut checked := 0
  for q in [0:s.ctxs.size] do
    let some cq := s.ctxs[q]? | continue
    let some (some a) := qa[q]? | continue
    if !cq.root || (names.getD a "").startsWith "__nom__" then continue
    let mut S := reachIdx s.ctxs [q]
    -- one `check` per root: bounded work (untrusted budget; refusing is safe)
    if checked * s.ctxs.size > 2000000 then throw "the query-relative check is too large"
    -- one proxy at a time: a proxy reached from an added root needs no root
    for _ in noms do
      let S0 := S
      let present (n : Fin nc) : Bool := S0.any (fun i => match s.ctxs[i]? with
        | some c => hasUnit c n && !isBot c
        | none => false)
      match noms.find? (fun n => !present n) with
      | none => break
      | some n =>
        let some r := nomRoot n | throw s!"no root of the nominal proxy {n.val}"
        for i in reachIdx s.ctxs [r] do
          if !S.contains i then S := S.push i
    -- the renumbered contexts of `S`
    let mut posM : Std.HashMap Nat Nat := {}
    let mut k := 0
    for i in S do
      posM := posM.insert i k
      k := k + 1
    let renum (c : CtxD (Fin nf) (Fin nc) (Fin nr)) : CtxD (Fin nf) (Fin nc) (Fin nr) :=
      { c with succ := c.succ.filterMap (fun e => (posM.get? e.2).map (fun t => (e.1, t))) }
    let mut ctxs : Array (CtxD (Fin nf) (Fin nc) (Fin nr)) := #[]
    for i in S do
      if let some c := s.ctxs[i]? then ctxs := ctxs.push (renum c)
    let mut U : Array (OClause (Fin nf) (Fin nc) (Fin nr)) := #[]
    for n in noms do
      let ns := S.filterMap (fun i => match s.ctxs[i]? with
        | some c => if hasUnit c n && !isBot c then some c else none
        | none => none)
      let tau : List Nat := ns.toList.flatMap (fun c => c.S.filterMap (fun l =>
        if l.1.isEmpty then match l.2 with | [.cx b] => some b.val | _ => none else none))
      for P in List.finRange nc do
        U := U.push (if tau.contains P.val then FrontNom.fCl n P else FrontNom.uCl n P)
      -- a root without the empty clause with `n(x)` in its core, or (a
      -- root of the run, whose units the history proves) as a unit
      let hasRoot := ctxs.any (fun c => c.root && hasUnit c n && !isBot c)
      if !hasRoot then
        -- a root copy of a context with the unit `n(x)`: its y-free clauses,
        -- its y-free core atoms and `n(x)` as core, its successor edges
        match ns[0]? with
        | some c =>
          let c' := renum c
          let core := c.core.filter (fun x => !x.isY)
          ctxs := ctxs.push ⟨c.S.filter (fun l => l.1.isEmpty && l.2.all (fun x => !x.isY)),
            if core.contains (.cx n) then core else core ++ [.cx n], c'.succ, true⟩
        | none => throw s!"no context of the nominal proxy {n.val} for the root of {a}"
    let Op := s.O ++ U.toList
    if Op.any (fun oc => !FrontNom.msB oc) then throw "a clause is not merge-safe"
    let s' := withOnt nf nc nr s Op ctxs
    if !(s'.check Fin.val Fin.val ct) then
      throw s!"the run is not closed for the uniformity clauses, nor for the {U.size} query-relative clauses of the root of {names.getD a ""}"
    checked := checked + 1
  if checked == 0 then throw "no root"

def run (snapJ : Json) (outJ : Option Json) : Except String (Bool × String × String) := do
  let nf := (← getNat snapJ "function_count") + 1
  let nc ← getNat snapJ "concept_count"
  let nr ← getNat snapJ "role_count"
  let names ← (← getArr snapJ "concept_names").mapM (·.getStr?)
  if (← getNat snapJ "pending_messages") != 0 then throw "pending messages"
  if (← (← snapJ.getObjVal? "message_truncated").getBool?) then throw "message cap truncated"
  if ← hasEq snapJ then
    let (a, b) ← runE nf nc nr snapJ outJ
    return (a, b, if names.any (·.startsWith "__nom__") then "a run with equality" else "")
  let (s, qs) ← decSnap nf nc nr snapJ
  let ct ← concTie nc snapJ
  let ok := s.check Fin.val Fin.val ct
  if !ok then return (false, "closure or shape check failed", "")
  let sound ← match histCheck nf nc nr snapJ s with
    | .ok (some true) => pure (some (s.ctxs.toList.map (rootInfo nf nc nr)))
    | .ok (some false) => return (false, "history check failed", "")
    | .ok none => pure none
    | .error e => return (false, s!"history: {e}", "")
  let (ok, msg) ← compare names (s.ctxs.toList.map (rootInfo nf nc nr)) sound qs outJ s.ctxs.size s.O.length
  -- nominal proxies (`FrontNom`): read only by the frontend half
  let noms := (List.finRange nc).filter (fun i => (names.getD i.val "").startsWith "__nom__")
  if noms.isEmpty then return (ok, msg, "")
  -- an "inconsistent" answer: a proxy root with the empty clause
  -- (`FrontNom.front_inconsistentNom`, with the frontend half)
  let answerIncons : Bool := match outJ with
    | some o => (o.getObjVal? "inconsistent" >>= (·.getBool?)).toOption == some true
    | none => false
  if answerIncons then
    let infos := s.ctxs.toList.map (rootInfo nf nc nr)
    let bad := noms.find? (fun n => (infos.zip qs).any (fun (c, q) =>
      c.root && q == some n.val && c.core == [some n.val] && c.bot))
    return match bad with
      | some n => (ok, msg, if ok && sound.isSome then s!"inconsistent:{n.val}" else "the run is not checked with its history")
      | none => (false, "an inconsistent answer without an unsatisfiable nominal proxy", "")
  let nst := if !ok || sound.isNone then "the run is not checked with its history" else
    match nomCheck nf nc nr snapJ s qs (s.ctxs.toList.map (rootInfo nf nc nr)) noms ct with
    | .ok () => ""
    | .error e =>
      if (e.splitOn "not closed").length > 1 then
        match nomCheckQ nf nc nr names s qs noms ct with
        | .ok () => ""
        | .error e2 => e2
      else e
  return (ok, msg, nst)


/-! ## The frontend half (`FrontCheck.frontOK`)

Decoding of the frontend's DL source (`front.json`: the ontology as the
clausifier received it, the RBox rows and the definers table) is trusted
like the snapshot decoding: it fixes what the theorem is about.  The definer
concepts `psi`, the Skolem owners and both hint tables are untrusted. -/

section Front
open ContextCalculus.CBAlg.FrontCheck
variable (nf nc nr : Nat)

abbrev FDC := DC (Fin nc) (Fin nr)
abbrev FGC := GC (Fin nc) (Fin nr)

structure FNames where
  con : Std.HashMap String (Fin nc)
  rol : Std.HashMap String (Fin nr)
  /-- the loop concept `σ R` of each role with loops (`FrontSelfN`; empty
  when the run has no loop) -/
  self : Std.HashMap Nat (Fin nc) := {}

variable {nf nc nr}

def fCon (m : FNames nc nr) (a : String) : Except String (Fin nc) :=
  match m.con[a]? with
  | some c => pure c
  | none => throw s!"source concept {a} not in the clause signature"

def fRolName (m : FNames nc nr) (r : String) : Except String (Fin nr) :=
  match m.rol[r]? with
  | some c => pure c
  | none => throw s!"source role {r} not in the clause signature"

def fRole (m : FNames nc nr) (j : Json) : Except String (DR (Fin nr)) := do
  match j.getObjVal? "Name" with
  | .ok v => return .nm (← fRolName m (← v.getStr?))
  | .error _ => match j.getObjVal? "Inverse" with
    | .ok v => return .iv (← fRolName m (← v.getStr?))
    | .error _ => throw s!"unsupported role {j.compress}"

/-- Source concepts over any name decoding (`fc` for concept names, `fr` for
roles). -/
partial def fGCg {C R : Type} (fc : String → Except String C) (fr : Json → Except String (DR R))
    (j : Json) (fs : Json → Except String C := fun _ => throw "unsupported source concept HasSelf") :
    Except String (GC C R) := do
  match j with
  | .str "Top" => return .top
  | .str "Bottom" => return .bot
  | _ =>
  let obj ← j.getObj?
  match obj.toArray.toList with
  | [⟨"Name", v⟩] => return .atom (← fc (← v.getStr?))
  -- `{o}` is the proxy name `__nom__o`, read with the nominal semantics
  -- (`FrontNom.NomS`); `frontRun` accepts it only after `nomCheck`
  | [⟨"Nominal", v⟩] => return .atom (← fc ("__nom__" ++ (← v.getStr?)))
  -- `∃R.Self` is the atom of the loop concept `σ R`, read with the loop
  -- semantics (`FrontSelfN.selfDI`); only in a run with loops
  | [⟨"HasSelf", v⟩] => return .atom (← fs v)
  | [⟨"Not", v⟩] => return .not (← fGCg fc fr v fs)
  | [⟨"And", v⟩] =>
    let cs ← (← v.getArr?).toList.mapM (fun x => fGCg fc fr x fs)
    return match cs.reverse with
      | [] => .top
      | c :: rest => rest.foldl (fun acc d => .and d acc) c
  | [⟨"Or", v⟩] =>
    let cs ← (← v.getArr?).toList.mapM (fun x => fGCg fc fr x fs)
    return match cs.reverse with
      | [] => .bot
      | c :: rest => rest.foldl (fun acc d => .or d acc) c
  | [⟨"Exists", v⟩] =>
    let a ← v.getArr?
    if h : a.size = 2 then return .ex (← fr a[0]) (← fGCg fc fr a[1] fs) else throw "Exists arity"
  | [⟨"Forall", v⟩] =>
    let a ← v.getArr?
    if h : a.size = 2 then return .all (← fr a[0]) (← fGCg fc fr a[1] fs) else throw "Forall arity"
  | [⟨"AtLeast", v⟩] =>
    -- `≥1 R.C` is `∃R.C`; other numbers are refused
    let a ← v.getArr?
    if h : a.size = 3 then
      if (← a[0].getNat?) == 1 then return .ex (← fr a[1]) (← fGCg fc fr a[2] fs)
      else throw "unsupported source concept AtLeast n > 1"
    else throw "AtLeast arity"
  | [⟨k, _⟩] => throw s!"unsupported source concept {k}"
  | _ => throw s!"bad source concept {j.compress}"

/-- The loop concept of a role (`∃R⁻.Self` has the loops of `R`). -/
def fSelf (m : FNames nc nr) (j : Json) : Except String (Fin nc) := do
  let r := match ← fRole m j with
    | .nm r => r
    | .iv r => r
  match m.self[r.val]? with
  | some c => return c
  | none => throw "unsupported source concept HasSelf (no loop concept)"

def fGC (m : FNames nc nr) (j : Json) : Except String (FGC nc nr) := fGCg (fCon m) (fRole m) j (fSelf m)

/-- ABox names: a name of the clause signature is the source name (`inl`),
any other name is an extra name of the ABox (`inr`, its string). -/
def aCon (m : FNames nc nr) (a : String) : Except String (Fin nc ⊕ String) :=
  pure (match m.con[a]? with | some c => .inl c | none => .inr a)

def aRolName (m : FNames nc nr) (r : String) : Fin nr ⊕ String :=
  match m.rol[r]? with | some c => .inl c | none => .inr r

def aRole (m : FNames nc nr) (j : Json) : Except String (DR (Fin nr ⊕ String)) := do
  match j.getObjVal? "Name" with
  | .ok v => return .nm (aRolName m (← v.getStr?))
  | .error _ => match j.getObjVal? "Inverse" with
    | .ok v => return .iv (aRolName m (← v.getStr?))
    | .error _ => throw s!"unsupported role {j.compress}"

abbrev FABox (nc nr : Nat) := FrontCheck.ABoxS (Fin nc) (Fin nr) String String String

/-- The ABox of the source (trusted decoding): class assertions `["ca", C, a]`
and role assertions `["ra", r, a, b]`; any other ABox axiom is refused, and
so is a source with data-property assertions. -/
def fABox (m : FNames nc nr) (fj : Json) : Except String (FABox nc nr) := do
  let src ← fj.getObjVal? "source"
  match src.getObjVal? "data_assertions" with
  | .ok v => if (← v.getNat?) != 0 then throw "unsupported source: data-property assertions"
  | .error _ => pure ()
  let mut cas : Array (GC (Fin nc ⊕ String) (Fin nr ⊕ String) × String) := #[]
  let mut ras : Array ((Fin nr ⊕ String) × String × String) := #[]
  for ax in ← getArr src "axioms" do
    let a ← ax.getArr?
    match (← (a[0]!).getStr?) with
    | "ca" =>
      if a.size != 3 then throw "class assertion arity"
      cas := cas.push (← fGCg (aCon m) (aRole m) a[1]!, ← a[2]!.getStr?)
    | "ra" =>
      if a.size != 4 then throw "role assertion arity"
      ras := ras.push (aRolName m (← a[1]!.getStr?), ← a[2]!.getStr?, ← a[3]!.getStr?)
    | _ => pure ()
  return ⟨cas.toList, ras.toList⟩

/-- The second witness (`FrontCheckA.atomic_consistent`): no role assertion,
class assertions of names only, and per individual a picked source name that
is a root of the run, not published unsatisfiable and published below every
other source name asserted of it.  The published rows of roots are exactly
the entailed superclasses (both halves of the CB check), and the frontend
half carries them to the source TBox (`front_entails*`, `front_unsat*`). -/
def atomicOK (names : Array String) (roots : Std.HashSet String)
    (pub : Std.HashMap String (Array String)) (psi : Fin nc → Bool) (Ab : FABox nc nr) : Bool := Id.run do
  if !Ab.ras.isEmpty || Ab.cas.isEmpty then return false
  let mut byInd : Std.HashMap String (Array (Fin nc)) := {}
  for p in Ab.cas do
    match p.1 with
    | .atom (.inl a) => byInd := byInd.insert p.2 ((byInd.getD p.2 #[]).push a)
    | .atom (.inr _) => byInd := byInd.insert p.2 (byInd.getD p.2 #[])
    | _ => return false
  let good := fun (n : Fin nc) => roots.contains (names.getD n.val "") && !psi n &&
    !((pub.getD (names.getD n.val "") #[]).contains "owl:Nothing")
  -- a satisfiable root for individuals with extra names only
  let anyGood := (List.finRange nc).any good
  for (_, ns) in byInd.toList do
    if ns.isEmpty then
      if !anyGood then return false
    else if !(ns.any fun n => good n && ns.all fun m => m == n ||
        (pub.getD (names.getD n.val "") #[]).contains (names.getD m.val "")) then
      return false
  return true

/-- The ABox witness check at an accepting frontend check: `FrontCheckA.posAB`
on the source axioms `S` of the accepted input, else the atomic witness. -/
def aboxGate (S : Array (GAx (Fin nc) (Fin nr))) (Ab : FABox nc nr) (atomic : Bool) (msg : String) : Bool × String :=
  if Ab.cas.isEmpty && Ab.ras.isEmpty then (true, msg)
  else if FrontCheck.posAB S.toList Ab then
    (true, msg ++ s!", abox {Ab.cas.length} class and {Ab.ras.length} role assertions, consistent (one-point model)")
  else if atomic then
    (true, msg ++ s!", abox {Ab.cas.length} class assertions, consistent (atomic witness)")
  else (false, "front checked false: abox without a consistency witness (source not positive, and not atomic)")

/-- The source axioms (concept and role inclusions) and the functional
roles (`.iv r` for an inverse-functional `r`). -/
def fSource (m : FNames nc nr) (fj : Json) :
    Except String (Array (GAx (Fin nc) (Fin nr)) × List (DR (Fin nr)) × List (Fin nr) ×
      List (FGC nc nr × DR (Fin nr) × FGC nc nr × Nat) × List (Fin nr × Fin nr × Fin nr) ×
      List (FGC nc nr × DR (Fin nr) × FGC nc nr × Nat)) := do
  let src ← fj.getObjVal? "source"
  match src.getObjVal? "dropped" with
  | .ok d => match d.getObj? with
    | .ok o => if o.size != 0 then throw s!"the parser dropped source axioms: {d.compress}"
    | .error _ => pure ()
  | .error _ => pure ()
  let mut out : Array (GAx (Fin nc) (Fin nr)) := #[]
  let mut fs : Array (DR (Fin nr)) := #[]
  let mut ts : Array (Fin nr) := #[]
  let mut lq : Array (FGC nc nr × DR (Fin nr) × FGC nc nr × Nat) := #[]
  let mut lg : Array (FGC nc nr × DR (Fin nr) × FGC nc nr × Nat) := #[]
  let mut invOut : Array (String × String) := #[]
  let mut ch : Array (Fin nr × Fin nr × Fin nr) := #[]
  for ax in ← getArr src "axioms" do
    let a ← ax.getArr?
    let kind ← (a[0]!).getStr?
    match kind with
    | "sub" =>
      -- `A ⊑ ≤1 R.C` (also as a conjunct of the right side) becomes a constraint
      let rhs := a[2]!
      let conjs : List Json := match rhs.getObjVal? "And" with
        | .ok (.arr xs) => xs.toList
        | _ => [rhs]
      let isAM := fun (j : Json) => (j.getObjVal? "AtMost").toOption.isSome
      -- `≥n R.C` with `n > 1` as a conjunct of a right side is a constraint too
      let isAL := fun (j : Json) => match j.getObjVal? "AtLeast" with
        | .ok (.arr v) => v.size == 3 && (match v[0]!.getNat? with | .ok n => n > 1 | .error _ => false)
        | _ => false
      if conjs.any isAM || conjs.any isAL then
        let lhs ← fGC m a[1]!
        let mut rest : List (FGC nc nr) := []
        for cj in conjs do
          if isAM cj then
            let v ← (← cj.getObjVal? "AtMost").getArr?
            if v.size != 3 then throw "AtMost arity"
            let n ← v[0]!.getNat?
            if n == 0 then throw "unsupported source concept AtMost 0"
            lq := lq.push (lhs, ← fRole m v[1]!, ← fGC m v[2]!, n)
          else if isAL cj then
            let v ← (← cj.getObjVal? "AtLeast").getArr?
            lg := lg.push (lhs, ← fRole m v[1]!, ← fGC m v[2]!, ← v[0]!.getNat?)
          else rest := rest ++ [← fGC m cj]
        match rest.reverse with
        | [] => pure ()
        | c :: cs => out := out.push (.sub lhs (cs.foldl (fun acc d => .and d acc) c))
      else out := out.push (.sub (← fGC m a[1]!) (← fGC m rhs))
    | "equiv" =>
      let c ← fGC m a[1]!; let d ← fGC m a[2]!
      out := (out.push (.sub c d)).push (.sub d c)
    | "disjoint" =>
      let c ← fGC m a[1]!; let d ← fGC m a[2]!
      out := out.push (.sub (.and c d) .bot)
    | "rsub" =>
      out := out.push (.rsub (.nm (← fRolName m (← a[1]!.getStr?))) (.nm (← fRolName m (← a[2]!.getStr?))))
    | "inverse" =>
      let rn ← a[1]!.getStr?; let tn ← a[2]!.getStr?
      if m.rol.contains rn && m.rol.contains tn then
        let r ← fRolName m rn; let t ← fRolName m tn
        out := (out.push (.rsub (.nm r) (.iv t))).push (.rsub (.iv t) (.nm r))
      else
        -- a role outside the clause signature, read as the converse of its partner;
        -- any other mention of it is refused (`fRolName`), a second partner too
        let (o, p) := if m.rol.contains rn then (tn, rn) else (rn, tn)
        match invOut.find? (·.1 == o) with
        | some (_, p') => if p' != p then throw s!"role {o} outside the clause signature has two inverses"
        | none => invOut := invOut.push (o, p)
    | "symmetric" =>
      -- as `transitive`: a role outside the clause signature is otherwise unused
      let rn ← a[1]!.getStr?
      if m.rol.contains rn then
        let r ← fRolName m rn
        out := out.push (.rsub (.nm r) (.iv r))
    | "functional" => fs := fs.push (.nm (← fRolName m (← a[1]!.getStr?)))
    | "inverse-functional" => fs := fs.push (.iv (← fRolName m (← a[1]!.getStr?)))
    | "chain" =>
      -- a chain into a role outside the clause signature: that role is otherwise
      -- mentioned only by `symmetric`/`transitive` (anything else is refused), so
      -- reading it as the full relation satisfies all of them
      let sup ← a[2]!.getStr?
      if m.rol.contains sup then
        let ops ← a[1]!.getArr?
        if ops.size != 2 then throw "unsupported source axiom chain of length ≠ 2"
        ch := ch.push (← fRolName m (← ops[0]!.getStr?), ← fRolName m (← ops[1]!.getStr?), ← fRolName m sup)
    | "transitive" =>
      -- a role outside the clause signature: any other mention of it is refused
      -- below (`fRolName`), so its transitivity constrains nothing
      let rn ← a[1]!.getStr?
      if m.rol.contains rn then ts := ts.push (← fRolName m rn)
    | "ca" | "ra" => pure ()  -- the ABox, decoded by `fABox`
    -- `Reflexive(R)` is `⊤ ⊑ ∃R.Self`, `Irreflexive(R)` is `∃R.Self ⊑ ⊥`
    | "reflexive" => out := out.push (.sub .top (.atom (← fSelf m (match a[1]! with | .str n => Json.mkObj [("Name", .str n)] | j => j))))
    | "irreflexive" => out := out.push (.sub (.atom (← fSelf m (match a[1]! with | .str n => Json.mkObj [("Name", .str n)] | j => j))) .bot)
    | k => throw s!"unsupported source axiom {k}"
  for row in ← getArr fj "rbox" do
    let a ← row.getArr?
    let k ← (a[0]!).getStr?
    match k with
    | "subrole" =>
      out := out.push (.rsub (.nm (← fRolName m (← a[1]!.getStr?))) (.nm (← fRolName m (← a[2]!.getStr?))))
    | "inverse" =>
      let rn ← a[1]!.getStr?; let tn ← a[2]!.getStr?
      if m.rol.contains rn && m.rol.contains tn then
        let r ← fRolName m rn; let t ← fRolName m tn
        out := (out.push (.rsub (.nm r) (.iv t))).push (.rsub (.iv t) (.nm r))
      else
        let (o, p) := if m.rol.contains rn then (tn, rn) else (rn, tn)
        match invOut.find? (·.1 == o) with
        | some (_, p') => if p' != p then throw s!"role {o} outside the clause signature has two inverses"
        | none => invOut := invOut.push (o, p)
    | "domain" =>
      out := out.push (.sub (.ex (.nm (← fRolName m (← a[1]!.getStr?))) .top) (.atom (← fCon m (← a[2]!.getStr?))))
    | "range" =>
      out := out.push (.sub .top (.all (.nm (← fRolName m (← a[1]!.getStr?))) (.atom (← fCon m (← a[2]!.getStr?)))))
    | "transitive" =>
      let rn ← a[1]!.getStr?
      if m.rol.contains rn then ts := ts.push (← fRolName m rn)
    | "chain" =>
      if m.rol.contains (← a[a.size - 1]!.getStr?) then
        if a.size != 4 then throw "unsupported RBox row chain of length ≠ 2"
        ch := ch.push (← fRolName m (← a[1]!.getStr?), ← fRolName m (← a[2]!.getStr?), ← fRolName m (← a[3]!.getStr?))
    | "fenced" =>
      if (← a[1]!.getStr?) == "symmetric-role" then
        let rn ← a[2]!.getStr?
        if m.rol.contains rn then
          let r ← fRolName m rn
          out := out.push (.rsub (.nm r) (.iv r))
      else
        -- a diagnostic row: accepted only when the source axioms hold the axiom itself
        let why ← a[1]!.getStr?
        let txt ← a[2]!.getStr?
        -- the role's local name: the first `Atom("<…>")`, after its last `#` or `/`
        let inner := ((txt.splitOn "Atom(\"<").getD 1 "").splitOn ">" |>.headD ""
        let iri := if inner.contains '#' then ((inner.splitOn "#").getLast?.getD "")
          else ((inner.splitOn "/").getLast?.getD "")
        let axs ← getArr src "axioms"
        let has (f : Array Json → Bool) : Bool := axs.any (fun x => match x.getArr? with
          | .ok xs => f xs
          | .error _ => false)
        let nameIs (j : Json) : Bool := match j.getObjVal? "Name" with
          | .ok (.str n) => n == iri
          | _ => false
        let ok := match why with
          | "complex-domain" => has (fun xs => xs.size == 3 && xs[0]! == Json.str "sub" &&
              (match xs[1]!.getObjVal? "Exists" with
                | .ok (.arr e) => e.size == 2 && nameIs e[0]! && e[1]! == Json.str "Top"
                | _ => false))
          | "complex-range" => has (fun xs => xs.size == 3 && xs[0]! == Json.str "sub" &&
              xs[1]! == Json.str "Top" && (match xs[2]!.getObjVal? "Forall" with
                | .ok (.arr e) => e.size == 2 && nameIs e[0]!
                | _ => false))
          | "inverse-functional" => has (fun xs => xs.size == 2 &&
              xs[0]! == Json.str "inverse-functional" && xs[1]! == Json.str txt)
          -- (ir)reflexivity: the source axiom itself is decoded above
          | "reflexivity" => has (fun xs => xs.size == 2 &&
              xs[0]! == Json.str "reflexive" && xs[1]! == Json.str txt)
          | "irreflexivity" => has (fun xs => xs.size == 2 &&
              xs[0]! == Json.str "irreflexive" && xs[1]! == Json.str txt)
          | _ => false
        if !ok || iri.isEmpty && !(why == "inverse-functional" || why == "reflexivity" || why == "irreflexivity") then
          throw s!"unsupported RBox row fenced {why}"
    | k => throw s!"unsupported RBox row {k}"
  -- a role read as the converse of its partner must not also be read as the full relation
  for (o, _) in invOut do
    for ax in (← getArr src "axioms") ++ (← getArr fj "rbox") do
      let xs ← ax.getArr?
      let k ← (xs[0]!).getStr?
      if (k == "symmetric" || k == "transitive" || k == "chain") && xs.any (· == Json.str o) then
        throw s!"role {o} outside the clause signature is an inverse and {k}"
  return (out, fs.toList.eraseDups, ts.toList.eraseDups, lq.toList, ch.toList.eraseDups, lg.toList)

/-- Definer concepts by unfolding the definers table (untrusted). -/
def fPsi (m : FNames nc nr) (names : Array String) (fj : Json)
    (pre : Std.HashMap String (FDC nc nr) := {}) : Except String (Array (Option (FDC nc nr))) := do
  let defs ← match fj.getObjVal? "definers" with
    | .ok v => v.getArr?
    | .error _ => pure #[]
  let mut tbl : Std.HashMap String Json := {}
  for d in defs do tbl := tbl.insert (← (← d.getObjVal? "marker").getStr?) d
  let mut memo : Std.HashMap String (FDC nc nr) := pre
  -- definitions in table order; an operand defined later is unfolded on demand
  let rec go (fuel : Nat) (memo : Std.HashMap String (FDC nc nr)) (mk : String) :
      Except String (FDC nc nr × Std.HashMap String (FDC nc nr)) := do
    match memo[mk]? with
    | some c => return (c, memo)
    | none =>
    match fuel with
    | 0 => throw "definers too deep or cyclic"
    | fuel + 1 =>
    match tbl[mk]? with
    | none => return (.atom (← fCon m mk), memo)
    | some d =>
      let kind ← (← d.getObjVal? "kind").getStr?
      let ops ← match d.getObjVal? "operands" with
        | .ok v => do (← v.getArr?).toList.mapM (·.getStr?)
        | .error _ => pure []
      let mut memo := memo
      let mut cs : List (FDC nc nr) := []
      for o in ops do
        let (c, memo') ← go fuel memo o
        memo := memo'; cs := cs ++ [c]
      let role : Except String (DR (Fin nr)) := do
        let r ← (← d.getObjVal? "role").getStr?
        return .nm (← fRolName m r)
      let c : FDC nc nr ← match kind, cs with
        | "top", _ => pure .top
        | "bottom", _ => pure .bot
        | "not", [c] => pure (neg c)
        | "and", xs => pure (conj xs)
        | "or", xs => pure (disj xs)
        | "exists", [c] => do let r ← role; pure (DC.ex r c)
        | "at-least", [c] => do
          let n ← (← d.getObjVal? "n").getNat?
          if n == 1 then let r ← role; pure (DC.ex r c) else throw "at-least n > 1"
        | "forall", [c] => do let r ← role; pure (DC.all r c)
        | "self-restriction", [] => do
          let r ← (← d.getObjVal? "role").getStr?
          pure (DC.atom (← fSelf m (Json.mkObj [("Name", Json.str r)])))
        | "not-self", [] => do
          let r ← (← d.getObjVal? "role").getStr?
          pure (DC.natom (← fSelf m (Json.mkObj [("Name", Json.str r)])))
        | k, _ => throw s!"definer kind {k}"
      return (c, memo.insert mk c)
  let mut out : Array (Option (FDC nc nr)) := Array.replicate nc none
  for h : i in [0:names.size] do
    let n := names[i]
    if tbl.contains n then
      match go (defs.size + 1) memo n with
      | .ok (c, memo') => memo := memo'; out := out.set! i (some c)
      | .error _ => pure ()
  return out

/-- Concept names in a formula (including fillers). -/
def namesOf : FDC nc nr → List (Fin nc)
  | .atom a => [a]
  | .natom a => [a]
  | .and c e => namesOf c ++ namesOf e
  | .or c e => namesOf c ++ namesOf e
  | .ex _ c => namesOf c
  | .all _ c => namesOf c
  | _ => []

def subterms : FDC nc nr → List (FDC nc nr)
  | .and c e => .and c e :: (subterms c ++ subterms e)
  | .or c e => .or c e :: (subterms c ++ subterms e)
  | .ex r c => .ex r c :: subterms c
  | .all r c => .all r c :: subterms c
  | c => [c]

/-- The `∃` atoms of a formula and of its fillers (`∀R.C` as `∃R.¬C`). -/
def exAtoms : FDC nc nr → List (FDC nc nr)
  | .and c e => exAtoms c ++ exAtoms e
  | .or c e => exAtoms c ++ exAtoms e
  | .ex r c => .ex r c :: exAtoms c
  | .all r c => .ex r (neg c) :: exAtoms c
  | _ => []

/-- Subformulas outside the fillers of `∃`/`∀`. -/
def xsubs : FDC nc nr → List (FDC nc nr)
  | .and c e => .and c e :: (xsubs c ++ xsubs e)
  | .or c e => .or c e :: (xsubs c ++ xsubs e)
  | c => [c]

/-- Subformulas outside fillers, and those of the fillers one level down. -/
def nearSubs (c : FDC nc nr) : List (FDC nc nr) :=
  let xs := xsubs c
  xs ++ xs.flatMap fun t => match t with
    | .ex _ f => xsubs f ++ xsubs (neg f)
    | .all _ f => xsubs f ++ xsubs (neg f)
    | _ => []

def gnames : FGC nc nr → List (Fin nc)
  | .atom a => [a]
  | .not c => gnames c
  | .and c e => gnames c ++ gnames e
  | .or c e => gnames c ++ gnames e
  | .ex _ c => gnames c
  | .all _ c => gnames c
  | _ => []

def clSyms (oc : OClause (Fin nf) (Fin nc) (Fin nr)) : List (Fin nc) :=
  (oc.body ++ oc.head).filterMap fun a => match a with
    | .cx b => some b
    | .cn b _ => some b
    | _ => none

def frontFuel : Nat := 4

/-- Build the frontend check's input with its untrusted hints. -/
def frontIn (S : Array (GAx (Fin nc) (Fin nr))) (O : Array (OClause (Fin nf) (Fin nc) (Fin nr)))
    (psiA : Array (Option (FDC nc nr))) (isTr : Fin nc → Bool := fun _ => false)
    (skip : Fin nc → Bool := fun _ => false) :
    FIn (Fin nf) (Fin nc) (Fin nr) := Id.run do
  let psi : Fin nc → Option (FDC nc nr) := fun c => psiA.getD c.val none
  -- Skolem owners
  let mut ownA : Array (Option (Fin nc × DR (Fin nr) × FDC nc nr)) := Array.replicate nf none
  for oc in O do
    match skHead oc with
    | some (s, R, g) =>
      match psi s with
      | some (.ex R' G) => if R' == R then ownA := ownA.set! g.val (some (s, R, G))
      | _ => pure ()
    | none => pure ()
  let owner : Fin nf → Option (Fin nc × DR (Fin nr) × FDC nc nr) := fun g => ownA.getD g.val none
  -- axiom index by concept name and by `∃` atom
  let mut byName : Std.HashMap Nat (Array Nat) := {}
  let mut byEx : Std.HashMap (FDC nc nr) (Array Nat) := {}
  let mut rsubs : Array Nat := #[]
  for h : k in [0:S.size] do
    match S[k] with
    | .sub c e =>
      for a in (gnames c ++ gnames e).eraseDups do
        byName := byName.insert a.val ((byName.getD a.val #[]).push k)
      for t in (exAtoms (axForm c e) ++ exAtoms (nnf true c) ++ exAtoms (nnf false e)).eraseDups do
        byEx := byEx.insert t ((byEx.getD t #[]).push k)
    | .rsub _ _ => rsubs := rsubs.push k
  -- soundness hints: per clause, one justifying axiom
  let mut shint : Array (List Nat) := #[]
  let mut sfuel : Array Nat := #[]
  for oc in O do
    match shapeOf oc with
    | some x =>
      let φ := form (psiC psi) x
      if ent 2 [] φ then shint := shint.push []; sfuel := sfuel.push 2
      else if ent frontFuel [] φ then shint := shint.push []; sfuel := sfuel.push frontFuel
      else
        -- candidates ranked by the number of shared names
        let ns := (namesOf φ).eraseDups
        let mut cnt : Std.HashMap Nat Nat := {}
        for a in ns do
          for k in byName.getD a.val #[] do cnt := cnt.insert k (cnt.getD k 0 + 1)
        for t in (exAtoms φ).eraseDups do
          for k in byEx.getD t #[] do cnt := cnt.insert k (cnt.getD k 0 + 100)
        let cands := (cnt.toList.toArray.qsort (fun x y => x.2 > y.2 || (x.2 == y.2 && x.1 < y.1))).toList.map (·.1)
        match (cands.take 16).find? (fun k => ent 3 (axF S [k]) φ) with
        | some k => shint := shint.push [k]; sfuel := sfuel.push 3
        | none => shint := shint.push []; sfuel := sfuel.push 0
    | none => shint := shint.push rsubs.toList; sfuel := sfuel.push frontFuel
  -- completeness hints: per axiom, the facts over its symbols
  let mut psiIdx : Std.HashMap (FDC nc nr) (Array (Fin nc)) := {}
  for h : i in [0:psiA.size] do
    match psiA[i] with
    | some c => if hi : i < nc then
        if !isTr ⟨i, hi⟩ && !skip ⟨i, hi⟩ then
          psiIdx := psiIdx.insert c ((psiIdx.getD c #[]).push ⟨i, hi⟩)
          -- the definers table may list the operands of `⊓`/`⊔` in another order
          let c' : FDC nc nr := match c with
            | .and a b => .and b a
            | .or a b => .or b a
            | c => c
          if c' != c then psiIdx := psiIdx.insert c' ((psiIdx.getD c' #[]).push ⟨i, hi⟩)
    | none => pure ()
  let mut bySym : Std.HashMap Nat (Array Nat) := {}
  let mut skOf : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut rincs : Array Nat := #[]
  for h : i in [0:O.size] do
    let oc := O[i]
    for a in (clSyms oc).eraseDups do
      bySym := bySym.insert a.val ((bySym.getD a.val #[]).push i)
    match skConc oc with
    | some (s, _, g) => skOf := skOf.insert (s.val, g.val) ((skOf.getD (s.val, g.val) #[]).push i)
    | none => pure ()
    if (rinc oc).isSome then rincs := rincs.push i
  -- symbols of a set of formulas: names, and markers of their subformulas
  let symsOf := fun (fs : List (FDC nc nr)) (ns : List (Fin nc)) => Id.run do
    let mut syms : Std.HashSet Nat := {}
    for a in ns do syms := syms.insert a.val
    for f in fs do
      for a in namesOf f do syms := syms.insert a.val
      for t in subterms f do
        for q in psiIdx.getD t #[] do syms := syms.insert q.val
        for q in psiIdx.getD (neg t) #[] do syms := syms.insert q.val
    return syms
  -- facts of the clauses whose symbols all lie in `syms`
  let factsOver := fun (syms : Std.HashSet Nat) => Id.run do
    let mut facts : Array (FSrc × FDC nc nr) := #[]
    let mut seen : Std.HashSet Nat := {}
    for a in syms.toList do
      for i in bySym.getD a #[] do
        if !seen.contains i then
          seen := seen.insert i
          let some oc := O[i]? | continue
          if (clSyms oc).all (fun b => syms.contains b.val) then
            let src : Option FSrc := if (shapeOf oc).isSome then some (.cl i)
              else match skHead oc with
                | some (s, _, g) => some (.sk i (skOf.getD (s.val, g.val) #[]).toList)
                | none => none
            match src with
            | some src => match factOf O src with
              | some φ => facts := facts.push (src, φ)
              | none => pure ()
            | none => pure ()
    return facts.toList
  -- lemmas: each definer below and above its concept, smaller concepts first
  let markers := ((List.range nc).filterMap fun q =>
    if h : q < nc then (psiA.getD q none).map (fun c => ((⟨q, h⟩ : Fin nc), c)) else none).toArray
  let dsz : FDC nc nr → Nat := fun c => (subterms c).length
  let markers := markers.qsort (fun x y => dsz x.2 < dsz y.2)
  let mut lem : Array (FDC nc nr × List FSrc × Nat) := #[]
  let mut lemOf : Std.HashMap Nat (List Nat) := {}
  let mut done : Std.HashSet (Nat × Bool) := {}
  -- `__trans__` markers `P = ∃T.G`: `∃T.G ⊑ P` from the first marker clause,
  -- `∃T.G ⊑ Q` for the definer `Q = ∃T.G` from `P(x) → Q(x)`; no `P ⊑ ∃T.G`
  for (q, c) in markers do
    if !isTr q then continue
    done := (done.insert (q.val, true)).insert (q.val, false)
    let m1 := (List.range O.size).find? fun i => match O[i]? with
      | some oc => oc.head == [.cx q] && !(oc.body.contains (.cn q (.z 0))) &&
          ent 3 (match factOf O (.cl i) with | some φ => [φ] | none => []) (.or (neg c) (.atom q))
      | none => false
    match m1 with
    | none => pure ()
    | some i1 =>
      let jP := lem.size
      lem := lem.push (.or (neg c) (.atom q), [.cl i1], 3)
      lemOf := lemOf.insert q.val (jP :: lemOf.getD q.val [])
      for q' in psiIdx.getD c #[] do
        if q' == q || isTr q' then continue
        let m3 := (List.range O.size).find? fun i => match O[i]? with
          | some oc => oc.body == [.cx q] && oc.head == [.cx q']
          | none => false
        match m3 with
        | some i3 =>
          lemOf := lemOf.insert q'.val (lem.size :: lemOf.getD q'.val [])
          lem := lem.push (.or (neg c) (.atom q'), [.lem jP, .cl i3], 3)
        | none => pure ()
  for _round in [0:3] do
    for (q, c) in markers do
      if skip q then continue
      for up in [true, false] do
        if done.contains (q.val, up) then continue
        let φ : FDC nc nr := if up then .or (.natom q) c else .or (neg c) (.atom q)
        let syms := symsOf [c] [q]
        let facts := (factsOver syms).filter fun (src, _) => match src with
          | .cl i => match O[i]? with | some oc => (clSyms oc).contains q | none => false
          | .sk i _ => match O[i]? >>= skHead with | some (s, _, _) => s == q | none => false
          | .lem _ => false
        -- lemmas of the definers one level down
        let near := (nearSubs c).flatMap fun t => (psiIdx.getD t #[]).toList ++ (psiIdx.getD (neg t) #[]).toList
        let lems := near.eraseDups.flatMap fun x => if x == q then [] else lemOf.getD x.val []
        let srcs := facts.map (·.1) ++ lems.map FSrc.lem
        let fs := facts.map (·.2) ++ lems.filterMap fun j => (lem[j]?).map (·.1)
        if ent 3 fs φ then
          lemOf := lemOf.insert q.val (lem.size :: lemOf.getD q.val [])
          lem := lem.push (φ, srcs, 3)
          done := done.insert (q.val, up)
  let mut chint : Array (List FSrc) := #[]
  let mut cfuel : Array Nat := #[]
  for ax in S do
    match ax with
    | .sub c e =>
      let f := axForm c e
      let syms := symsOf [f, nnf true c, nnf false e] (gnames c ++ gnames e)
      let withF := factsOver syms
      let lems := (syms.toList.flatMap fun x => lemOf.getD x []).map fun j =>
        (FSrc.lem j, ((lem[j]?).map (·.1)).getD .top)
      -- the smallest tier of facts that entails the axiom
      let goalAt := atomsOf f
      let mAt : List (FDC nc nr) := syms.toList.filterMap fun q =>
        if h : q < nc then (if (psiA.getD q none).isSome then some (.atom ⟨q, h⟩) else none) else none
      let t0 := withF.filter fun (_, φ) => (atomsOf φ).all fun a => goalAt.contains a || mAt.contains a
      let t1 := withF.filter fun (_, φ) => (atomsOf φ).all (fun a => goalAt.contains a || mAt.contains a) ||
        (atomsOf φ).any (fun a => mAt.contains a)
      -- lemmas of the definers of the goal's subformulas outside fillers
      let tops := (xsubs f ++ xsubs (nnf true c) ++ xsubs (nnf false e)).eraseDups
      let topQ := (tops.flatMap fun t => (psiIdx.getD t #[]).toList ++ (psiIdx.getD (neg t) #[]).toList).eraseDups
      let lemTop := (topQ.flatMap fun q => lemOf.getD q.val []).map fun j =>
        (FSrc.lem j, ((lem[j]?).map (·.1)).getD .top)
      -- one hop through clauses `a(x) → Q(x)` from the left side's names
      let hop := (gnames c).flatMap fun a => (bySym.getD a.val #[]).toList.filterMap fun i =>
        match O[i]? with
        | some oc => match oc.body, oc.head with
          | [.cx a'], [.cx b] => if a' == a then some b.val else none
          | _, _ => none
        | none => none
      let tiers := [(t0, 2), (t0 ++ lemTop, 3), (t0 ++ lems, 3), (t1 ++ lems, 3), (withF ++ lems, 3)]
      let pick : Option (List (FSrc × FDC nc nr) × Nat) :=
        match tiers.find? (fun (q : List (FSrc × FDC nc nr) × Nat) => ent q.2 (q.1.map (·.2)) f) with
        | some p => some p
        | none =>
          if hop.isEmpty then none else
          let withH := factsOver (hop.foldl (fun acc b => acc.insert b) syms)
          let wl : List (FSrc × FDC nc nr) := withH ++ lems
          if ent 3 (wl.map (fun p => p.2)) f then some (wl, 3) else none
      let (t, n) := pick.getD (withF ++ lems, 3)
      chint := chint.push (t.map (fun p => p.1))
      cfuel := cfuel.push n
    | .rsub _ _ => chint := chint.push (rincs.toList.map .cl); cfuel := cfuel.push 1
  -- inverse bridges the frontend pruned: enlarge the role with its partner's converse
  let rpairs := rincs.toList.filterMap fun i => O[i]? >>= rinc
  let mut pru : List (Fin nr × Fin nr) := []
  for ax in S do
    match ax with
    | .rsub R T =>
      if !(rpairs.any fun (R', T') => roleMatch R T R' T') then
        match R, T with
        | .nm a, .iv b => pru := (b, a) :: pru
        | .iv a, .nm b => pru := (b, a) :: pru
        | _, _ => pure ()
    | _ => pure ()
  return ⟨S, O, psi, owner, shint, chint, frontFuel, pru.eraseDups, sfuel, cfuel, lem⟩

def showDR (rn : Array String) : DR (Fin nr) → String
  | .nm r => rn.getD r.val s!"r{r.val}"
  | .iv r => rn.getD r.val s!"r{r.val}" ++ "⁻"

def showDC (cn rn : Array String) : FDC nc nr → String
  | .top => "⊤"
  | .bot => "⊥"
  | .atom a => cn.getD a.val "?"
  | .natom a => "¬" ++ cn.getD a.val "?"
  | .and c e => "(" ++ showDC cn rn c ++ " ⊓ " ++ showDC cn rn e ++ ")"
  | .or c e => "(" ++ showDC cn rn c ++ " ⊔ " ++ showDC cn rn e ++ ")"
  | .ex r c => "∃" ++ showDR rn r ++ "." ++ showDC cn rn c
  | .all r c => "∀" ++ showDR rn r ++ "." ++ showDC cn rn c

/-- The first clause and the first axiom that fail (diagnostic only). -/
def frontWhy (fi : FIn (Fin nf) (Fin nc) (Fin nr)) (names : Array String) (rnames : Array String) : String := Id.run do
  let show_ (oc : OClause (Fin nf) (Fin nc) (Fin nr)) : String :=
    let a := fun (x : OA (Fin nf) (Fin nc) (Fin nr)) => match x with
      | .cx b => names[b.val]!
      | .cn b t => names[b.val]! ++ "(" ++ (match t with | .z j => s!"z{j}" | .f g => s!"f{g.val}") ++ ")"
      | .out r t => rnames.getD r.val s!"r{r.val}" ++ "(x," ++ (match t with | .z j => s!"z{j}" | .f g => s!"f{g.val}") ++ ")"
      | .inn r t => rnames.getD r.val s!"r{r.val}" ++ "(" ++ (match t with | .z j => s!"z{j}" | .f g => s!"f{g.val}") ++ ",x)"
    ", ".intercalate (oc.body.map a) ++ " -> " ++ " | ".intercalate (oc.head.map a)
  let mut bad := 0
  let mut first := ""
  for h : i in [0:fi.O.size] do
    if !clauseOK fi i fi.O[i] then
      if bad == 0 then
        let oc := fi.O[i]
        let psis := (clSyms oc).eraseDups.map fun b =>
          s!"{names.getD b.val "?"} = {match fi.psi b with | some c => showDC names rnames c | none => "name"}"
        let owners := (oc.head.filterMap fun a => match a with
          | .out _ (.f g) => some g | .inn _ (.f g) => some g | .cn _ (.f g) => some g | _ => none).map fun g =>
          s!"f{g.val} owner {match fi.owner g with | some (q, r, G) => s!"{names.getD q.val "?"} {showDR rnames r} {showDC names rnames G}" | none => "none"}"
        let form := match shapeOf oc with
          | some x => s!" formula {showDC names rnames (form (psiC fi.psi) x)}; hint {fi.shint[i]?.getD []}"
          | none => ""
        first := s!"clause {i} not justified: {show_ oc} [{", ".intercalate psis}] [{", ".intercalate owners}]{form}"
      bad := bad + 1
  let mut badA := 0
  let mut firstA := ""
  for h : k in [0:fi.S.size] do
    if !axiomOK fi k fi.S[k] then
      if badA == 0 then
        let facts := ((fi.chint[k]?.getD []).filter (fun x => match x with | .lem _ => true | _ => false)).filterMap (factL fi)
        let goal := match fi.S[k] with
          | .sub c e => showDC names rnames (axForm c e)
          | .rsub _ _ => "role inclusion"
        firstA := s!"source axiom {k} not entailed by the clauses: {goal} from {facts.length} facts: " ++
          "; ".intercalate ((facts.take 12).map (showDC names rnames))
      badA := badA + 1
  -- the pruned bridges and the lemmas
  let pru := if pruOK fi then "" else s!"; pruned bridges refused ({fi.pru.length} pairs)"
  let mut lemBad := ""
  if !(lemOK fi) then
    for j in [0:fi.lem.size] do
      match fi.lem[j]? with
      | some (φ, srcs, n) =>
        let ord := srcs.all (fun s => match s with | .lem j' => decide (j' < j) | _ => true)
        let fs := srcs.filterMap (factL fi)
        if !(ord && ent n fs φ) then
          lemBad := s!"; lemma {j} of {fi.lem.size} fails (order {ord}, {srcs.length} sources, {fs.length} facts, bound {n}): {showDC names rnames φ}"
          break
      | none => pure ()
  return s!"{bad} clauses not justified, {badA} source axioms not entailed; {first}; {firstA}{pru}{lemBad}"

end Front

/-- The role of a loop atom. -/
def selfRole : FrontSelf.SAt (Fin nf) (Fin nc) (Fin nr) → Option (Fin nr)
  | .self R => some R
  | .o _ => none

/-- The concept names of a source concept. -/
def gcAtoms : FrontCheck.GC (Fin nc) (Fin nr) → List (Fin nc)
  | .top | .bot => []
  | .atom A => [A]
  | .not C => gcAtoms C
  | .and C D | .or C D => gcAtoms C ++ gcAtoms D
  | .ex _ C | .all _ C => gcAtoms C

open ContextCalculus.CBAlg.FrontCheck ContextCalculus.CBAlg.EqGlobal in
/-- The frontend half with `__ria__` automata (`FrontCheckR`): transitive
roles `Tx` (declared and their inverses), marker readings as disjunctions of
`∃R.G` (untrusted, by a fixpoint over the marker clauses), the RBox closure. -/
def frontRunR (names rnames : Array String) (S0 : Array (GAx (Fin nc) (Fin nr)))
    (Fs : List (DR (Fin nr))) (Ts : List (Fin nr)) (Ch : List (Fin nr × Fin nr × Fin nr)) (OE : List (OClauseE (Fin nf) (Fin nc) (Fin nr)))
    (O0 : Array (OClause (Fin nf) (Fin nc) (Fin nr))) (psiA0 : Array (Option (FDC nc nr)))
    (pubDefiner : Option String) (Ab : FABox nc nr) (roots : Std.HashSet String)
    (pubM : Std.HashMap String (Array String)) : Except String (Bool × String) := do
  if let some n := pubDefiner then throw s!"published name {n} is a definer"
  -- transitive roles: declared ones and their inverses
  let Sl := S0.toList
  let isInv1 := fun (r t : Fin nr) => Sl.any (fun ax => match ax with
      | .rsub (.nm a) (.iv b) => a == r && b == t
      | _ => false) && Sl.any (fun ax => match ax with
      | .rsub (.iv b) (.nm a) => a == r && b == t
      | _ => false)
  let isInv := fun (r t : Fin nr) => isInv1 r t || isInv1 t r
  let Tx := (Ts ++ (List.finRange nr).filter (fun r => !Ts.contains r && Ts.any (isInv r))).eraseDups
  let ups := fun (R : DR (Fin nr)) => FrontCheck.upsD Sl R
  let isRia := fun (b : Fin nc) => (names.getD b.val "").startsWith "__ria__" ||
    (names.getD b.val "").startsWith "__chain__"
  let isTrN := fun (b : Fin nc) => (names.getD b.val "").startsWith "__trans__"
  let psi0 : Fin nc → FDC nc nr := fun b => FrontCheck.psiC (fun c => psiA0.getD c.val none) b
  -- `__trans__` markers read as `∃T.⋀C` for `T ∈ Tx`
  let mut psiA := psiA0
  for oc in O0 do
    match oc.head with
    | [.cx P] =>
      if isTrN P && (psiA.getD P.val none).isNone then
        let ts := oc.body.filterMap (fun a => match a with
          | .out T (.z 0) => if Tx.contains T then some T else none
          | _ => none)
        let cs := oc.body.filterMap (fun a => match a with
          | .cn C (.z 0) => if C == P then none else some C
          | _ => none)
        match ts with
        | [T] =>
          if oc.body.length == cs.length + 1 then
            let g : FDC nc nr := match cs.reverse with
              | [] => .top
              | c :: rest => rest.foldl (fun acc d => .and (psi0 d) acc) (psi0 c)
            psiA := psiA.set! P.val (some (.ex (.nm T) g))
        | _ => pure ()
    | _ => pure ()
  -- `__ria__` markers: disjunctions, by a fixpoint over ε-clauses and moves
  let rd := fun (dis : Array (List (FDC nc nr))) (b : Fin nc) =>
    if isRia b then dis.getD b.val [] else [FrontCheck.psiC (fun c => psiA.getD c.val none) b]
  let depth : FDC nc nr → Nat := fun c => (subterms c).length
  let mut dis : Array (List (FDC nc nr)) := Array.replicate nc []
  for _ in [0:100] do
    let mut changed := false
    for oc in O0 do
      match oc.head with
      | [.cx B] =>
        if isRia B then
          let mv : Option (Fin nr × Fin nc) := match oc.body with
            | [.out S (.z 0), .cn A (.z 0)] => some (S, A)
            | [.cn A (.z 0), .out S (.z 0)] => some (S, A)
            | _ => none
          let add : List (FDC nc nr) := match mv with
            | some (S, A) => (rd dis A).map fun d => match d with
              | .ex R g =>
                let cands := ([S] ++ (match R with | .nm r => [r] | .iv _ => []) ++ Tx).filter fun T =>
                  Tx.contains T && (ups (.nm S)).contains (.nm T) && (ups R).contains (.nm T)
                match cands with
                | T :: _ => .ex (.nm T) g
                | [] =>
                  match Ch.find? (fun c => (ups (.nm S)).contains (.nm c.1) && (ups R).contains (.nm c.2.1)) with
                  | some c => match g with
                    | .ex R2 g2 => if Tx.contains c.2.2 && (ups R2).contains (.nm c.2.2) then .ex (.nm c.2.2) g2
                        else .ex (.nm c.2.2) g
                    | _ => .ex (.nm c.2.2) g
                  | none => .ex (.nm S) d
              | d => .ex (.nm S) d
            | none =>
              if let [.out S (.z 0)] := oc.body then [.ex (.nm S) .top] else
              if oc.body.all (fun a => match a with | .cx _ => true | _ => false) then
                match oc.body with
                | [.cx A] => rd dis A
                | b => [FrontCheck.conj (b.filterMap fun a => match a with
                    | .cx A => some (FrontCheck.psiC (fun c => psiA.getD c.val none) A)
                    | _ => none)]
              else []
          let cur := dis.getD B.val []
          let nw := (add.filter fun d => !cur.contains d && depth d ≤ 12).eraseDups
          if !nw.isEmpty then
            dis := dis.set! B.val (cur ++ nw)
            changed := true
      | _ => pure ()
    if !changed then break
  for h : i in [0:nc] do
    if hi : i < nc then
      if isRia ⟨i, hi⟩ then
        let ds := dis.getD i []
        psiA := psiA.set! i (some (match ds.reverse with
          | [] => .bot
          | c :: rest => rest.foldl (fun acc d => .or d acc) c))
  let psiF : Fin nc → Option (FDC nc nr) := fun c => psiA.getD c.val none
  -- marker clauses justified by `riaB` leave the `frontOK` list
  let fi0 : FrontCheck.FIn (Fin nf) (Fin nc) (Fin nr) :=
    { S := S0, O := #[], psi := psiF, owner := fun _ => none, shint := #[], chint := #[], fuel := 0 }
  let x0 : FrontCheck.FInR (Fin nf) (Fin nc) (Fin nr) := ⟨⟨fi0, OE, Fs, Ts, [], #[]⟩, Tx, Ch, []⟩
  let mentionsRia := fun (oc : OClause (Fin nf) (Fin nc) (Fin nr)) => (oc.body ++ oc.head).any fun a =>
    match a with
    | .cx b => isRia b
    | .cn b _ => isRia b
    | _ => false
  let isTrProp := fun (oc : OClause (Fin nf) (Fin nc) (Fin nr)) => match oc.head with
    | [.cx P] => isTrN P && oc.body.contains (.cn P (.z 0))
    | _ => false
  let O := O0.filter (fun oc => !((mentionsRia oc || isTrProp oc) && FrontCheck.riaB x0 oc))
  -- KM's datatype theory (trusted): x-only clauses over datatype names
  let isDt := fun (b : Fin nc) => (names.getD b.val "").startsWith "__dt__"
  let mut S := S0
  for oc in O do
    if (oc.body ++ oc.head).all (fun a => match a with | .cx b => isDt b | _ => false) then
      let body : FGC nc nr := match oc.body.reverse with
        | [] => .top
        | a :: rest => rest.foldl (fun acc x => match x with | .cx b => .and (.atom b) acc | _ => acc)
            (match a with | .cx b => .atom b | _ => .top)
      let head : FGC nc nr := match oc.head.reverse with
        | [] => .bot
        | a :: rest => rest.foldl (fun acc x => match x with | .cx b => .or (.atom b) acc | _ => acc)
            (match a with | .cx b => .atom b | _ => .bot)
      S := S.push (.sub body head)
  let fi := frontIn S O psiA (fun b => isTrN b && (psiF b).isSome) isRia
  -- the non-simple roles: `Tx` closed upwards under the told inclusions
  let ef := FrontCheck.efree (⟨fi, OE, Fs, Ts, [], #[]⟩ : FrontCheck.FInT (Fin nf) (Fin nc) (Fin nr))
  let subs := FrontCheck.subsOf ef
  let mut Tc := (Tx ++ Ch.map (·.2.2)).eraseDups
  for _ in [0:nr] do
    let add := (subs.filter fun p => Tc.contains p.1 && !Tc.contains p.2).map (·.2)
    if add.isEmpty then break
    Tc := (Tc ++ add).eraseDups
  -- roles with words whose letters are not all told sub-roles
  let mut Xc := ((Ch.filter fun c => !(c.1 == c.2.2 && c.2.1 == c.2.2)).map (·.2.2)).eraseDups
  for _ in [0:nr] do
    let add := (subs.filter fun p => Xc.contains p.1 && !Xc.contains p.2).map (·.2)
    if add.isEmpty then break
    Xc := (Xc ++ add).eraseDups
  let x : FrontCheck.FInR (Fin nf) (Fin nc) (Fin nr) := ⟨⟨fi, OE, Fs, Ts, Tc, #[]⟩, Tx, Ch, Xc⟩
  if FrontCheck.frontOKR x then
    return aboxGate fi.S Ab (atomicOK names roots pubM (fun b => (fi.psi b).isSome) Ab) s!"front checked true ({S.size} source axioms, {Fs.length} functional, {Ts.length} transitive ({Tx.length} with inverses), {OE.length} clauses, {fi.lem.size} lemmas, ria)"
  else if !(FrontCheck.frontOK fi) then
    return (false, s!"front checked false ({fi.lem.size} lemmas, ria): {frontWhy fi names rnames}")
  else
    let showOC := fun (oc : OClause (Fin nf) (Fin nc) (Fin nr)) =>
      s!"{(oc.body.map (fun a => repr a |>.pretty)).toString} -> {(oc.head.map (fun a => repr a |>.pretty)).toString}"
    let badA := ef.find? (fun oc => !(FrontCheck.admR Tc Tx Ch Xc ef oc))
    let badC := OE.find? (fun oc => if FrontCheck.eqFreeB oc then
        !(fi.O.toList.any (FrontCheck.sameOC (FrontCheck.toOC oc)) || FrontCheck.riaB x (FrontCheck.toOC oc))
      else match FrontCheck.funSch oc with
        | some R => !(Fs.contains R && !(Tc.contains (FrontCheck.DR.sym R)))
        | none => true)
    let mir := FrontCheck.mirB Tc Tx Ch (FrontCheck.rbO ef Tx Ch) (FrontCheck.brOf ef)
    let pruT := fi.pru.all (fun p => !Tc.contains p.1 && !Tc.contains p.2)
    return (false, s!"front checked false (ria): tx {FrontCheck.txB x}, pruned outside {pruT}, mirror {mir}, not admissible: {badA.map showOC}; clause not justified: {badC.map (fun oc => showOC (FrontCheck.toOC oc))}")

/-- The individuals of the source's nominals and the source class names that
look like proxies. -/
partial def nomsIn : Json → List String × List String
  | .obj kvs => kvs.toArray.foldl (fun (acc : List String × List String) ⟨k, v⟩ =>
      let (a, b) := acc
      match k, v with
      | "Nominal", .str o => (o :: a, b)
      | "Name", .str c => (a, if c.startsWith "__nom__" then c :: b else b)
      | _, _ => let (a', b') := nomsIn v; (a' ++ a, b' ++ b)) ([], [])
  | .arr vs => vs.foldl (fun (acc : List String × List String) v =>
      let (a', b') := nomsIn v; (a' ++ acc.1, b' ++ acc.2)) ([], [])
  | _ => ([], [])

/-- Proxies of loops (untrusted hint): names `Q` with both `Q(x) → R(x,x)` and
`R(x,x) → Q(x)` in the loop source, paired with the loop concept of `R`. -/
def selfProxies (σ : Fin nr → Fin nc) (SO : List (FrontSelf.SClause (Fin nf) (Fin nc) (Fin nr))) :
    List (Fin nc × Fin nc) :=
  let fwd := SO.filterMap (fun oc => match oc.body, oc.head with
    | [.o (.cx q)], [.self r] => some (q, r)
    | _, _ => none)
  let bwd := SO.filterMap (fun oc => match oc.body, oc.head with
    | [.self r], [.o (.cx q)] => some (q, r)
    | _, _ => none)
  (fwd.filter (fun p => bwd.contains p)).map (fun p => (p.1, σ p.2))

/-- The frontend half: decode, check `frontOK`, report. -/
def frontRun (snapJ fj : Json) (outJ : Option Json) (nomSt : String := "the nominal check was not run") :
    Except String (Bool × String) := do
  let nf := (← getNat snapJ "function_count") + 1
  let nc ← getNat snapJ "concept_count"
  let nr ← getNat snapJ "role_count"
  let eqRun ← hasEq snapJ
  let names ← (← getArr snapJ "concept_names").mapM (·.getStr?)
  let rnames ← (← getArr snapJ "role_names").mapM (·.getStr?)
  if names.size != nc ∨ rnames.size != nr then throw "name tables do not match the counts"
  let mut con : Std.HashMap String (Fin nc) := {}
  for h : i in [0:names.size] do
    if hi : i < nc then con := con.insert names[i] ⟨i, hi⟩
  let mut rol : Std.HashMap String (Fin nr) := {}
  for h : i in [0:rnames.size] do
    if hi : i < nr then rol := rol.insert rnames[i] ⟨i, hi⟩
  -- loops (`FrontSelfN`): the engine ran on `elimN σ O`; the snapshot carries
  -- KM's clauses with loops (`loop_source`) and the loop concepts `σ`
  let loopJ : Option (Array Json) := match snapJ.getObjVal? "loop_source" with
    | .ok (.arr a) => some a
    | _ => none
  let mut selfM : Std.HashMap Nat (Fin nc) := {}
  if loopJ.isSome then
    for p in ← getArr snapJ "loop_concepts" do
      let a ← p.getArr?
      if a.size != 2 then throw "bad loop_concepts row"
      let r ← toFin nr (← a[0]!.getNat?) "role"
      let c ← toFin nc (← a[1]!.getNat?) "concept"
      if !(names.getD c.val "").startsWith "__self__" then throw "a loop concept is not internal"
      selfM := selfM.insert r.val c
  for nm in names do
    if nm.startsWith "__self__" && !selfM.toList.any (fun p => names.getD p.2.val "" == nm) then
      throw s!"{nm} is not a loop concept of the run"
  let m : FNames nc nr := ⟨con, rol, selfM⟩
  -- nominals (`FrontNom`): only on the base path, without an ABox, with
  -- every proxy of the clause signature a nominal of the source
  let (nomInd, nomNames) := nomsIn (← fj.getObjVal? "source")
  let hasNom := !nomInd.isEmpty
  if !nomNames.isEmpty then throw "a source class name looks like a nominal proxy"
  -- `inconsistent:<n>`: the CB half found the proxy `n` unsatisfiable
  let inconsN : Option Nat := if nomSt.startsWith "inconsistent:" then (nomSt.drop 13).toNat? else none
  if hasNom then
    if nomSt != "" && inconsN.isNone then throw s!"unsupported source concept Nominal ({nomSt})"
    for nm in names do
      if nm.startsWith "__nom__" && !nomInd.any (fun o => "__nom__" ++ o == nm) then
        throw s!"proxy {nm} is not a nominal of the source"
  let (S, Fs, Ts, Ln, Ch, Lg) ← fSource m fj
  let Ab ← fABox m fj
  if hasNom then
    if eqRun || !Ab.cas.isEmpty || !Ab.ras.isEmpty || !Ln.isEmpty || !Lg.isEmpty || !Fs.isEmpty then
      throw "unsupported source concept Nominal (with equality, numbers or an ABox)"
  -- for the atomic ABox witness: the root query concepts and the published rows
  let mut roots : Std.HashSet String := {}
  if !Ab.cas.isEmpty then
    for c in ← getArr snapJ "contexts" do
      if (c.getObjVal? "root" >>= (·.getBool?)).toOption == some true then
        match (c.getObjVal? "query_concept" >>= (·.getNat?)).toOption with
        | some q => roots := roots.insert (names.getD q "")
        | none => pure ()
  let pubM : Std.HashMap String (Array String) ← match outJ with
    | some o => if Ab.cas.isEmpty then pure {} else published o
    | none => pure {}
  -- at most one: `FrontCheckQ`; other numbers and `≥n` (`n > 1`): `FrontCheckN`
  let nPath := Ln.any (·.2.2.2 != 1) || !Lg.isEmpty
  let Lq := (Ln.filter (·.2.2.2 == 1)).map (fun c => (c.1, c.2.1, c.2.2.1))
  if !eqRun && !Fs.isEmpty then throw "functional roles but no clause with equality"
  -- with equality: the clause set with equations, and its equality-free part
  let OE ← if eqRun then (← getArr snapJ "source_ontology").toList.mapM (decOClauseE nf nc nr) else pure []
  let ontJ ← getArr snapJ "source_ontology"
  let O := if eqRun then (OE.filter (fun oc => oc.heq.isEmpty && oc.hne.isEmpty)).map FrontCheck.toOC |>.toArray
    else (ontJ.toList.mapM (decOClause nf nc nr) |>.toOption |>.getD []).toArray
  -- with loops: the run's clause set `E` must be `elimN σ O` up to variable
  -- names (`coverAll` both ways); the frontend half then reads `O` with every
  -- loop written as its loop concept (`deloop`), `FrontSelfN.self_entails`
  -- `loopU`: the roles with a loop atom in KM's clauses (`FrontSelfNT`: with
  -- transitive roles none of them may be closed)
  let (OE, O, loopRs, loopC, selfDefs, loopU) ← match loopJ with
    | none => pure (OE, O, ([] : List (Fin nr)), ([] : List (Fin nc)), ([] : List (Fin nc × Fin nc)), ([] : List (Fin nr)))
    | some lj => do
      if hasNom then throw "unsupported: loops with nominals"
      if !Ch.isEmpty then
        throw "unsupported: loops with chains"
      let c0 ← match selfM.toList.head? with
        | some p => pure p.2
        | none => throw "loops without loop concepts"
      let σ : Fin nr → Fin nc := fun r => selfM.getD r.val c0
      let Rs := (List.finRange nr).filter (fun r => selfM.contains r.val)
      if eqRun then
        -- with equality: `elimNQ σ ε O` (`FrontSelfNQ.selfQ_entails`)
        let ε ← match (List.finRange nr).filter (fun r => (rnames.getD r.val "").startsWith "__merge__") with
          | [e] => pure e
          | _ => throw "loops with equality but no single merge role"
        let SOE ← lj.toList.mapM (decSClauseE nf nc nr)
        if !(SOE.all FrontSelfNQ.guardedSEB && SOE.all FrontSelfNQ.hneFB) then
          throw "loops with equality outside the shape of elimQ (guarded, Skolem inequations)"
        if !FrontSelfN.loopOKb σ Rs (SOE.map (fun oc => ⟨oc.body, oc.head⟩)) then
          throw "the loop concepts are not fresh and distinct"
        if !FrontSelfNQ.goodAll σ Rs ε (FrontSelfQ.elimQ SOE) then
          throw "a symbol of elimQ does not read back"
        let EL := FrontSelfNQ.elimNQ σ ε SOE
        let H1 := coverHintsE nf nc nr EL.toArray OE
        if !FrontSelfNQ.coverAllE EL.toArray OE H1 then
          throw "a clause of the run is not a renamed instance of elimQ"
        let H2 := coverHintsE nf nc nr OE.toArray EL
        if !FrontSelfNQ.coverAllE OE.toArray EL H2 then
          throw "a clause of elimQ is not in the run"
        let OE' := SOE.map (FrontSelfNQ.deloopE σ)
        let O' := (OE'.filter (fun oc => oc.heq.isEmpty && oc.hne.isEmpty)).map FrontCheck.toOC |>.toArray
        let U := (SOE.flatMap (fun oc => (oc.body ++ oc.head).filterMap selfRole)).eraseDups
        pure (OE', O', Rs, Rs.map σ, selfProxies σ (SOE.map (fun oc => ⟨oc.body, oc.head⟩)), U)
      else do
        let SO ← lj.toList.mapM (decSClause nf nc nr)
        if !FrontSelfN.loopOKb σ Rs SO then throw "the loop concepts are not fresh and distinct"
        let EL := FrontSelfN.elimN σ SO
        let H1 := coverHints nf nc nr EL.toArray O.toList
        if !FrontSelfN.coverAll EL.toArray O.toList H1 then
          throw "a clause of the run is not a renamed instance of elimN"
        let H2 := coverHints nf nc nr O EL
        if !FrontSelfN.coverAll O EL H2 then
          throw "a clause of elimN is not in the run"
        let U := (SO.flatMap (fun oc => (oc.body ++ oc.head).filterMap selfRole)).eraseDups
        pure (OE, (SO.map (FrontSelfN.deloop σ)).toArray, Rs, Rs.map σ, selfProxies σ SO, U)
  -- `≥n` groups (untrusted): the definers with inequation clauses between
  -- Skolem terms, their role clauses' functions, and the matching constraint
  let neQ : List (Fin nc) := OE.filterMap (fun oc => match oc.body, oc.head, oc.heq, oc.hne with
    | [.cx Q], [], [], [(.f _, .f _)] => some Q
    | _, _, _, _ => none) |>.eraseDups
  let mut grp : Array (Fin nc × FrontCheck.DR (Fin nr) × Array (Fin nf)) := #[]
  for oc in OE do
    match oc.body, oc.head, oc.heq, oc.hne with
    | [.cx Q], [a], [], [] =>
      if neQ.contains Q then
        match FrontCheck.roleOf a with
        | some (R, .f g) =>
          match grp.findIdx? (fun p => p.1 == Q && p.2.1 == R) with
          | some i => grp := grp.modify i (fun p => (p.1, p.2.1, if p.2.2.contains g then p.2.2 else p.2.2.push g))
          | none => grp := grp.push (Q, R, #[g])
        | _ => pure ()
    | _, _, _, _ => pure ()
  let mut gtabA : Array (Option (Nat × Nat)) := Array.replicate nf none
  let mut gwA : Array (Option (Fin nc × List (Fin nf))) := Array.replicate Lg.length none
  let mut preAM : Std.HashMap String (FDC nc nr) := {}
  for (Q, R, gs) in grp do
    let fill : Option (Fin nc) := OE.findSome? (fun oc => match oc.body, oc.head with
      | [.cx Q'], [.cn A (.f g)] => if Q' == Q && gs.contains g then some A else none
      | _, _ => none)
    let fitC := fun (C : FGC nc nr) => match C, fill with
      | .atom A, some A' => A == A'
      | .top, none => true
      | _, _ => false
    match Lg.findIdx? (fun c => c.2.1 == R && c.2.2.2 == gs.size && fitC c.2.2.1) with
    | some ci =>
      for h : k in [0:gs.size] do
        gtabA := gtabA.set! gs[k]!.val (some (ci, k))
      if (gwA.getD ci none).isNone then gwA := gwA.set! ci (some (Q, gs.toList))
      let gds := (Lg.filter (fun c => c.2.1 == R && c.2.2.2 == gs.size)).map (fun c => FrontCheck.nnf true c.1)
      preAM := preAM.insert (names.getD Q.val "") (FrontCheck.disj gds.eraseDups)
    | none => pure ()
  let gtabF : Fin nf → Option (Nat × Nat) := fun g => gtabA.getD g.val none
  let gw ← gwA.toList.mapM (fun o => match o with
    | some p => pure p
    | none => throw "an at-least constraint without its clauses")
  -- the `≥n` clauses are checked by `FrontCheckN`, not by `frontOK`
  let tfree := fun (t : OT (Fin nf)) => match t with | .f g => (gtabF g).isNone | _ => true
  let O := O.filter (fun oc => (oc.body ++ oc.head).all (fun a => match a with
    | .cn _ t => tfree t | .out _ t => tfree t | .inn _ t => tfree t | _ => true))
  -- at-most definers (untrusted): the guards of the constraints with the schema's role
  for oc in OE do
    if nPath then
      match FrontCheck.qfindN oc with
      | some sq =>
        let gs := (Ln.filter (fun c => c.2.1 == sq.R && c.2.2.2 + 1 == sq.zs.length)).map (fun c => FrontCheck.nnf true c.1)
        preAM := preAM.insert (names.getD sq.Q.val "") (FrontCheck.disj gs.eraseDups)
      | none => pure ()
    else
    match FrontCheck.qfind oc with
    | some sq =>
      let gs := (Lq.filter (fun c => c.2.1 == sq.R)).map (fun c => FrontCheck.nnf true c.1)
      preAM := preAM.insert (names.getD sq.Q.val "") (FrontCheck.disj gs.eraseDups)
    | none => pure ()
  let psiA0 ← fPsi m names fj preAM
  -- a proxy `Q` of a loop outside the definers table (`Q(x) → R(x,x)`,
  -- `R(x,x) → Q(x)`) is read as the loop concept (untrusted, like `psi`)
  let psiA0 := selfDefs.foldl (fun acc (q, c) =>
    if (acc.getD q.val none).isNone then acc.set! q.val (some (.atom c)) else acc) psiA0
  if names.any (fun n => n.startsWith "__ria__" || n.startsWith "__chain__") || !Ch.isEmpty then
    if !Lq.isEmpty || nPath then throw "at-most constraints with __ria__ markers"
    if loopJ.isSome then throw "unsupported: loops with __ria__ markers"
    if inconsN.isSome then throw "unsupported: an inconsistent answer with __ria__ markers"
    let OEr := if eqRun then OE else O.toList.map FrontCheck.liftE
    -- published names must be source names, not definers
    let mut pubDef : Option String := none
    match outJ with
    | some o =>
      let pub ← published o
      for (k, row) in pub.toList do
        for n in k :: row.toList do
          match con[n]? with
          | some c => if (psiA0.getD c.val none).isSome && !(n.startsWith "Q_") then pubDef := some n
          | none => pure ()
    | none => pure ()
    return ← frontRunR names rnames S Fs Ts Ch OEr O psiA0 pubDef Ab roots pubM
  -- `__trans__` markers read as `∃T.⋀C` (untrusted; `frontOKT` checks every use)
  let mut psiA := psiA0
  for oc in O do
    match oc.head with
    | [.cx P] =>
      if (names.getD P.val "").startsWith "__trans__" && (psiA.getD P.val none).isNone then
        let ts := oc.body.filterMap (fun a => match a with
          | .out T (.z 0) => if Ts.contains T then some T else none
          | _ => none)
        let cs := oc.body.filterMap (fun a => match a with
          | .cn C (.z 0) => if C == P then none else some C
          | _ => none)
        match ts with
        | [T] =>
          if oc.body.length == cs.length + 1 then
            let g : FDC nc nr := match cs.reverse with
              | [] => .top
              | c :: rest => rest.foldl (fun acc d => .and (FrontCheck.psiC (fun b => psiA0.getD b.val none) d) acc)
                  (FrontCheck.psiC (fun b => psiA0.getD b.val none) c)
            psiA := psiA.set! P.val (some (.ex (.nm T) g))
        | _ => pure ()
    | _ => pure ()
  -- at-most definers (untrusted): the guards of the constraints with the schema's role
  if !Lq.isEmpty && !eqRun then throw "at-most constraints but no clause with equality"
  for oc in OE do
    match FrontCheck.qfind oc with
    | some sq =>
      if (psiA.getD sq.Q.val none).isNone then
        let gs := (Lq.filter (fun c => c.2.1 == sq.R)).map (fun c => FrontCheck.nnf true c.1)
        psiA := psiA.set! sq.Q.val (some (FrontCheck.disj gs.eraseDups))
    | none => pure ()
  let psiF : Fin nc → Option (FDC nc nr) := fun c => psiA.getD c.val none
  let OE := if eqRun then OE else O.toList.map FrontCheck.liftE
  -- marker propagation clauses are justified by transitivity, not by `frontOK`
  let isProp := fun (oc : OClause (Fin nf) (Fin nc) (Fin nr)) => match oc.head with
    | [.cx P] => match psiF P with
      | some (.ex (.nm T) _) => Ts.contains T && FrontTrans.permB oc ⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩
      | _ => false
    | _ => false
  let O := O.filter (fun oc => !isProp oc)
  -- KM's datatype theory (trusted): x-only clauses over datatype names
  -- (`__dt__…`, e.g. disjointness of distinct value spaces) join the source
  let isDt := fun (b : Fin nc) => (names.getD b.val "").startsWith "__dt__"
  let mut S := S
  for oc in O do
    if (oc.body ++ oc.head).all (fun a => match a with | .cx b => isDt b | _ => false) then
      let body : FGC nc nr := match oc.body.reverse with
        | [] => .top
        | a :: rest => rest.foldl (fun acc x => match x with | .cx b => .and (.atom b) acc | _ => acc)
            (match a with | .cx b => .atom b | _ => .top)
      let head : FGC nc nr := match oc.head.reverse with
        | [] => .bot
        | a :: rest => rest.foldl (fun acc x => match x with | .cx b => .or (.atom b) acc | _ => acc)
            (match a with | .cx b => .atom b | _ => .bot)
      S := S.push (.sub body head)
  -- published names must be source names, not definers
  match outJ with
  | some o =>
    let pub ← published o
    for (k, row) in pub.toList do
      for n in k :: row.toList do
        match con[n]? with
        | some c =>
          if (psiA0.getD c.val none).isSome && !(n.startsWith "Q_") then
            throw s!"published name {n} is a definer"
        | none => pure ()
  | none => pure ()
  let fi := frontIn S O psiA (fun b => (names.getD b.val "").startsWith "__trans__" && (psiF b).isSome)
  if eqRun || !Ts.isEmpty then
    -- `FrontCheckT`: clauses with equality (functional roles) and transitive roles
    -- the closure set: transitive roles and every role a closed role is included in
    let mut Tc := Ts
    for _ in [0:nr] do
      let add := O.toList.filterMap (fun oc => match oc.body, oc.head with
        | [.out T (.z 0)], [.out S (.z 0)] => if Tc.contains T && !Tc.contains S then some S else none
        | [.out T (.z 0)], [.inn S (.z 0)] => if Tc.contains T && !Tc.contains S then some S else none
        | _, _ => none)
      -- a pruned bridge pair is closed together (`pruT`)
      let addP := fi.pru.filterMap (fun p =>
        if Tc.contains p.1 && !Tc.contains p.2 then some p.2
        else if Tc.contains p.2 && !Tc.contains p.1 then some p.1 else none)
      if add.isEmpty && addP.isEmpty then break
      Tc := (Tc ++ add ++ addP).eraseDups
    -- `admB` lookup hints (untrusted): for a consumer over a closed role, the
    -- clauses with the bodies of its three marker clauses
    let ef0 := FrontCheck.efree (⟨fi, OE, Fs, Ts, Tc, #[]⟩ : FrontCheck.FInT (Fin nf) (Fin nc) (Fin nr))
    let key := fun (b : List (OA (Fin nf) (Fin nc) (Fin nr))) =>
      "|".intercalate ((b.map (fun a => (repr a).pretty)).toArray.qsort (· < ·)).toList
    let mut byBody : Std.HashMap String (Array Nat) := {}
    for h : i in [0:ef0.length] do
      if let some oc := ef0[i]? then
        let k := key oc.body
        byBody := byBody.insert k ((byBody.getD k #[]).push i)
    let mut ah : Array (List Nat) := #[]
    for oc in ef0 do
      let tz := oc.body.findSome? (fun a => match a with
        | .out T (.z 0) => if Tc.contains T then some T else none
        | _ => none)
      match tz, oc.head with
      | some T, [.cx _] =>
        let rest := oc.body.erase (.out T (.z 0))
        let Gs := rest.filterMap FrontTrans.cxC
        let Cs := rest.filterMap FrontTrans.cnZ0
        let c1 := (byBody.getD (key (.out T (.z 0) :: FrontTrans.onZ Cs)) #[]).toList
        let more := c1.flatMap fun j => match ef0[j]? with
          | some c => match c.head with
            | [.cx P] => (byBody.getD (key [.out T (.z 0), .cn P (.z 0)]) #[]).toList ++
                (byBody.getD (key (FrontTrans.onX Gs ++ [.cx P])) #[]).toList
            | _ => []
          | none => []
        ah := ah.push (c1 ++ more).eraseDups
      | _, _ => ah := ah.push []
    let x : FrontCheck.FInT (Fin nf) (Fin nc) (Fin nr) := { fi, OE, Fs, Ts, Tc, ah }
    -- loops with equality (`FrontSelfNQ.selfQ_entails`): functional roles only
    -- numbers: `FrontSelfNG.front_entailsQS`, `front_entailsNS` (no ABox)
    if !loopRs.isEmpty then
      if (nPath || !Lq.isEmpty || OE.any FrontCheck.isQ) && !(Ab.cas.isEmpty && Ab.ras.isEmpty) then
        return (false, "front checked false: loops with number restrictions and an ABox")
      if !(fi.pru.isEmpty && loopC.all (fun c => (fi.psi c).isNone)) then
        return (false, "front checked false: loops with pruned bridges or a defined loop concept")
      if !Tc.isEmpty then
        -- `FrontSelfNT.selfT_entails`/`selfTN_entails`: no loop role closed, the
        -- loop concepts of the other roles not in the source, no number
        if nPath || !Lq.isEmpty || OE.any FrontCheck.isQ then
          return (false, "front checked false: loops with closed roles and number restrictions")
        -- an ABox: `FrontSelfNT.front_entailsATN`/`ATQ` (positive source and ABox)
        if !(Ab.cas.isEmpty && Ab.ras.isEmpty) && !FrontCheck.posAB fi.S.toList Ab then
          return (false, "front checked false: loops with closed roles and an ABox that is not positive")
        if loopU.any Tc.contains then
          return (false, "front checked false: a role with loops is closed (transitive or below a transitive role)")
        let other : List (Fin nc) := (loopRs.filter (fun R => !loopU.contains R)).filterMap (fun R => selfM[R.val]?)
        if S.any (fun ax => match ax with
            | .sub a b => (gcAtoms a ++ gcAtoms b).any (fun c => other.contains c)
            | .rsub _ _ => false) then
          return (false, "front checked false: a loop concept without a loop atom in the source")
    if nPath then
      -- `FrontCheckN`: numbers above one
      -- guard paths (untrusted): shortest chains of clauses `a(x) → b(x)` from a
      -- constraint's guard or filler name to its definer
      let mut succ : Std.HashMap Nat (Array (Fin nc)) := {}
      for oc in O do
        match oc.body, oc.head with
        | [.cx a], [.cx b] => succ := succ.insert a.val ((succ.getD a.val #[]).push b)
        | _, _ => pure ()
      let path := fun (A Q : Fin nc) => Id.run do
        -- breadth first, parents recorded
        let mut par : Std.HashMap Nat (Fin nc) := {}
        let mut fr : Array (Fin nc) := #[A]
        let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert A.val
        for _ in [0:8] do
          let mut nx : Array (Fin nc) := #[]
          for a in fr do
            for b in succ.getD a.val #[] do
              if !seen.contains b.val then
                seen := seen.insert b.val; par := par.insert b.val a; nx := nx.push b
          fr := nx
        if !seen.contains Q.val || A == Q then return ([] : List (Fin nc))
        let mut out : List (Fin nc) := [Q]
        let mut cur := Q
        for _ in [0:9] do
          match par[cur.val]? with
          | some p => if p == A then return out else out := p :: out; cur := p
          | none => return out
        return out
      let atomOf := fun (G : FGC nc nr) => match G with | .atom A => some A | _ => none
      let tgts : List (Fin nc) := gw.map (·.1) ++ OE.filterMap (fun oc => (FrontCheck.qfindN oc).map (·.Q)) ++
        OE.filterMap (fun oc => (FrontCheck.qfindN oc).map (·.P))
      let srcs : List (Fin nc) := (Ln ++ Lg).filterMap (fun c => atomOf c.1) ++ Ln.filterMap (fun c => atomOf c.2.2.1)
      let gpath := srcs.eraseDups.flatMap (fun A => tgts.eraseDups.map (fun Q => (A, Q, path A Q)))
      let xn : FrontCheck.FInN (Fin nf) (Fin nc) (Fin nr) := ⟨x, Ln, Lg, gtabF, gpath⟩
      if FrontCheck.frontOKN xn gw then
        if !(Ab.cas.isEmpty && Ab.ras.isEmpty) then
          return (false, "front checked false: abox with number restrictions above one")
        return (true, s!"front checked true ({S.size} source axioms, {Fs.length} functional, {Ln.length} at-most, {Lg.length} at-least, {Ts.length} transitive, {OE.length} clauses, {fi.lem.size} lemmas, numbers)")
      else
        let badQ := OE.find? (fun oc => FrontCheck.isQN oc && match FrontCheck.qfindN oc with
          | some sq => !(FrontCheck.qnOK oc sq && FrontCheck.qnsound xn sq)
          | none => true)
        let badG := OE.find? (fun oc => !FrontCheck.isQN oc && !FrontCheck.freeB gtabF oc && !FrontCheck.gOK xn oc)
        let badL := Ln.find? (fun c => !FrontCheck.qncomp xn c)
        let badC := (Lg.zip gw).find? (fun p => !FrontCheck.gcompG xn p.1 p.2.1 p.2.2)
        return (false, s!"front checked false (numbers): rest {FrontCheck.frontOKT (FrontCheck.tn xn)}, frontOK {FrontCheck.frontOK fi}, schema clause refused {badQ.isSome}, at-least clause refused {badG.isSome}, at-most not enforced {badL.isSome}, at-least not enforced {badC.isSome}; {if FrontCheck.frontOK fi then "" else frontWhy fi names rnames}")
    if !Lq.isEmpty || OE.any FrontCheck.isQ then
      -- `FrontCheckQ`: at-most-one constraints
      let xq : FrontCheck.FInQ (Fin nf) (Fin nc) (Fin nr) := ⟨x, Lq⟩
      if FrontCheck.frontOKQ xq then
        return aboxGate fi.S Ab (atomicOK names roots pubM (fun b => (fi.psi b).isSome) Ab) s!"front checked true ({S.size} source axioms, {Fs.length} functional, {Lq.length} at-most, {Ts.length} transitive, {OE.length} clauses, {fi.lem.size} lemmas)"
      else
        let xt := FrontCheck.tq xq
        let badQ := OE.find? (fun oc => FrontCheck.isQ oc && match FrontCheck.qfind oc with
          | some sq => !(FrontCheck.qsOK oc sq && FrontCheck.qsound xq sq)
          | none => true)
        let badL := Lq.find? (fun c => !FrontCheck.qcomp xq c)
        return (false, s!"front checked false (at-most): rest {FrontCheck.frontOKT xt}, frontOK {FrontCheck.frontOK fi}, schema clause refused {badQ.isSome}, constraint not enforced {badL.isSome}; {if FrontCheck.frontOK fi then "" else frontWhy fi names rnames}")
    if FrontCheck.frontOKT x then
      -- `FrontNom.front_inconsistentTNom`
      if let some n := inconsN then
        return if hasNom && (if h : n < nc then (x.fi.psi ⟨n, h⟩).isNone else false) then
          (true, s!"front checked true (inconsistent: nominal proxy {names.getD n ""} unsatisfiable)")
        else (false, "front checked false: an inconsistent answer outside the nominal check")
      return aboxGate fi.S Ab (atomicOK names roots pubM (fun b => (fi.psi b).isSome) Ab) s!"front checked true ({S.size} source axioms, {Fs.length} functional, {Ts.length} transitive, {OE.length} clauses, {fi.lem.size} lemmas{if loopRs.isEmpty then "" else s!", {loopRs.length} loop roles"}{if hasNom then s!", {nomInd.eraseDups.length} nominals" else ""})"
    else if !(FrontCheck.frontOK fi) then
      return (false, s!"front checked false ({fi.lem.size} lemmas): {frontWhy fi names rnames}")
    else
      let ef := FrontCheck.efree x
      let showOC := fun (oc : OClause (Fin nf) (Fin nc) (Fin nr)) =>
        s!"{(oc.body.map (fun a => repr a |>.pretty)).toString} -> {(oc.head.map (fun a => repr a |>.pretty)).toString}"
      let pruF := Fs.all (fun R => fi.pru.all (fun p => p.1 != FrontCheck.DR.sym R))
      let tsTc := Ts.all Tc.contains
      let pruT := fi.pru.all (fun p => Tc.contains p.1 == Tc.contains p.2)
      let walk := FrontCheck.walkB x OE fi.O.toList
      -- the first clause the walk cannot place (linear replica, diagnostic only)
      let walkBad : Option (OClause (Fin nf) (Fin nc) (Fin nr)) := Id.run do
        let mut rest := fi.O.toList
        for oc in OE do
          match rest with
          | r :: rs =>
            if FrontCheck.eqFreeB oc && FrontCheck.sameOC (FrontCheck.toOC oc) r then rest := rs; continue
          | [] => pure ()
          if !(FrontCheck.otherB x oc) then return some (FrontCheck.toOC oc)
        return rest.head?
      let fsS := Fs.all (fun R => OE.any (fun oc => FrontCheck.funSch oc == some R))
      let badA := (ef.zipIdx.find? (fun p => !(FrontTrans.admB Tc (p.1 :: FrontCheck.candA x p.2) p.1))).map (·.1)
      return (false, s!"front checked false: functional not pruned {pruF}, transitive in closure set {tsTc}, pruned pairs inside or outside {pruT}, walk {walk} (first misplaced {walkBad.map showOC}), functional schemas {fsS}, not admissible for the closure: {badA.map showOC}; pruned bridges {fi.pru.length}")
  if !loopRs.isEmpty && !(fi.pru.isEmpty && loopC.all (fun c => (fi.psi c).isNone)) then
    return (false, "front checked false: loops with pruned bridges or a defined loop concept")
  if FrontCheck.frontOK fi then
    -- `FrontNom.front_inconsistentNom`
    if let some n := inconsN then
      return if hasNom && (if h : n < nc then (fi.psi ⟨n, h⟩).isNone else false) then
        (true, s!"front checked true (inconsistent: nominal proxy {names.getD n ""} unsatisfiable)")
      else (false, "front checked false: an inconsistent answer outside the nominal check")
    return aboxGate fi.S Ab (atomicOK names roots pubM (fun b => (fi.psi b).isSome) Ab) s!"front checked true ({S.size} source axioms, {O.size} clauses, {fi.lem.size} lemmas{if loopRs.isEmpty then "" else s!", {loopRs.length} loop roles"}{if hasNom then s!", {nomInd.eraseDups.length} nominals" else ""})"
  else
    return (false, s!"front checked false ({fi.lem.size} lemmas): {frontWhy fi names rnames}")

end CBAlgCertCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | snap :: rest =>
    let t0 ← IO.monoMsNow
    let input ← IO.FS.readFile snap
    let outJ ← match rest with
      | o :: _ => do
        match Json.parse (← IO.FS.readFile o) with
        | .ok j => pure (some j)
        | .error e => IO.eprintln s!"cannot parse engine output: {e}"; return 2
      | _ => pure none
    let frontJ ← match rest with
      | [_, f] => do
        match Json.parse (← IO.FS.readFile f) with
        | .ok j => pure (some j)
        | .error e => IO.eprintln s!"cannot parse frontend source: {e}"; return 2
      | _ => pure none
    match Json.parse input with
    | .error e => IO.eprintln s!"cannot parse snapshot: {e}"; return 2
    | .ok j =>
      -- diagnostic only: the frontend half alone (never an acceptance)
      if (← IO.getEnv "CBALG_FRONT_ONLY").isSome then
        match frontJ with
        | some fj =>
          let r := match CBAlgCertCheck.frontRun j fj outJ with
            | .ok (_, m) => m
            | .error e => s!"front checked false: unsupported: {e}"
          let t1 ← IO.monoMsNow
          IO.println s!"FRONT-ONLY (diagnostic) {r} ({t1 - t0} ms)"
          return 4
        | none => IO.eprintln "CBALG_FRONT_ONLY needs FRONT.json"; return 2
      match CBAlgCertCheck.run j outJ with
      | .error e => IO.println s!"UNSUPPORTED {e}"; return 3
      | .ok (ok, msg, nomSt) =>
        let t1 ← IO.monoMsNow
        -- the frontend half, reported on the same first line
        let fmsg := match frontJ with
          | some fj => if ok then
              match CBAlgCertCheck.frontRun j fj outJ nomSt with
              | .ok (_, m) => "; " ++ m
              | .error e => s!"; front checked false: unsupported: {e}"
            else ""
          | none => ""
        let t2 ← IO.monoMsNow
        let (first, more) := match msg.splitOn "\n" with
          | f :: r => (f, r)
          | [] => (msg, [])
        IO.println s!"{if ok then "ACCEPT" else "REJECT"} {first}{fmsg} ({t1 - t0} ms{if frontJ.isSome && ok then s!", front {t2 - t1} ms" else ""})"
        for l in more do IO.println l
        return (if ok then 0 else 1)
  | _ => IO.eprintln "usage: cbalg-cert-check SNAPSHOT.json [ENGINE_OUT.json [FRONT.json]]"; return 2
