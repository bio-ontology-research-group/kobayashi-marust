import ContextCalculus.CBAlg.CertHist
import ContextCalculus.CBAlg.CertCheckE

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
        ("succ", sE.succAll fr rid ct u), ("rsucc", sE.rsuccAll fr rid ct c), ("shape", sE.shapeOK fr c)]
      match parts.find? (fun p => !p.2) with
      | some (n, _) => why := s!"context {u.val} (root {c.root}): {n}"
      | none => pure ()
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
  let sound ← match decSnap nf nc nr snapJ (some O') with
    | .error e => if (snapJ.getObjVal? "insertion_history" |>.toOption |>.isSome) then
        return (false, s!"history: snapshot not equality-free ({e})") else pure none
    | .ok (s, _) => match histCheck nf nc nr snapJ s omap with
      | .ok (some true) => pure (some (s.ctxs.toList.map (rootInfo nf nc nr)))
      | .ok (some false) => return (false, "history check failed")
      | .ok none => pure none
      | .error e => return (false, s!"history: {e}")
  compare names (sE.ctxs.toList.map (rootInfoE nf nc nr)) sound qs outJ sE.ctxs.size sE.O.length

end E

def run (snapJ : Json) (outJ : Option Json) : Except String (Bool × String) := do
  let nf := (← getNat snapJ "function_count") + 1
  let nc ← getNat snapJ "concept_count"
  let nr ← getNat snapJ "role_count"
  let names ← (← getArr snapJ "concept_names").mapM (·.getStr?)
  if (← getNat snapJ "pending_messages") != 0 then throw "pending messages"
  if (← (← snapJ.getObjVal? "message_truncated").getBool?) then throw "message cap truncated"
  if ← hasEq snapJ then return ← runE nf nc nr snapJ outJ
  let (s, qs) ← decSnap nf nc nr snapJ
  let ct ← concTie nc snapJ
  let ok := s.check Fin.val Fin.val ct
  if !ok then return (false, "closure or shape check failed")
  let sound ← match histCheck nf nc nr snapJ s with
    | .ok (some true) => pure (some (s.ctxs.toList.map (rootInfo nf nc nr)))
    | .ok (some false) => return (false, "history check failed")
    | .ok none => pure none
    | .error e => return (false, s!"history: {e}")
  compare names (s.ctxs.toList.map (rootInfo nf nc nr)) sound qs outJ s.ctxs.size s.O.length


end CBAlgCertCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | snap :: rest =>
    let t0 ← IO.monoMsNow
    let input ← IO.FS.readFile snap
    let outJ ← match rest with
      | [o] => do
        match Json.parse (← IO.FS.readFile o) with
        | .ok j => pure (some j)
        | .error e => IO.eprintln s!"cannot parse engine output: {e}"; return 2
      | _ => pure none
    match Json.parse input with
    | .error e => IO.eprintln s!"cannot parse snapshot: {e}"; return 2
    | .ok j =>
      match CBAlgCertCheck.run j outJ with
      | .error e => IO.println s!"UNSUPPORTED {e}"; return 3
      | .ok (ok, msg) =>
        let t1 ← IO.monoMsNow
        IO.println s!"{if ok then "ACCEPT" else "REJECT"} {msg} ({t1 - t0} ms)"
        return (if ok then 0 else 1)
  | _ => IO.eprintln "usage: cbalg-cert-check SNAPSHOT.json [ENGINE_OUT.json]"; return 2
