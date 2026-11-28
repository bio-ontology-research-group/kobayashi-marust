import ContextCalculus.CBAlg.CertCheck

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

/-- The decoded snapshot and, per context, the query concept id. -/
def decSnap (j : Json) :
    Except String (Snap (Fin nf) (Fin nc) (Fin nr) × List (Option Nat)) := do
  let ont ← (← getArr j "source_ontology").toList.mapM (decOClause nf nc nr)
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
  return (⟨ont, out.toList, true⟩, qs.toList)

end

/-- Published rows of `km engine` output: name ↦ superclass names. -/
def published (j : Json) : Except String (Std.HashMap String (Array String)) := do
  let subs ← j.getObjVal? "subsumptions"
  let obj ← subs.getObj?
  let mut m : Std.HashMap String (Array String) := {}
  for ⟨k, v⟩ in obj.toArray do
    let arr ← v.getArr?
    m := m.insert k (← arr.mapM (·.getStr?))
  return m

def run (snapJ : Json) (outJ : Option Json) : Except String (Bool × String) := do
  let nf := (← getNat snapJ "function_count") + 1
  let nc ← getNat snapJ "concept_count"
  let nr ← getNat snapJ "role_count"
  let names ← (← getArr snapJ "concept_names").mapM (·.getStr?)
  if (← getNat snapJ "pending_messages") != 0 then throw "pending messages"
  if (← (← snapJ.getObjVal? "message_truncated").getBool?) then throw "message cap truncated"
  let (s, qs) ← decSnap nf nc nr snapJ
  let ok := s.check Fin.val Fin.val
  if !ok then return (false, "closure or shape check failed")
  let pub ← match outJ with
    | some o => do pure (some (← published o))
    | none => pure none
  let mut roots := 0
  let mut consistentWitness := false
  let mut missing : Array String := #[]
  let mut idx := 0
  for (c, q) in s.ctxs.zip qs do
    if c.root then
      roots := roots + 1
      let bot := c.S.any (fun l => l.1.isEmpty && l.2.isEmpty)
      if !bot then consistentWitness := true
      match q with
      | some a =>
        if c.core.map (fun x => match x with | .cx b => some b.val | _ => none) != [some a] then
          missing := missing.push s!"root {idx}: core is not the query concept"
        let aname := names[a]!
        let units := c.S.filterMap (fun l =>
          if l.1.isEmpty then match l.2 with
            | [.cx b] => some b.val
            | _ => none
          else none)
        match pub with
        | some m =>
          let row := m.getD aname #[]
          if bot then
            if !row.contains "owl:Nothing" then
              missing := missing.push s!"{aname}: empty clause but owl:Nothing not published"
          else
            for b in units do
              let bn := names[b]!
              if b != a && bn != "owl:Thing" && !row.contains bn then
                missing := missing.push s!"{aname} ⊑ {bn} entailed (unit) but not published"
        | none => pure ()
      | none => pure ()
    idx := idx + 1
  let msg := s!"accepted: {s.ctxs.length} contexts, {roots} roots, ontology {s.O.length} clauses; " ++
    s!"consistent witness {consistentWitness}; missing {missing.size}" ++
    (if missing.isEmpty then "" else "\n" ++ "\n".intercalate (missing.toList.take 20))
  return (missing.isEmpty, msg)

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
