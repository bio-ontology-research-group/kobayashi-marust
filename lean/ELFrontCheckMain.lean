import ContextCalculus.ELFrontCheckDefs

/-!
# `el-front-check DUMP`: the per-run EL frontend check

Reads the dump written by the EL worker (`engine/src/elfront.rs`), runs
`ContextCalculus.ELFrontCheck.check` and prints `ACCEPT ...` or `REJECT ...`
on the first line. `ELFrontCheck.front_exact` (in `ELFrontCheck.lean`) is the
theorem about `check`: when it answers `true`, the worker clauses and the
source have the same subsumptions between named classes and the same
consistency. The parser below is trusted (it reads numbers and names).
-/

open ContextCalculus.ELFrontCheck

structure P where
  b : ByteArray
  i : Nat

namespace P

def ws (p : P) : P := Id.run do
  let mut i := p.i
  while i < p.b.size && (p.b.get! i == 32 || p.b.get! i == 10 || p.b.get! i == 13) do
    i := i + 1
  return { p with i }

def nat (p : P) : Nat × P := Id.run do
  let p := p.ws
  let mut i := p.i
  let mut n := 0
  while i < p.b.size && p.b.get! i ≥ 48 && p.b.get! i ≤ 57 do
    n := n * 10 + (p.b.get! i - 48).toNat
    i := i + 1
  return (n, { p with i })

/-- One token (non-space bytes). -/
def tok (p : P) : String × P := Id.run do
  let p := p.ws
  let mut i := p.i
  while i < p.b.size && p.b.get! i != 32 && p.b.get! i != 10 do
    i := i + 1
  return (String.fromUTF8! (p.b.extract p.i i), { p with i })

/-- The rest of the line (a name), after one space. -/
def line (p : P) : String × P := Id.run do
  let mut i := p.i
  while i < p.b.size && p.b.get! i != 10 do
    i := i + 1
  let s := String.fromUTF8! (p.b.extract p.i i)
  return (s, { p with i := i + 1 })

def nats (p : P) (k : Nat) : List Nat × P := Id.run do
  let mut p := p
  let mut out : Array Nat := #[]
  for _ in [0:k] do
    let (n, q) := p.nat
    out := out.push n
    p := q
  return (out.toList, p)

def expect (p : P) (t : String) : Except String P :=
  let (s, q) := p.tok
  if s == t then .ok q else .error s!"expected {t}, got {s}"

end P

def parseNode (p : P) : Except String (Node × P) := do
  let (t, p) := p.tok
  match t with
  | "c" => let (i, p) := p.nat; return (.cls i, p)
  | "t" => return (.top, p)
  | "b" => return (.bot, p)
  | "a" =>
      let (k, p) := p.nat
      let (cs, p) := p.nats k
      return (.and cs, p)
  | "e" =>
      let (r, p) := p.nat
      let (c, p) := p.nat
      return (.ex r c, p)
  | _ => throw s!"bad node {t}"

def parseAx (p : P) : Except String (SAx × P) := do
  let (t, p) := p.tok
  let two (f : Nat → Nat → SAx) : Except String (SAx × P) :=
    let (a, p) := p.nat
    let (b, p) := p.nat
    .ok (f a b, p)
  let one (f : Nat → SAx) : Except String (SAx × P) :=
    let (a, p) := p.nat
    .ok (f a, p)
  match t with
  | "s" => two .sub
  | "q" => two .equiv
  | "d" => two .disj
  | "o" => two .dom
  | "i" => two .rsub
  | "h" =>
      let (a, p) := p.nat
      let (b, p) := p.nat
      let (c, p) := p.nat
      return (.chain a b c, p)
  | "T" => one .trans
  | "F" => one .refl
  | "Y" => one .sym
  | _ => throw s!"bad axiom {t}"

def parseDump (b : ByteArray) : Except String Dump := do
  let p : P := ⟨b, 0⟩
  let p ← p.expect "KMELFRONT"
  let p ← p.expect "1"
  -- names
  let p ← p.expect "N"
  let (n, p) := p.nat
  let mut p := { p with i := p.i + 1 }
  let mut names : Array String := Array.mkEmpty n
  for _ in [0:n] do
    let (s, q) := p.line
    names := names.push s
    p := q
  -- atoms
  p ← p.expect "A"
  let (n, q) := p.nat
  p := q
  let mut atoms : Array (List Nat) := Array.mkEmpty n
  for _ in [0:n] do
    let (r, q) := p.nats 8
    atoms := atoms.push r
    p := q
  p ← p.expect "C"
  let (n, q) := p.nat
  p := q
  let mut cls : Array (List Nat) := Array.mkEmpty n
  for _ in [0:n] do
    let (r, q) := p.nats 3
    cls := cls.push r
    p := q
  p ← p.expect "X"
  let (n, q) := p.nat
  p := q
  let mut nodes : Array Node := Array.mkEmpty n
  for _ in [0:n] do
    let (x, q) ← parseNode p
    nodes := nodes.push x
    p := q
  p ← p.expect "S"
  let (n, q) := p.nat
  p := q
  let mut axs : Array SAx := Array.mkEmpty n
  for _ in [0:n] do
    let (x, q) ← parseAx p
    axs := axs.push x
    p := q
  p ← p.expect "R"
  let (n, q) := p.nat
  p := q
  let mut cr : Array (List Nat) := Array.mkEmpty n
  for _ in [0:n] do
    let (k, q) := p.nat
    let (l, q) := q.nats k
    cr := cr.push l
    p := q
  p ← p.expect "F"
  let (n, q) := p.nat
  p := q
  let mut fr : Array Nat := Array.mkEmpty n
  for _ in [0:n] do
    let (k, q) := p.nat
    fr := fr.push k
    p := q
  p ← p.expect "END"
  return { names, atoms, cls, nodes, axs, cr, fr }

/-- Why `check` failed (diagnostics only; the decision is `check`). -/
def explain (d : Dump) : String := Id.run do
  let C0 := mkCtx d
  let C := withTab C0 (pruneTab C0 (candTab C0) 12)
  let nn := d.names.size
  let nm (k : Nat) := d.names.getD k "?"
  let showL (l : ContextCalculus.CheckerTerm.FLit) : String := match l with
    | .P (.concept k t) => s!"{nm k}({repr t})"
    | .P (.role k s t) => s!"{nm k}({repr s},{repr t})"
    | _ => "eq"
  let showC (c : ContextCalculus.CheckerTerm.FCL) : String :=
    s!"{", ".intercalate (c.body.map showL)} -> {", ".intercalate (c.head.map showL)}"
  let bad := C.cl.filter fun c => !C.sndOK c
  let mut out := s!"clauses {C.cl.size} unsound {bad.size}"
  for c in bad.toList.take 3 do
    out := out ++ s!" | {showC c}"
  let badAx := d.axs.filter fun a => !C.axOK a
  out := out ++ s!"; axioms {d.axs.size} unproved {badAx.size}"
  for a in badAx.toList.take 3 do
    out := out ++ s!" | {repr a}"
  let badT := C.tab.filter fun e => !C.entryOK e
  out := out ++ s!"; table {C.tab.size} failing {badT.size}"
  let badN := C.cl.filter fun c => !((c.body ++ c.head).all fun l => match l with
    | .P (.concept k _) => C.named k || isInternal (d.names.getD k "")
    | _ => true)
  out := out ++ s!"; uncovered {badN.size}; names {nn}"
  return out

/-- Phase timings (diagnostics only). -/
def profile (d : Dump) : IO Unit := do
  let t0 ← IO.monoMsNow
  let C := mkCtx d
  IO.println s!"ctx {C.cl.size}"
  let t1 ← IO.monoMsNow
  let ct := candTab C
  IO.println s!"candTab {ct.size} {t1 - t0} ms ctx"
  let t2 ← IO.monoMsNow
  let pt := pruneTab C ct 12
  let t3 ← IO.monoMsNow
  IO.println s!"prune {pt.size} cand {t2 - t1} ms prune {t3 - t2} ms"
  let C' := withTab C pt
  let kind (c : ContextCalculus.CheckerTerm.FCL) : Nat := match c with
    | ⟨[.P (.concept _ (.var 0))], [.P (.concept _ (.var 0))]⟩ => 0
    | ⟨[.P (.concept _ (.var 0))], [.P (.concept _ (.app _ _))]⟩ => 1
    | ⟨[.P (.concept _ (.var 0))], [.P (.role _ _ _)]⟩ => 2
    | ⟨[_, _], [.P (.concept _ (.var 1))]⟩ => 3
    | _ => 4
  for k in [0:5] do
    let part := C'.cl.filter fun c => kind c == k
    let ta ← IO.monoMsNow
    let ok := part.all C'.sndOK
    let tb ← IO.monoMsNow
    IO.println s!"kind {k}: {part.size} clauses {ok} {tb - ta} ms"
  let t4 ← IO.monoMsNow
  IO.println s!"rax {C'.rax.length}"
  let ta ← IO.monoMsNow
  let b1 := C'.tab.all fun e => C'.baseOK 4 e.1 e.2.1 e.2.2
  let tb ← IO.monoMsNow
  IO.println s!"base {b1} {tb - ta} ms"
  let b2 := C'.tab.all fun e => C'.rax.all (C'.entryAx e.1 e.2.1 e.2.2)
  let tc ← IO.monoMsNow
  IO.println s!"rax obligations {b2} {tc - tb} ms"
  let s2 := C'.tab.all C'.entryOK
  let t5 ← IO.monoMsNow
  IO.println s!"tab {s2} {t5 - t4} ms"
  let s3 := d.axs.all C'.axOK
  let t6 ← IO.monoMsNow
  IO.println s!"ax {s3} {t6 - t5} ms"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--profile", path] =>
      let b ← IO.FS.readBinFile path
      match parseDump b with
      | .error e => IO.println e; return 1
      | .ok d => profile d; return 0
  | [path] =>
      let t0 ← IO.monoMsNow
      let b ← IO.FS.readBinFile path
      match parseDump b with
      | .error e =>
          IO.println s!"REJECT parse error: {e}"
          return 1
      | .ok d =>
          let t1 ← IO.monoMsNow
          if check d then
            let t2 ← IO.monoMsNow
            IO.println s!"ACCEPT el front checked true: {d.cls.size} clauses, {d.axs.size} source axioms, parse {t1 - t0} ms, check {t2 - t1} ms"
            return 0
          else
            IO.println s!"REJECT el front checked false: {explain d}"
            return 1
  | _ =>
      IO.println "usage: el-front-check DUMP"
      return 2
