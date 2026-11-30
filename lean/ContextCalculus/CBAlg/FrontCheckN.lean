import ContextCalculus.CBAlg.FrontCheckQ

/-!
# The frontend half with number restrictions `≤ n R.C` and `≥ n R.C`

Generalises `FrontCheckQ` (at most one) to any number.  The source keeps
`G ⊑ ≤n R.C` and `G ⊑ ≥n R.C` (right sides, also as conjuncts) as constraints
`(G, R, C, n)`: `AtMostN` (no `n+1` distinct `R`-successors in `C`) and
`AtLeastN` (`n` distinct `R`-successors in `C`).

KM's clauses:

* `≤n`: a definer `Q` (`G(x) → Q(x)`) and the schema
  `Q(x) ∧ ⋀_{i ∈ zs} (R(x,z_i) ∧ P(z_i)) → ⋁_{i ≠ j} z_i ≈ z_j` over `n+1`
  neighbours `zs` (`qnOK`, atoms and equations in any order and orientation);
* `≥n`: a definer `Q` and `n` Skolem functions `f_k` with `Q(x) → R(x,f_k(x))`,
  `Q(x) → C(f_k(x))` and `Q(x) → f_i(x) ≉ f_j(x)` for `i ≠ j`.

Soundness (`modelN_of_dmodelN`): the Skolem functions of a `≥n` group are read
as the `n` distinct witnesses of one choice per element (`witL`, untrusted
table `gtab : f ↦ (constraint, position)`), so the inequations hold; every
disjunct of the definer's reading is below the guard of a constraint with the
same role and number whose filler is below the group's filler (`gsoundQ`).
The schema is sound by the pigeonhole reading of `AtMostN` (`nodup_map_or`).
Completeness (`dmodelN_of_modelE`): every `≤n` constraint has a schema clause
with its role (outside the closure set, not pruned), number and guard clauses;
every `≥n` constraint has a group of `n` functions whose role, filler and
inequation clauses are present (`gcomp`), so the model of `FrontCheckT` has the
`n` successors.  The other clauses (no schema, no table function) go to
`frontOKT`; they hold in the witness interpretation because they do not
mention a table function (`modelE_congr`).

Readouts `front_entailsN`, `front_unsatN`, `front_consistentN`.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc
  ContextCalculus.CBAlg.FrontTrans

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- A number restriction `G ⊑ ≤n R.C` or `G ⊑ ≥n R.C`: `(G, R, C, n)`. -/
abbrev NCon (Con Rol : Type) := GC Con Rol × DR Rol × GC Con Rol × ℕ

def AtMostN {D : Type} (I : DI Con Rol D) (q : NCon Con Rol) : Prop :=
  ∀ d (es : List D), gext I q.1 d → es.length = q.2.2.2 + 1 →
    (∀ e ∈ es, evalR I q.2.1 d e ∧ gext I q.2.2.1 e) → ¬ es.Nodup

def AtLeastN {D : Type} (I : DI Con Rol D) (q : NCon Con Rol) : Prop :=
  ∀ d, gext I q.1 d → ∃ es : List D, es.length = q.2.2.2 ∧ es.Nodup ∧
    ∀ e ∈ es, evalR I q.2.1 d e ∧ gext I q.2.2.1 e

def DModelN {D : Type} (I : DI Con Rol D) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) (Ln Lg : List (NCon Con Rol)) : Prop :=
  DModelT I S Fs Ts ∧ (∀ q ∈ Ln, AtMostN I q) ∧ ∀ q ∈ Lg, AtLeastN I q

def DEntailsN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ln Lg : List (NCon Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelN I S Fs Ts Ln Lg → ∀ d, I.conc A d → I.conc B d

def DUnsatN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ln Lg : List (NCon Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelN I S Fs Ts Ln Lg → ∀ d, ¬ I.conc A d

def DConsistentN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ln Lg : List (NCon Con Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelN I S Fs Ts Ln Lg

/-- Pigeonhole for lists: a map that loses `Nodup` identifies two members. -/
theorem nodup_map_or {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup) (h : ¬ (l.map f).Nodup) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ f x = f y := by
  by_contra hn
  push Not at hn
  exact h (List.Nodup.map_on (fun x hx y hy hxy => by_contra fun hne => hn x hx y hy hne hxy) hl)

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-! ## The `≤n` schema -/

structure QN (F Con Rol : Type) where
  Q : Con
  R : DR Rol
  P : Con
  zs : List ℕ

def pairIn (heq : List (OT F × OT F)) (i j : ℕ) : Bool :=
  heq.contains (.z i, .z j) || heq.contains (.z j, .z i)

def bodyAtN (s : QN F Con Rol) (c : OA F Con Rol) : Bool :=
  c == .cx s.Q ||
  (match roleOf c with
    | some (R, .z i) => R == s.R && s.zs.contains i
    | _ => false) ||
  (match c with
    | .cn P (.z i) => P == s.P && s.zs.contains i
    | _ => false)

def eqAtN (s : QN F Con Rol) (p : OT F × OT F) : Bool :=
  match p with
  | (.z i, .z j) => i != j && s.zs.contains i && s.zs.contains j
  | _ => false

/-- `oc` is `Q(x) ∧ ⋀_{i ∈ zs} (R(x,z_i) ∧ P(z_i)) → ⋁_{i ≠ j} z_i ≈ z_j`. -/
def qnOK (oc : OClauseE F Con Rol) (s : QN F Con Rol) : Bool :=
  oc.head.isEmpty && oc.hne.isEmpty && decide s.zs.Nodup &&
  oc.body.all (bodyAtN s) && oc.body.contains (.cx s.Q) &&
  s.zs.all (fun i => oc.body.any (fun c => roleOf c == some (s.R, .z i)) &&
    oc.body.contains (.cn s.P (.z i))) &&
  oc.heq.all (eqAtN s) &&
  s.zs.all (fun i => s.zs.all (fun j => i == j || pairIn oc.heq i j))

/-- Untrusted: read the schema off a clause. -/
def qfindN (oc : OClauseE F Con Rol) : Option (QN F Con Rol) :=
  match oc.body.filterMap cxOf with
  | [Q] =>
    let zs := oc.body.filterMap (fun c => match roleOf c with
      | some (_, .z i) => some i
      | _ => none)
    match oc.body.findSome? (fun c => match roleOf c with
        | some (R, .z _) => some R
        | _ => none),
      oc.body.findSome? (fun c => match c with
        | .cn P (.z _) => some P
        | _ => none) with
    | some R, some P =>
      let s : QN F Con Rol := ⟨Q, R, P, zs⟩
      if qnOK oc s then some s else none
    | _, _ => none
  | _ => none

def isQN (oc : OClauseE F Con Rol) : Bool := (qfindN oc).isSome

/-! ## The `≥n` groups -/

/-- Function symbols of a clause term. -/
def tFree (gtab : F → Option (ℕ × ℕ)) : OT F → Bool
  | .z _ => true
  | .f g => (gtab g).isNone

def aFree (gtab : F → Option (ℕ × ℕ)) : OA F Con Rol → Bool
  | .cx _ => true
  | .cn _ t => tFree gtab t
  | .out _ t => tFree gtab t
  | .inn _ t => tFree gtab t

/-- The clause mentions no table function. -/
def freeB (gtab : F → Option (ℕ × ℕ)) (oc : OClauseE F Con Rol) : Bool :=
  oc.body.all (aFree gtab) && oc.head.all (aFree gtab) &&
  oc.heq.all (fun p => tFree gtab p.1 && tFree gtab p.2) &&
  oc.hne.all (fun p => tFree gtab p.1 && tFree gtab p.2)

def roleAt (R : DR Rol) (t : OT F) : OA F Con Rol :=
  match R with
  | .nm r => .out r t
  | .iv r => .inn r t

theorem roleOf_roleAt (R : DR Rol) (t : OT F) : roleOf (roleAt (Con := Con) R t) = some (R, t) := by
  cases R <;> rfl

/-- Input: `t.OE` is the whole clause list, `t.fi.O` its equality-free part
without the `≥n` clauses. -/
structure FInN (F Con Rol : Type) where
  t : FInT F Con Rol
  /-- the constraints `G ⊑ ≤n R.C` -/
  Ln : List (NCon Con Rol)
  /-- the constraints `G ⊑ ≥n R.C` -/
  Lg : List (NCon Con Rol)
  /-- the `≥n` Skolem functions: constraint index and position (untrusted) -/
  gtab : F → Option (ℕ × ℕ)
  /-- guard paths `A → … → Q` of clauses `a(x) → b(x)` (untrusted) -/
  gpath : List (Con × Con × List Con) := []

variable (x : FInN F Con Rol)

/-- The rest of the clause list, for `frontOKT`. -/
def tn : FInT F Con Rol :=
  { x.t with OE := x.t.OE.filter (fun oc => !isQN oc && freeB x.gtab oc) }

def entB (a b : DC Con Rol) : Bool := ent x.t.fi.fuel [] (.or (neg a) b)

/-- The schema holds in every source model. -/
def qnsound (s : QN F Con Rol) : Bool :=
  (disjs (psiC x.t.fi.psi s.Q)).all fun g => x.Ln.any fun c => c.2.1 == s.R &&
    s.zs.length == c.2.2.2 + 1 && entB x g (nnf true c.1) &&
    entB x (psiC x.t.fi.psi s.P) (nnf true c.2.2.1)

/-- Every disjunct of `Q`'s reading is below the guard of a `≥n` constraint
with the role and number of constraint `c` and a filler below `c`'s. -/
def gsoundQ (Q : Con) (c : NCon Con Rol) : Bool :=
  (disjs (psiC x.t.fi.psi Q)).all fun g => x.Lg.any fun c' => c'.2.1 == c.2.1 &&
    c'.2.2.2 == c.2.2.2 && entB x g (nnf true c'.1) && entB x (nnf true c'.2.2.1) (nnf true c.2.2.1)

/-- A table function: its constraint and position. -/
def gOf (g : F) : Option (NCon Con Rol × ℕ) :=
  match x.gtab g with
  | some (ci, k) => (x.Lg[ci]?).bind fun c => if k < c.2.2.2 then some (c, k) else none
  | none => none

/-- Structural equality of clauses. -/
def sameE (a b : OClauseE F Con Rol) : Bool :=
  decide (a.body = b.body) && decide (a.head = b.head) && decide (a.heq = b.heq) &&
    decide (a.hne = b.hne)

theorem sameE_eq {a b : OClauseE F Con Rol} (h : sameE a b = true) : a = b := by
  cases a; cases b
  simp only [sameE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- The three `≥n` clause forms. -/
inductive GF (F Con Rol : Type) where
  | role : Con → DR Rol → F → GF F Con Rol
  | conc : Con → Con → F → GF F Con Rol
  | ne : Con → F → F → GF F Con Rol

def gbuild : GF F Con Rol → OClauseE F Con Rol
  | .role Q R g => ⟨[.cx Q], [roleAt R (.f g)], [], []⟩
  | .conc Q P g => ⟨[.cx Q], [.cn P (.f g)], [], []⟩
  | .ne Q g g' => ⟨[.cx Q], [], [], [(.f g, .f g')]⟩

/-- Untrusted: the form of a clause. -/
def gform (oc : OClauseE F Con Rol) : Option (GF F Con Rol) :=
  match oc.body, oc.head, oc.hne with
  | [.cx Q], [.out r (.f g)], _ => some (.role Q (.nm r) g)
  | [.cx Q], [.inn r (.f g)], _ => some (.role Q (.iv r) g)
  | [.cx Q], [.cn P (.f g)], _ => some (.conc Q P g)
  | [.cx Q], [], [(.f g, .f g')] => some (.ne Q g g')
  | _, _, _ => none

def gfOK : GF F Con Rol → Bool
  | .role Q R g => match gOf x g with
    | some (c, _) => R == c.2.1 && gsoundQ x Q c
    | none => false
  | .conc Q P g => match gOf x g with
    | some (c, _) => gsoundQ x Q c && entB x (nnf true c.2.2.1) (psiC x.t.fi.psi P)
    | none => false
  | .ne Q g g' => match x.gtab g, x.gtab g', gOf x g with
    | some (ci, k), some (ci', k'), some (c, _) =>
      ci == ci' && k != k' && (gOf x g').isSome && gsoundQ x Q c
    | _, _, _ => false

/-- A clause with a table function is one of the three `≥n` forms. -/
def gOK (oc : OClauseE F Con Rol) : Bool :=
  match gform oc with
  | some f => sameE oc (gbuild f) && gfOK x f
  | none => false

def hasOE (oc : OClauseE F Con Rol) : Bool := x.t.OE.any (sameE oc)

/-- A path of clauses `a(x) → b₁(x)`, `b₁(x) → b₂(x)`, …, ending in `Q`. -/
def chainOK (Q : Con) : Con → List Con → Bool
  | a, [] => a == Q
  | a, b :: bs => guardB ⟨x.t, []⟩ (.atom a) b && chainOK Q b bs

def pathOf (A Q : Con) : List Con :=
  ((x.gpath.find? (fun p => p.1 == A && p.2.1 == Q)).map (·.2.2)).getD []

/-- `G(x) → Q(x)` holds in every clause model: a path of clauses from the
name `G` (possibly empty: `G = Q`), or a guard clause. -/
def guardN (G : GC Con Rol) (Q : Con) : Bool :=
  (match G with
    | .atom A => chainOK x Q A (pathOf x A Q)
    | _ => false) || guardB ⟨x.t, []⟩ G Q

/-- A `≥n` constraint is enforced by a group of `n` functions. -/
def gcompG (c : NCon Con Rol) (Q : Con) (gs : List F) : Bool :=
  guardN x c.1 Q && gs.length == c.2.2.2 && decide gs.Nodup &&
  !(x.t.Tc.contains c.2.1.sym) &&
  gs.all (fun g => hasOE x ⟨[.cx Q], [roleAt c.2.1 (.f g)], [], []⟩ &&
    match c.2.2.1 with
    | .top => true
    | .atom A => hasOE x ⟨[.cx Q], [.cn A (.f g)], [], []⟩
    | _ => false) &&
  gs.all (fun g => gs.all (fun g' => g == g' ||
    hasOE x ⟨[.cx Q], [], [], [(.f g, .f g')]⟩ || hasOE x ⟨[.cx Q], [], [], [(.f g', .f g)]⟩))

/-- A `≤n` constraint is enforced by a schema clause. -/
def qncomp (c : NCon Con Rol) : Bool :=
  x.t.OE.any fun oc => match qfindN oc with
    | some s => qnOK oc s && s.R == c.2.1 && s.zs.length == c.2.2.2 + 1 &&
        !(x.t.Tc.contains s.R.sym) && x.t.fi.pru.all (fun p => p.1 != s.R.sym) &&
        guardN x c.1 s.Q && guardN x c.2.2.1 s.P
    | none => false

def frontOKN (gw : List (Con × List F)) : Bool :=
  frontOKT (tn x) &&
  x.t.OE.all (fun oc => if isQN oc then
      (match qfindN oc with
        | some s => qnOK oc s && qnsound x s
        | none => false)
    else freeB x.gtab oc || gOK x oc) &&
  x.Ln.all (qncomp x) &&
  x.Lg.length == gw.length &&
  (x.Lg.zip gw).all (fun p => gcompG x p.1 p.2.1 p.2.2)

/-! ## Soundness -/

section Sound

variable {D : Type} (I : DI Con Rol D)

/-- One choice of `n` distinct witnesses per element and constraint. -/
noncomputable def witL (q : NCon Con Rol) (d : D) : List D := by
  classical
  exact if h : ∃ es : List D, es.length = q.2.2.2 ∧ es.Nodup ∧
      ∀ e ∈ es, evalR I q.2.1 d e ∧ gext I q.2.2.1 e then h.choose else []

theorem witL_spec {q : NCon Con Rol} {d : D} (h : ∃ es : List D, es.length = q.2.2.2 ∧ es.Nodup ∧
      ∀ e ∈ es, evalR I q.2.1 d e ∧ gext I q.2.2.1 e) :
    (witL I q d).length = q.2.2.2 ∧ (witL I q d).Nodup ∧
      ∀ e ∈ witL I q d, evalR I q.2.1 d e ∧ gext I q.2.2.1 e := by
  classical
  unfold witL
  rw [dif_pos h]
  exact h.choose_spec

/-- The witness interpretation: table functions pick the witnesses. -/
noncomputable def jOfN : Interp F Con Rol D :=
  ⟨(jOf x.t.fi I).conc, (jOf x.t.fi I).role, fun g d => match gOf x g with
    | some (c, k) => (witL I c d).getD k d
    | none => (jOf x.t.fi I).fn g d⟩

theorem evalO_free {d : D} {e : ℕ → D} {t : OT F} (h : tFree x.gtab t = true) :
    evalO (jOfN x I) d e t = evalO (jOf x.t.fi I) d e t := by
  cases t with
  | z j => rfl
  | f g =>
    simp only [tFree, Option.isNone_iff_eq_none] at h
    simp only [evalO, jOfN, gOf, h]

theorem holdsO_free {d : D} {e : ℕ → D} {a : OA F Con Rol} (h : aFree x.gtab a = true) :
    holdsO (jOfN x I) d e a ↔ holdsO (jOf x.t.fi I) d e a := by
  cases a with
  | cx A => exact Iff.rfl
  | cn A t => simp only [holdsO]; rw [evalO_free x I h]; exact Iff.rfl
  | out R t => simp only [holdsO]; rw [evalO_free x I h]; exact Iff.rfl
  | inn R t => simp only [holdsO]; rw [evalO_free x I h]; exact Iff.rfl

/-- **Clauses without table functions** keep their truth value. -/
theorem modelE_congr {oc : OClauseE F Con Rol} (hf : freeB x.gtab oc = true)
    (h : ModelE (jOf x.t.fi I) [oc]) : ModelE (jOfN x I) [oc] := by
  intro oc' hoc d e hb
  rw [List.mem_singleton] at hoc; subst hoc
  simp only [freeB, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  rcases h oc' (List.mem_singleton_self _) d e (fun a ha => (holdsO_free x I (h1 a ha)).1 (hb a ha))
    with ⟨a, ha, hh⟩ | ⟨p, hp, hq⟩ | ⟨p, hp, hq⟩
  · exact Or.inl ⟨a, ha, (holdsO_free x I (h2 a ha)).2 hh⟩
  · have := h3 p hp
    simp only [Bool.and_eq_true] at this
    refine Or.inr (Or.inl ⟨p, hp, ?_⟩)
    rw [evalO_free x I this.1, evalO_free x I this.2]; exact hq
  · have := h4 p hp
    simp only [Bool.and_eq_true] at this
    refine Or.inr (Or.inr ⟨p, hp, ?_⟩)
    rw [evalO_free x I this.1, evalO_free x I this.2]; exact hq

theorem entB_sound {a b : DC Con Rol} (h : entB x a b = true) (d : D) (ha : ext I a d) : ext I b d := by
  have := ent_sound _ _ _ h D I (by simp) d
  simp only [ext] at this
  exact this.resolve_left (by rw [ext_neg]; exact not_not.2 ha)

theorem nnf_true_iff (c : GC Con Rol) (d : D) : ext I (nnf true c) d ↔ gext I c d := by
  simpa using ext_nnf I c true d

variable {x I}

theorem gsoundQ_spec (hLg : ∀ q ∈ x.Lg, AtLeastN I q) {Q : Con} {c : NCon Con Rol}
    (h : gsoundQ x Q c = true) {d : D} (hQ : ext I (psiC x.t.fi.psi Q) d) :
    (witL I c d).length = c.2.2.2 ∧ (witL I c d).Nodup ∧
      ∀ e ∈ witL I c d, evalR I c.2.1 d e ∧ gext I c.2.2.1 e := by
  apply witL_spec
  obtain ⟨g, hg, hgd⟩ := (ext_disjs I _ d).1 hQ
  obtain ⟨c', hc', hcc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h g hg)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcc
  obtain ⟨⟨⟨hR, hn⟩, hG⟩, hC⟩ := hcc
  obtain ⟨es, hl, hnd, hes⟩ := hLg c' hc' d ((nnf_true_iff I _ d).1 (entB_sound x I hG d hgd))
  refine ⟨es, hn ▸ hl, hnd, fun e he => ⟨hR ▸ (hes e he).1, ?_⟩⟩
  exact (nnf_true_iff I _ e).1 (entB_sound x I hC e ((nnf_true_iff I _ e).2 (hes e he).2))

theorem gOf_spec {g : F} {c : NCon Con Rol} {k : ℕ} (h : gOf x g = some (c, k)) :
    ∃ ci, x.gtab g = some (ci, k) ∧ x.Lg[ci]? = some c ∧ k < c.2.2.2 := by
  unfold gOf at h
  split at h
  · rename_i ci k' hg
    cases hc : x.Lg[ci]? with
    | none => rw [hc] at h; simp at h
    | some c' =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ci, hg, hc, hk⟩
  · simp at h

theorem fn_jOfN {g : F} {c : NCon Con Rol} {k : ℕ} (h : gOf x g = some (c, k)) (d : D) :
    (jOfN x I).fn g d = (witL I c d).getD k d := by
  simp only [jOfN, h]

theorem getD_lt {l : List D} {k : ℕ} {d : D} (hk : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem getD_mem {l : List D} {k : ℕ} {d : D} (hk : k < l.length) : l.getD k d ∈ l := by
  rw [getD_lt hk]; exact List.getElem_mem hk

/-- The `≥n` clauses hold in the witness interpretation. -/
theorem gOK_sound (hLg : ∀ q ∈ x.Lg, AtLeastN I q) {oc : OClauseE F Con Rol} (h : gOK x oc = true) :
    ModelE (jOfN x I) [oc] := by
  unfold gOK at h
  cases hf : gform oc with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hok⟩ := h
    have := sameE_eq hs
    subst this
    intro oc' hoc d e hb
    rw [List.mem_singleton] at hoc; subst hoc
    cases f with
    | role Q R g =>
      have hQ : ext I (psiC x.t.fi.psi Q) d := hb (.cx Q) (List.mem_singleton_self _)
      simp only [gfOK] at hok
      split at hok
      · rename_i c k hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hl, -, hw⟩ := gsoundQ_spec hLg hok.2 hQ
        obtain ⟨-, -, -, hk⟩ := gOf_spec hg
        refine Or.inl ⟨roleAt R (.f g), List.mem_singleton_self _, ?_⟩
        rw [holds_role _ d e (roleOf_roleAt R _)]
        show evalR I R d ((jOfN x I).fn g d)
        rw [fn_jOfN hg, hok.1]
        exact (hw _ (getD_mem (hl ▸ hk))).1
      · cases hok
    | conc Q P g =>
      have hQ : ext I (psiC x.t.fi.psi Q) d := hb (.cx Q) (List.mem_singleton_self _)
      simp only [gfOK] at hok
      split at hok
      · rename_i c k hg
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hl, -, hw⟩ := gsoundQ_spec hLg hok.1 hQ
        obtain ⟨-, -, -, hk⟩ := gOf_spec hg
        refine Or.inl ⟨.cn P (.f g), List.mem_singleton_self _, ?_⟩
        show ext I (psiC x.t.fi.psi P) ((jOfN x I).fn g d)
        rw [fn_jOfN hg]
        exact entB_sound x I hok.2 _ ((nnf_true_iff I _ _).2 (hw _ (getD_mem (hl ▸ hk))).2)
      · cases hok
    | ne Q g g' =>
      have hQ : ext I (psiC x.t.fi.psi Q) d := hb (.cx Q) (List.mem_singleton_self _)
      simp only [gfOK] at hok
      split at hok
      · rename_i ci k ci' k' c k0 h1 h2 h3
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hok
        obtain ⟨⟨⟨hci, hkk⟩, ⟨⟨c', k1⟩, hg'⟩⟩, hs⟩ := hok
        obtain ⟨cj, hcj, hLc, hk0⟩ := gOf_spec h3
        rw [h1] at hcj; simp only [Option.some.injEq, Prod.mk.injEq] at hcj
        obtain ⟨rfl, rfl⟩ := hcj
        obtain ⟨cj', hcj', hLc', hk1⟩ := gOf_spec hg'
        rw [h2] at hcj'; simp only [Option.some.injEq, Prod.mk.injEq] at hcj'
        obtain ⟨rfl, rfl⟩ := hcj'
        subst hci
        rw [hLc] at hLc'; simp only [Option.some.injEq] at hLc'; subst hLc'
        obtain ⟨hl, hnd, -⟩ := gsoundQ_spec hLg hs hQ
        refine Or.inr (Or.inr ⟨(.f g, .f g'), List.mem_singleton_self _, ?_⟩)
        show (jOfN x I).fn g d ≠ (jOfN x I).fn g' d
        rw [fn_jOfN h3, fn_jOfN hg', getD_lt (hl ▸ hk0), getD_lt (hl ▸ hk1)]
        intro hEq
        exact hkk ((List.Nodup.getElem_inj_iff hnd).1 hEq)
      · cases hok

theorem qnOK_spec {oc : OClauseE F Con Rol} {s : QN F Con Rol} (h : qnOK oc s = true) :
    oc.head = [] ∧ oc.hne = [] ∧ s.zs.Nodup ∧ (∀ c ∈ oc.body, bodyAtN s c = true) ∧
    .cx s.Q ∈ oc.body ∧
    (∀ i ∈ s.zs, (∃ c ∈ oc.body, roleOf c = some (s.R, .z i)) ∧ .cn s.P (.z i) ∈ oc.body) ∧
    (∀ p ∈ oc.heq, eqAtN s p = true) ∧
    (∀ i ∈ s.zs, ∀ j ∈ s.zs, i = j ∨ pairIn oc.heq i j = true) := by
  simp only [qnOK, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The `≤n` schema holds in every source model (pigeonhole). -/
theorem modelN_schema (hLn : ∀ q ∈ x.Ln, AtMostN I q) {oc : OClauseE F Con Rol} {s : QN F Con Rol}
    (h1 : qnOK oc s = true) (h2 : qnsound x s = true) : ModelE (jOfN x I) [oc] := by
  intro oc' hoc d e hbody
  rw [List.mem_singleton] at hoc; subst hoc
  obtain ⟨-, -, hnd, -, hQm, hzs, -, hpairs⟩ := qnOK_spec h1
  have hQ : ext I (psiC x.t.fi.psi s.Q) d := hbody _ hQm
  obtain ⟨g, hg, hgd⟩ := (ext_disjs I _ d).1 hQ
  obtain ⟨c, hc, hcc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h2 g hg)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcc
  obtain ⟨⟨⟨hR, hn⟩, hG⟩, hC⟩ := hcc
  have hsucc : ∀ i ∈ s.zs, evalR I c.2.1 d (e i) ∧ gext I c.2.2.1 (e i) := by
    intro i hi
    obtain ⟨⟨a, ha, hra⟩, hP⟩ := hzs i hi
    have r := (holds_role _ d e hra).1 (hbody a ha)
    refine ⟨hR ▸ r, (nnf_true_iff I _ _).1 (entB_sound x I hC _ (hbody _ hP))⟩
  have hnot := hLn c hc d (s.zs.map e) ((nnf_true_iff I _ d).1 (entB_sound x I hG d hgd))
    (by rw [List.length_map, hn]) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hsucc i hi)
  obtain ⟨i, hi, j, hj, hij, hEq⟩ := nodup_map_or hnd hnot
  rcases hpairs i hi j hj with h | h
  · exact absurd h hij
  · simp only [pairIn, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact Or.inr (Or.inl ⟨_, h, hEq⟩)
    · exact Or.inr (Or.inl ⟨_, h, hEq.symm⟩)

theorem mem_tn {oc : OClauseE F Con Rol} :
    oc ∈ (tn x).OE ↔ oc ∈ x.t.OE ∧ isQN oc = false ∧ freeB x.gtab oc = true := by
  simp [tn, List.mem_filter]

/-- **Soundness**: a model of the source gives a model of the whole clause list. -/
theorem modelN_of_dmodelN {gw : List (Con × List F)} (h : frontOKN x gw = true)
    (hI : DModelN I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg) : ModelE (jOfN x I) x.t.OE := by
  simp only [frontOKN, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hA⟩, -⟩, -⟩, -⟩ := h
  have hm : ModelE (jOf (tn x).fi I) (tn x).OE := modelT_of_dmodelT hT hI.1
  intro oc hoc
  have hc := hA oc hoc
  by_cases hq : isQN oc = true
  · rw [if_pos hq] at hc
    split at hc
    · rename_i s _
      simp only [Bool.and_eq_true] at hc
      exact modelN_schema hI.2.1 hc.1 hc.2 oc (List.mem_singleton_self _)
    · cases hc
  · rw [if_neg hq] at hc
    by_cases hf : freeB x.gtab oc = true
    · exact modelE_congr x I hf (fun oc' h' => by
        rw [List.mem_singleton] at h'; rw [h']
        exact hm oc (mem_tn.2 ⟨hoc, by simpa using hq, hf⟩)) oc (List.mem_singleton_self _)
    · have hg : gOK x oc = true := by simpa [hf] using hc
      exact gOK_sound hI.2.2 hg oc (List.mem_singleton_self _)

end Sound

/-! ## Completeness -/

section Compl

variable {x}

/-- A guard clause in a clause model. -/
theorem guardB_sound {D : Type} {J : Interp F Con Rol D} (hJ : ModelE J x.t.OE) {G : GC Con Rol}
    {Q : Con} (hg : guardB ⟨x.t, []⟩ G Q = true) (d : D)
    (hd : gext (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) G d) : J.conc Q d := by
  unfold guardB at hg
  split at hg
  · rename_i A
    obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 hg
    have ho' := sameOC_eq hs
    subst ho'
    obtain ⟨o', ho', he, hto⟩ := (mem_efree x.t).1 ho
    rcases hJ o' ho' d (fun _ => d) (by
        intro a ha
        have : a ∈ (toOC o').body := ha
        rw [hto, List.mem_singleton] at this
        subst this
        exact hd) with h3 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · obtain ⟨a, ha, hat⟩ := h3
      have : a ∈ (toOC o').head := ha
      rw [hto, List.mem_singleton] at this
      subst this
      exact hat
    · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
    · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
  · obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 hg
    have ho' := sameOC_eq hs
    subst ho'
    obtain ⟨o', ho', he, hto⟩ := (mem_efree x.t).1 ho
    rcases hJ o' ho' d (fun _ => d) (by
        intro a ha
        have : a ∈ (toOC o').body := ha
        rw [hto] at this
        simp at this) with h3 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · obtain ⟨a, ha, hat⟩ := h3
      have : a ∈ (toOC o').head := ha
      rw [hto, List.mem_singleton] at this
      subst this
      exact hat
    · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
    · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
  · cases hg

theorem guardN_sound {D : Type} {J : Interp F Con Rol D} (hJ : ModelE J x.t.OE) {G : GC Con Rol}
    {Q : Con} (hg : guardN x G Q = true) (d : D)
    (hd : gext (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) G d) : J.conc Q d := by
  unfold guardN at hg
  rcases Bool.or_eq_true_iff.1 hg with h | h
  · split at h
    · rename_i A
      have key : ∀ (l : List Con) (a : Con), chainOK x Q a l = true → J.conc a d → J.conc Q d := by
        intro l
        induction l with
        | nil =>
          intro a ha hJa
          simp only [chainOK, beq_iff_eq] at ha
          subst ha; exact hJa
        | cons b bs ih =>
          intro a ha hJa
          simp only [chainOK, Bool.and_eq_true] at ha
          exact ih b ha.2 (guardB_sound hJ ha.1 d hJa)
      exact key _ A h hd
    · cases h
  · exact guardB_sound hJ h d hd

/-- The closed model keeps a role outside the closure set that is not pruned. -/
theorem role_keep {D : Type} {J : Interp F Con Rol D} {R : DR Rol} (hRT : R.sym ∉ x.t.Tc)
    (hpru : ∀ p ∈ x.t.fi.pru, p.1 ≠ R.sym) (d e : D) :
    evalR (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) R d e ↔ evalR (dI J) R d e := by
  have hen : ∀ d e, (enl x.t.fi.pru J).role R.sym d e ↔ J.role R.sym d e := by
    intro d e
    simp only [enl]
    constructor
    · rintro (h1 | ⟨r, hr, -⟩)
      · exact h1
      · exact absurd rfl (hpru _ hr)
    · exact Or.inl
  cases R with
  | nm r =>
    exact (role_close_out (𝒯 := (· ∈ x.t.Tc)) hRT).trans (hen d e)
  | iv r =>
    exact (role_close_out (𝒯 := (· ∈ x.t.Tc)) hRT).trans (hen e d)

/-- The closed model contains every role edge of the clause model. -/
theorem role_up {D : Type} {J : Interp F Con Rol D} {R : DR Rol} {d e : D}
    (h : evalR (dI J) R d e) : evalR (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) R d e := by
  cases R with
  | nm r => exact role_close_of (Or.inl h)
  | iv r => exact role_close_of (Or.inl h)

theorem dmodelN_of_modelE {gw : List (Con × List F)} (h : frontOKN x gw = true) {D : Type}
    {J : Interp F Con Rol D} (hJ : ModelE J x.t.OE) :
    DModelN (dI (closeI (· ∈ x.t.Tc) (enl x.t.fi.pru J))) x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg := by
  simp only [frontOKN, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hT, -⟩, hC⟩, hlen⟩, hG⟩ := h
  have hJn : ModelE J (tn x).OE := fun oc hoc => hJ oc (mem_tn.1 hoc).1
  refine ⟨dmodelT_of_modelE hT hJn, fun c hc => ?_, fun c hc => ?_⟩
  · -- `≤n`
    obtain ⟨oc, hoc, hqc⟩ := List.any_eq_true.1 (hC c hc)
    split at hqc
    · rename_i s _
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, bne_iff_ne,
        ne_eq] at hqc
      obtain ⟨⟨⟨⟨⟨⟨h1, hR⟩, hn⟩, hTc⟩, hpru⟩, hgG⟩, hgC⟩ := hqc
      obtain ⟨hh, hne, hnd, hall, -, -, heqs, -⟩ := qnOK_spec h1
      have hRT : s.R.sym ∉ x.t.Tc := fun hm => by rw [List.contains_iff_mem.2 hm] at hTc; cases hTc
      intro d es hGd hl hes hesn
      -- the neighbour valuation: `z_i` is the member of `es` at `i`'s position in `zs`
      let ev : ℕ → D := fun i => es.getD (s.zs.idxOf i) d
      have hidx : ∀ i ∈ s.zs, s.zs.idxOf i < es.length := by
        intro i hi; rw [hl, ← hn]; exact List.idxOf_lt_length_of_mem hi
      have hev : ∀ i ∈ s.zs, ev i ∈ es := fun i hi => getD_mem (hidx i hi)
      have hbody : ∀ a ∈ oc.body, holdsO J d ev a := by
        intro a ha
        have hb := hall a ha
        simp only [bodyAtN, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with (hb | hb) | hb
        · subst hb; exact guardN_sound hJ hgG d hGd
        · split at hb
          · rename_i R i hra
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
            obtain ⟨rfl, hi⟩ := hb
            rw [holds_role J d ev hra]
            exact (role_keep hRT hpru _ _).1 (hR ▸ (hes _ (hev i hi)).1)
          · cases hb
        · split at hb
          · rename_i P i
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
            obtain ⟨rfl, hi⟩ := hb
            exact guardN_sound hJ hgC _ (hes _ (hev i hi)).2
          · cases hb
      rcases hJ oc hoc d ev hbody with ⟨a, ha', -⟩ | ⟨pq, hpq, hval⟩ | ⟨pq, hpq, -⟩
      · rw [hh] at ha'; simp at ha'
      · have hp := heqs pq hpq
        unfold eqAtN at hp
        split at hp
        · rename_i i j
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hp
          obtain ⟨⟨hij, hi⟩, hj⟩ := hp
          simp only [evalO] at hval
          have hval' : es.getD (s.zs.idxOf i) d = es.getD (s.zs.idxOf j) d := hval
          rw [getD_lt (hidx i hi), getD_lt (hidx j hj)] at hval'
          have := (List.Nodup.getElem_inj_iff hesn).1 hval'
          exact hij ((List.idxOf_inj hi).1 this)
        · cases hp
      · rw [hne] at hpq; simp at hpq
    · cases hqc
  · -- `≥n`
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
    have hci' : ci < gw.length := hlen ▸ hci
    have hz : (x.Lg[ci], gw[ci]) ∈ x.Lg.zip gw := by
      rw [List.mem_iff_getElem]
      exact ⟨ci, by simp [hci, hci'], by simp⟩
    have hgc := hG _ hz
    simp only [gcompG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true] at hgc
    obtain ⟨⟨⟨⟨⟨hgd, hgl⟩, hgn⟩, -⟩, hcl⟩, hpairs⟩ := hgc
    set c := x.Lg[ci]
    set Q := (gw[ci]).1
    set gs := (gw[ci]).2
    intro d hGd
    have hQd : J.conc Q d := guardN_sound hJ hgd d hGd
    -- a clause `Q(x) → …` fires at `d`
    have fire : ∀ {o : OClauseE F Con Rol}, hasOE x o = true → o.body = [.cx Q] →
        (∃ a ∈ o.head, holdsO J d (fun _ => d) a) ∨
          (∃ q ∈ o.heq, evalO J d (fun _ => d) q.1 = evalO J d (fun _ => d) q.2) ∨
          (∃ q ∈ o.hne, evalO J d (fun _ => d) q.1 ≠ evalO J d (fun _ => d) q.2) := by
      intro o ho hb
      obtain ⟨o', ho', hs⟩ := List.any_eq_true.1 ho
      have := sameE_eq hs
      subst this
      exact hJ o ho' d _ (by rw [hb]; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hQd)
    refine ⟨gs.map (fun g => J.fn g d), by rw [List.length_map]; exact hgl, ?_, ?_⟩
    · refine List.Nodup.map_on (fun g hg g' hg' hEq => by_contra fun hne => ?_) hgn
      rcases hpairs g hg g' hg' with (h | h) | h
      · exact hne h
      · rcases fire h rfl with ⟨a, ha, -⟩ | ⟨q, hq, -⟩ | ⟨q, hq, hv⟩
        · simp at ha
        · simp at hq
        · simp only [List.mem_singleton] at hq; subst hq; exact hv hEq
      · rcases fire h rfl with ⟨a, ha, -⟩ | ⟨q, hq, -⟩ | ⟨q, hq, hv⟩
        · simp at ha
        · simp at hq
        · simp only [List.mem_singleton] at hq; subst hq; exact hv hEq.symm
    · intro y hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      have hcg := hcl g hg
      simp only [Bool.and_eq_true] at hcg
      obtain ⟨hr, hf⟩ := hcg
      refine ⟨?_, ?_⟩
      · rcases fire hr rfl with ⟨a, ha, hat⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
        · simp only [List.mem_singleton] at ha; subst ha
          exact role_up ((holds_role J d _ (roleOf_roleAt _ _)).1 hat)
        · simp at hq
        · simp at hq
      · split at hf
        · rename_i hct; rw [hct]; trivial
        · rename_i A hct
          rw [hct]
          rcases fire hf rfl with ⟨a, ha, hat⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
          · simp only [List.mem_singleton] at ha; subst ha; exact hat
          · simp at hq
          · simp at hq
        · cases hf

end Compl

/-! ## The readouts -/

section Read

variable {x} {gw : List (Con × List F)}

theorem jOfN_name {D : Type} (I : DI Con Rol D) {A : Con} (hA : x.t.fi.psi A = none) (d : D) :
    (jOfN x I).conc A d ↔ I.conc A d := jOf_name x.t.fi I hA d

theorem front_entailsN (h : frontOKN x gw = true) {A B : Con} (hA : x.t.fi.psi A = none)
    (hB : x.t.fi.psi B = none) :
    EntailsE x.t.OE A B ↔ DEntailsN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOfN x I) (modelN_of_dmodelN h hI) d ((jOfN_name I hA d).2 hAd)
    exact (jOfN_name I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D _ (dmodelN_of_modelE h hJ) d hAd

theorem front_unsatN (h : frontOKN x gw = true) {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ DUnsatN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOfN x I) (modelN_of_dmodelN h hI) d ((jOfN_name I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D _ (dmodelN_of_modelE h hJ) d hAd

theorem front_consistentN (h : frontOKN x gw = true) :
    ConsistentE x.t.OE ↔ DConsistentN x.t.fi.S.toList x.t.Fs x.t.Ts x.Ln x.Lg := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, _, hne, dmodelN_of_modelE h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOfN x I, modelN_of_dmodelN h hI, hne⟩

end Read

end ContextCalculus.CBAlg.FrontCheck
