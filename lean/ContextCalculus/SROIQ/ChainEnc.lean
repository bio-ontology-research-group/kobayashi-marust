import ContextCalculus.SROIQ.ChainEncodingWithListing

/-!
# Chain elimination (legacy reachable-list specialization)

The definitions retain their original API and executable behavior. Proofs
specialize `ChainEncodingWithListing`, which also supports total finite listings.

`docs/V1.7.0-C3-ROLES-DESIGN.md`, section 4. The generalisation of
`SRI.Proc.encTrans` and `SRIQ.Proc.encTransQ` to every role inclusion
chain, reflexivity included. For each universal clause `allRight a S c`
and each stack `st` of the listed automaton of `S` (`reachL`), a fresh
name `X(a, S, c, st)` stands for "every path along a word the automaton
accepts from `st` ends in `c`":

* `gci [a] [X(.., [(S, false)])]`;
* `allRight X(st) R X(st')` for a letter move, `gci [X(st)] [X(st')]` for a
  silent move;
* `gci [X([])] [c]`.

Every clause of `O` stays except the chains of length other than one.

* `models_upC`: a model of `O` gives a model of the encoding (`upC`, roles
  and old names unchanged).
* `models_downC`: under `CondC` (listed automata closed, counting roles
  simple in the sense of `SimpleC`), a model of the encoding gives a model
  of `O` (`downC`: old names unchanged, each role the union of the paths
  along its words).
* `encChain_correct`: subsumption between old names is kept;
  `encChain_isALCHIQ`: the encoding has chains of length one only.
-/

namespace ContextCalculus.SROIQ.Proc

open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology RoleLe satClause models)
open ContextCalculus.SROIQ

variable {n m : Nat} {D : Type}

/-! ## The encoding -/

section Enc

variable (O : Ontology (Fin n) (Fin m))

/-- The universal clauses whose role has a rule below it (on the others
the encoding keeps the clause as it is). -/
def allsQ : List (Fin n × RT m × Fin n) :=
  O.filterMap fun
    | .allRight a S c => if (rules O).any (fun p => leB O p.1 S) then some (a, S, c) else none
    | _ => none

abbrev Pair (n m : Nat) := (Fin n × RT m × Fin n) × Stack (Fin m)

/-- One fresh name per universal clause and listed stack. -/
def pairsP : List (Pair n m) := (allsQ O).flatMap fun q => (reachL O q.2.1).map (q, ·)

abbrev kC : Nat := (pairsP O).length

/-- The fresh name of a pair (its first position). -/
def nameOf (p : Pair n m) : Option (Fin (n + kC O)) :=
  if h : (pairsP O).idxOf p < kC O then some (Fin.natAdd n ⟨_, h⟩) else none

/-- A clause of `O` on the old names; chains of length other than one are dropped. -/
def liftC (k : Nat) : Clause (Fin n) (Fin m) → Option (Clause (Fin (n + k)) (Fin m))
  | .gci body head => some (.gci (body.map (Fin.castAdd k)) (head.map (Fin.castAdd k)))
  | .exRight a R b => some (.exRight (Fin.castAdd k a) R (Fin.castAdd k b))
  | .allRight a R b => some (.allRight (Fin.castAdd k a) R (Fin.castAdd k b))
  | .atLeast a j R b => some (.atLeast (Fin.castAdd k a) j R (Fin.castAdd k b))
  | .atMost a j R b => some (.atMost (Fin.castAdd k a) j R (Fin.castAdd k b))
  | .chain body S => if body.length = 1 then some (.chain body S) else none

/-- The transition clause of a move into the pair `(q, st')`. -/
def transCl (X : Fin (n + kC O)) (q : Fin n × RT m × Fin n) (lp : Option (RT m) × Stack (Fin m)) :
    Option (Clause (Fin (n + kC O)) (Fin m)) :=
  (nameOf O (q, lp.2)).map fun Y =>
    match lp.1 with
    | some R => .allRight X R Y
    | none => .gci [X] [Y]

/-- The clauses of the fresh name at position `j`. -/
def freshOf (X : Fin (n + kC O)) (p : Pair n m) : List (Clause (Fin (n + kC O)) (Fin m)) :=
  (if p.2 = [(p.1.2.1, false)] then [.gci [Fin.castAdd _ p.1.1] [X]] else []) ++
  (if p.2 = [] then [.gci [X] [Fin.castAdd _ p.1.2.2]] else []) ++
  (succs O p.2).filterMap (transCl O X p.1)

def freshCls : List (Clause (Fin (n + kC O)) (Fin m)) :=
  (pairsP O).zipIdx.flatMap fun pj =>
    if h : pj.2 < kC O then freshOf O (Fin.natAdd n ⟨pj.2, h⟩) pj.1 else []

/-- **The chain encoding.** -/
def encChain : Ontology (Fin (n + kC O)) (Fin m) := O.filterMap (liftC (kC O)) ++ freshCls O

/-- The conditions of the down direction: closed automata and simple
counting roles. -/
def CondC : Prop :=
  (∀ q ∈ allsQ O, closedB O (reachL O q.2.1) = true) ∧
  ∀ a k R b, (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R

end Enc

variable {O : Ontology (Fin n) (Fin m)}

theorem mem_allsQ {a c : Fin n} {S : RT m} : (a, S, c) ∈ allsQ O ↔
    Clause.allRight a S c ∈ O ∧ (rules O).any (fun p => leB O p.1 S) = true := by
  exact WithListing.mem_allsQ

theorem simpleC_of_not_any {S : RT m} (h : ¬ (rules O).any (fun p => leB O p.1 S) = true) :
    SimpleC O S := by
  exact WithListing.simpleC_of_not_any h

theorem mem_pairsP {q : Fin n × RT m × Fin n} {st : Stack (Fin m)} :
    (q, st) ∈ pairsP O ↔ q ∈ allsQ O ∧ st ∈ reachL O q.2.1 := by
  exact WithListing.mem_pairsP (listing := reachL O)

theorem nameOf_spec {p : Pair n m} {Y : Fin (n + kC O)} (h : nameOf O p = some Y) :
    ∃ j, ∃ hj : j < kC O, Y = Fin.natAdd n ⟨j, hj⟩ ∧ (pairsP O)[j] = p := by
  exact WithListing.nameOf_spec (listing := reachL O) h

theorem nameOf_isSome {p : Pair n m} (h : p ∈ pairsP O) :
    ∃ j, ∃ hj : j < kC O, nameOf O p = some (Fin.natAdd n ⟨j, hj⟩) ∧ (pairsP O)[j] = p := by
  exact WithListing.nameOf_isSome (listing := reachL O) h

theorem mem_freshCls {j : Nat} (hj : j < kC O) {cl : Clause (Fin (n + kC O)) (Fin m)}
    (h : cl ∈ freshOf O (Fin.natAdd n ⟨j, hj⟩) (pairsP O)[j]) : cl ∈ encChain O := by
  exact WithListing.mem_freshCls (listing := reachL O) hj h

theorem mem_freshCls_cases {cl : Clause (Fin (n + kC O)) (Fin m)} (h : cl ∈ freshCls O) :
    ∃ j, ∃ hj : j < kC O, cl ∈ freshOf O (Fin.natAdd n ⟨j, hj⟩) (pairsP O)[j] := by
  exact WithListing.mem_freshCls_cases (listing := reachL O) h

theorem mem_encChain_lift {cl0 : Clause (Fin n) (Fin m)} {cl : Clause (Fin (n + kC O)) (Fin m)}
    (h : cl0 ∈ O) (hl : liftC (kC O) cl0 = some cl) : cl ∈ encChain O := by
  exact WithListing.mem_encChain_lift (listing := reachL O) h hl

/-- **The encoding has chains of length one only.** -/
theorem encChain_isALCHIQ (O : Ontology (Fin n) (Fin m)) : SRIQ.IsALCHIQ (encChain O) := by
  exact WithListing.encChain_isALCHIQ (listing := reachL O) O

/-! ## Up: from a model of `O` -/

section Up

/-- The meaning of a pair: every path along a word accepted from its stack
ends in the filler. -/
def sem (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m)) (p : Pair n m) (y : D) : Prop :=
  ∀ w z, Acc O p.2 w → I.path w y z → I.c p.1.2.2 z

def upC (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m)) :
    Interp D (Fin (n + kC O)) (Fin m) where
  c := Fin.addCases (motive := fun _ => D → Prop) (fun a => I.c a)
    (fun j y => sem O I ((pairsP O)[j.1]'j.2) y)
  r := I.r

theorem upC_rt (I : Interp D (Fin n) (Fin m)) (R : RT m) : (upC O I).rt R = I.rt R := by
  exact WithListing.upC_rt (listing := reachL O) I R

theorem upC_old (I : Interp D (Fin n) (Fin m)) (a : Fin n) (y : D) :
    (upC O I).c (Fin.castAdd _ a) y ↔ I.c a y := by
  exact WithListing.upC_old (listing := reachL O) I a y

theorem upC_fresh (I : Interp D (Fin n) (Fin m)) {j : Nat} (hj : j < kC O) (y : D) :
    (upC O I).c (Fin.natAdd n ⟨j, hj⟩) y ↔ sem O I (pairsP O)[j] y := by
  exact WithListing.upC_fresh (listing := reachL O) I hj y

theorem upC_path (I : Interp D (Fin n) (Fin m)) :
    ∀ (L : List (RT m)) (x y : D), (upC O I).path L x y ↔ I.path L x y := by
  exact WithListing.upC_path (listing := reachL O) I

theorem models_upC {I : Interp D (Fin n) (Fin m)} (hI : models I O) : models (upC O I) (encChain O) := by
  exact WithListing.models_upC (listing := reachL O) hI

end Up

/-! ## Down: from a model of the encoding -/

section Down

def downC (O : Ontology (Fin n) (Fin m)) (J : Interp D (Fin (n + kC O)) (Fin m)) :
    Interp D (Fin n) (Fin m) where
  c := fun a => J.c (Fin.castAdd _ a)
  r := fun r x y => ∃ w, Gen O w (.pos r) ∧ J.path w x y

variable {J : Interp D (Fin (n + kC O)) (Fin m)}

theorem downC_rt (R : RT m) (x y : D) :
    (downC O J).rt R x y ↔ ∃ w, Gen O w R ∧ J.path w x y := by
  exact WithListing.downC_rt (listing := reachL O) R x y

theorem downC_path : ∀ (body : List (RT m)) (x y : D),
    (downC O J).path body x y → ∃ w, GenSeq O w body ∧ J.path w x y := by
  exact WithListing.downC_path (listing := reachL O)

theorem roleLe_encChain {R S : RT m} (h : RoleLe O R S) : RoleLe (encChain O) R S := by
  exact WithListing.roleLe_encChain (listing := reachL O) h

/-- On a simple role, `downC` adds no edges. -/
theorem downC_rt_simple (hJ : models J (encChain O)) {R : RT m} (hs : SimpleC O R) (x y : D) :
    (downC O J).rt R x y ↔ J.rt R x y := by
  exact WithListing.downC_rt_simple (listing := reachL O) hJ hs x y

/-- The universal clauses hold along the runs of a closed automaton. -/
theorem run_all (hJ : models J (encChain O)) {q : Fin n × RT m × Fin n} (hq : q ∈ allsQ O)
    (hcl : closedB O (reachL O q.2.1) = true) {st st' : Stack (Fin m)} {w : List (RT m)}
    (hr : Run O st w st') (hst' : st' = []) :
    ∀ x y, st ∈ reachL O q.2.1 → (∀ Y, nameOf O (q, st) = some Y → J.c Y x) →
      J.path w x y → J.c (Fin.castAdd _ q.2.2) y := by
  exact WithListing.run_all (listing := reachL O) hJ hq hcl hr hst'

theorem models_downC (hC : CondC O) (hJ : models J (encChain O)) : models (downC O J) O := by
  exact WithListing.models_downC (listing := reachL O) (fun S => init_mem_reachL S) hC hJ

theorem downC_old (J : Interp D (Fin (n + kC O)) (Fin m)) (a : Fin n) (y : D) :
    (downC O J).c a y ↔ J.c (Fin.castAdd _ a) y := by
  exact WithListing.downC_old (listing := reachL O) J a y

end Down

/-- **Chain elimination keeps subsumption** between old names. -/
theorem encChain_correct (hC : CondC O) (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔ SRIQ.EntailsSub (encChain O) (Fin.castAdd _ a) (Fin.castAdd _ b) := by
  exact WithListing.encChain_correct (listing := reachL O) (fun S => init_mem_reachL S) hC a b

end ContextCalculus.SROIQ.Proc

#print axioms ContextCalculus.SROIQ.Proc.encChain_isALCHIQ
#print axioms ContextCalculus.SROIQ.Proc.models_upC
#print axioms ContextCalculus.SROIQ.Proc.models_downC
#print axioms ContextCalculus.SROIQ.Proc.encChain_correct
