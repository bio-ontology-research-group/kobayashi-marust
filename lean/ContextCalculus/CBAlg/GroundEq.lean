import ContextCalculus.CBAlg.EqPred
import ContextCalculus.CBAlg.GroundProc

/-!
# H5, step 1: the ground context's candidate model with merging

The ground context of `Ground.lean` has no equality.  With number
restrictions and individuals, KM's ground context derives equations between
ground terms: `A ⊑ ∃r.B`, `A ⊑ ≤ 1 r.B`, `A(a)`, `r(a, b)`, `B(b)` gives
`f(a) ≈ b`, and Eq rewrites `r(a, f(a))`, `B(f(a))` to `r(a, b)`, `B(b)`
(docs/NOMINALS-CB.md section 2: Eq with the side condition that an
individual inside a Skolem term is never rewritten).

Every atom of the ground context has at most one rewritable position next to
a fixed individual: `B(t)`, `R(o, t)`, `R(t, o)`.  So a ground clause with
equality is a clause of `EqPred` over the terms `GT F Ind` with the
predicate symbols `GP` (a concept, or a role with its individual end
fixed), and `EqPred.pred_model_red` gives its candidate model.

* `GP`, `encA`: the representation; `encA` encodes a ground atom (a role
  atom between two individuals with its first end fixed).
* **`ground_eq_model`**: a set of ground clauses with equality that is
  closed under KM's Eq and Factor (`EqPred.Closed`) modulo subsumption,
  oriented by a rank that puts individuals below Skolem terms, without
  predicate atoms in bodies (the ground context of a TBox without nominals
  derives none) and without the empty clause, has a normal-form map `nf`
  and a valuation `J` satisfying every clause; when no head equation has
  an individual as its larger side, `nf` fixes every individual (no two
  individuals are merged), and every true atom over an irreducible term
  has a productive clause.
* `gI`: the interpretation on the normal forms (`B` by `J`, `R` by either
  encoding, `f_k(o)` by `nf (f_k(o))`); **`evG_gI`**: every ground term
  denotes its normal form; **`holdsG_of_val`**: an atom true in the
  candidate valuation (in either encoding) is true in `gI`;
  **`holdsG_c_iff`**, **`evG_eq_iff`**: exact for concept atoms and
  equations.

Not yet: Hyper at individuals over `gI` (the ontology clauses at the
individual elements), the forest below the irreducible Skolem terms, the
interface with the successor contexts (`y ≈ o`), the engine's run
(docs/CB-ALGORITHM-PROOF.md section 4.56).
-/

namespace ContextCalculus.CBAlg.GroundEq

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground EqPred

set_option linter.unusedSectionVars false

/-- Predicate symbols of the ground context: a concept, or a role with its
individual end fixed (`out R o` for `R(o, ·)`, `inn R o` for `R(·, o)`). -/
inductive GP (Con Rol Ind : Type) where
  | c : Con → GP Con Rol Ind
  | out : Rol → Ind → GP Con Rol Ind
  | inn : Rol → Ind → GP Con Rol Ind
  | junk : GP Con Rol Ind
deriving DecidableEq

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Ground clauses with equality. -/
abbrev GEC (F Con Rol Ind : Type) := MC (GT F Ind) (GP Con Rol Ind)

/-- The encoding of a ground atom (a role atom between two individuals keeps
its first end fixed; role atoms between two Skolem terms do not occur in
the ground context and go to `junk`). -/
def encA : GA F Con Rol Ind → MA (GT F Ind) (GP Con Rol Ind)
  | .c B t => .p (.c B) t
  | .r R (.i o) t => .p (.out R o) t
  | .r R (.f k o) (.i o') => .p (.inn R o') (.f k o)
  | .r _ (.f k o) (.f _ _) => .p .junk (.f k o)

/-- A rank that puts individuals below Skolem terms. -/
def IndLow (tr : GT F Ind → ℕ) : Prop := ∀ o k o', tr (.i o) < tr (.f k o')

/-- **The ground context's candidate model with merging.** -/
theorem ground_eq_model [Fintype F] [Fintype Ind] {tr : GT F Ind → ℕ}
    {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ} {S : Finset (GEC F Con Rol Ind)}
    (hord : EqPred.OrdOK tr lr) (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
    (hnp : ∀ c ∈ S, ∀ q u, MA.p q u ∉ c.neg) (hcl : EqPred.Closed tr lr S) (hbot : PClause.bot ∉ S)
    (hind : ∀ c ∈ S, ∀ o t, MA.e (.i o) t ∉ c.pos) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧ (∀ o, nf (.i o) = .i o) ∧
      (∀ c ∈ S, c.sat (EqPred.val nf J)) ∧ (∀ q u, nf u = u → J q u → EqPred.Supp lr S nf J q u) := by
  obtain ⟨nf, J, hid, hdec, -, -, hsat, hsupp, hred⟩ := pred_model_red (k₀ := 0)
    (J₀ := fun _ _ => False) hord hor (fun c hc q u h => absurd h (hnp c hc q u))
    hcl (fun c hc hlev => by
      have hn : c.neg = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
        absurd (hlev a (Finset.mem_union_left _ ha)) (Nat.not_lt_zero _))
      have hp : c.pos = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
        absurd (hlev a (Finset.mem_union_right _ ha)) (Nat.not_lt_zero _))
      have : c = PClause.bot := by cases c; simp_all [PClause.bot]
      exact absurd (this ▸ hc) hbot)
  refine ⟨nf, J, hid, hdec, fun o => ?_, hsat, fun q u h1 h2 => hsupp q u (Nat.zero_le _) h1 h2⟩
  by_contra h
  obtain ⟨c, hc, t, ht⟩ := hred _ h
  exact hind c hc o t ht

variable (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop)

/-- The interpretation on the normal forms. -/
def gI : Interp F Con Rol (GT F Ind) where
  conc B d := J (.c B) d
  role R d e := (∃ o, d = .i o ∧ J (.out R o) e) ∨ (∃ o, e = .i o ∧ J (.inn R o) d)
  fn k d := match d with
    | .i o => nf (.f k o)
    | .f _ _ => d

variable {nf J}

/-- **Every ground term denotes its normal form** (individuals are fixed). -/
theorem evG_gI (hfix : ∀ o, nf (.i o) = .i o) (t : GT F Ind) :
    evG (gI nf J) GT.i t = nf t := by
  cases t with
  | i o => exact (hfix o).symm
  | f k o => rfl

/-- Atoms of the ground context: no role atom between two Skolem terms. -/
def GAOK : GA F Con Rol Ind → Prop
  | .r _ (.f _ _) (.f _ _) => False
  | _ => True

/-- **An atom true in the candidate valuation is true in `gI`.** -/
theorem holdsG_of_val (hfix : ∀ o, nf (.i o) = .i o) (a : GA F Con Rol Ind) (ha : GAOK a)
    (h : EqPred.val nf J (encA a)) : holdsG (gI nf J) GT.i a := by
  cases a with
  | c B t =>
    show J (.c B) (evG (gI nf J) GT.i t)
    rw [evG_gI hfix]; exact h
  | r R s t =>
    show (gI nf J).role R (evG (gI nf J) GT.i s) (evG (gI nf J) GT.i t)
    rw [evG_gI hfix, evG_gI hfix]
    rcases s with o | ⟨k, o⟩
    · exact Or.inl ⟨o, hfix o, h⟩
    · rcases t with o' | ⟨k', o'⟩
      · exact Or.inr ⟨o', hfix o', h⟩
      · exact ha.elim

/-- The other encoding of a role atom (the one Eq produces when it rewrites
the Skolem end of `R(f(o), o')` into an individual) is read the same way. -/
theorem role_of_out {R : Rol} {o : Ind} {u : GT F Ind} (h : EqPred.val nf J (.p (.out R o) u)) :
    (gI nf J).role R (.i o) (nf u) := Or.inl ⟨o, rfl, h⟩

theorem role_of_inn {R : Rol} {o : Ind} {u : GT F Ind} (h : EqPred.val nf J (.p (.inn R o) u)) :
    (gI nf J).role R (nf u) (.i o) := Or.inr ⟨o, rfl, h⟩

/-- **Concept atoms are read exactly.** -/
theorem holdsG_c_iff (hfix : ∀ o, nf (.i o) = .i o) (B : Con) (t : GT F Ind) :
    holdsG (gI nf J) GT.i (.c B t) ↔ EqPred.val nf J (encA (.c B t)) := by
  show J (.c B) (evG (gI nf J) GT.i t) ↔ J (.c B) (nf t)
  rw [evG_gI hfix]

/-- **Equations are read exactly.** -/
theorem evG_eq_iff (hfix : ∀ o, nf (.i o) = .i o) (s t : GT F Ind) :
    evG (gI nf J) GT.i s = evG (gI nf J) GT.i t ↔ EqPred.val nf J (.e s t) := by
  rw [evG_gI hfix, evG_gI hfix]; rfl

end ContextCalculus.CBAlg.GroundEq
