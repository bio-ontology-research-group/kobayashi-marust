import ContextCalculus.CBAlg.Redirect
import ContextCalculus.CBAlg.Equality

/-!
# The redirected model with merges: number restrictions next to nominals, no Nom

`Redirect.redirect_model` builds the model of the positive route: every
element carries the valuation of its context, a successor that the context
places in a nominal `{o}` is the individual `o`, and clauses with one
neighbour variable (`RShape`) hold.  This module adds the clauses of number
restrictions (`OClauseE`: head equations between neighbour variables, head
inequations between Skolem terms, several neighbour variables) and merges
inside a context: the normal form of `f_i(x)` in the context of `e`
(`RealE.nx e i`) is a representative successor `f_j(x)`, the predecessor
`y`, or an individual `o`.

The one place where a clause with several neighbours could need the Nom rule
of the nominal calculus (Tena Cucala, Cuenca Grau, Horrocks 2018) is an
instance whose centre is an individual and one of whose neighbours is an
anonymous element pointing into it (the element's ground atom `R(o, x)` or
`R(x, o)`): no context sees both.  `RealEOK.nn` states that this never
happens for clauses with several neighbours (the guards of such clauses are
never the ground role atoms of anonymous elements); a clause with one
neighbour is then read at the neighbour (`RealEOK.inv`, the paper's r-Succ
and r-Pred, as in `Redirect`).

* **`redirectE_model`**: under `RealEOK` the interpretation is a model of the
  clauses with equality (`ModelE`), the nominal semantics is exact
  (`{o}^I = {ind o}`, merged individuals allowed), and the ground model holds
  at the individuals.
* `RealEOK.nn` is what the syntactic test of `NomCount.lean` gives, through
  `nn_of_roles`: if the anonymous elements' ground role atoms use only roles
  of a set `NR` (the roles that can carry an edge into a nominal) and no guard
  of a clause with several neighbours is in `NR` read backwards, then `nn`
  holds.
* `realEOK_of_realOK`, `redirectE_of_real`: every realisation of the
  positive route (`Redirect.RealOK`, `RShape` clauses) with a parent map
  meets `RealEOK`; `RedirectEqPos` composes this with KM's closure
  conditions of the positive route.

The obligations of `RealEOK` are local: each is about one element's
valuation, its children and the ground model.  They are what a closed state
of the calculus without Nom has to deliver; deriving them from KM's closure
conditions is the next step (docs/CB-ALGORITHM-PROOF.md section 4.73).
-/

namespace ContextCalculus.CBAlg.RedirectEq

open ContextCalculus.CBAlg ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect

set_option linter.unusedSectionVars false

variable {F Con Rol Ind E : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- `B(t)` at a local target. -/
def atC (B : Con) : NX F Ind → XA F Con Rol Ind
  | .y => .l (.cn B .y)
  | .f j => .l (.cn B (.f j))
  | .o o => .g B o

/-- `R(x, t)` at a local target. -/
def atO (R : Rol) : NX F Ind → XA F Con Rol Ind
  | .y => .l (.out R .y)
  | .f j => .l (.out R (.f j))
  | .o o => .ro R o

/-- `R(t, x)` at a local target. -/
def atI (R : Rol) : NX F Ind → XA F Con Rol Ind
  | .y => .l (.inn R .y)
  | .f j => .l (.inn R (.f j))
  | .o o => .ri R o

/-- A realisation with merges: the valuations, the normal form `nx e i` of
`f_i(x)` in the context of `e`, the children, the parent, the individuals
(not necessarily distinct: merged individuals share an element) and the
ground model. -/
structure RealE (F Con Rol Ind E : Type) where
  V : E → XA F Con Rol Ind → Prop
  nx : E → F → NX F Ind
  next : E → F → E
  par : E → E
  ind : Ind → E
  gc : Con → Ind → Prop
  gr : Rol → Ind → Ind → Prop

namespace RealE

variable (r : RealE F Con Rol Ind E)

/-- What a local target denotes. -/
def den (e : E) : NX F Ind → E
  | .y => r.par e
  | .f j => r.next e j
  | .o o => r.ind o

/-- The target of an ontology term at `e`: neighbour variables by `σ`,
Skolem terms by their normal form. -/
def tgt (e : E) (σ : ℕ → NX F Ind) : OT F → NX F Ind
  | .z j => σ j
  | .f i => r.nx e i

/-- Instance of an ontology atom at `e`. -/
def inst (e : E) (σ : ℕ → NX F Ind) : OA F Con Rol → XA F Con Rol Ind
  | .cx B => .l (.cx B)
  | .cn B t => atC B (r.tgt e σ t)
  | .out R t => atO R (r.tgt e σ t)
  | .inn R t => atI R (r.tgt e σ t)

/-- Roles: a representative child edge of either end, or a ground role atom
of the non-individual end. -/
def role (R : Rol) (a b : E) : Prop :=
  (∃ j, r.nx a j = .f j ∧ r.next a j = b ∧ r.V a (.l (.out R (.f j)))) ∨
  (∃ j, r.nx b j = .f j ∧ r.next b j = a ∧ r.V b (.l (.inn R (.f j)))) ∨
  (∃ o, b = r.ind o ∧ r.V a (.ro R o)) ∨
  (∃ o, a = r.ind o ∧ r.V b (.ri R o))

/-- The interpretation: `f_i(e)` denotes the normal form of `f_i(x)` in the
context of `e`. -/
def interp : Interp F Con Rol E where
  conc B e := r.V e (.l (.cx B))
  role := r.role
  fn i e := r.den e (r.nx e i)

/-- `e` is an alive representative child of some element. -/
def IsChild (e : E) : Prop := ∃ p k, r.nx p k = .f k ∧ HasF (r.V p) k ∧ r.next p k = e

/-- Admissible neighbour targets at `e`. -/
def Adm (e : E) : NX F Ind → Prop
  | .y => r.IsChild e
  | .f j => r.nx e j = .f j ∧ HasF (r.V e) j
  | .o _ => True

end RealE

/-- Clauses of KM's normal form with equality: Skolem-free bodies, every
neighbour variable guarded by exactly one body role atom (also those of the
head equations and inequations). -/
structure EShape (oc : OClauseE F Con Rol) : Prop where
  noFb : ∀ a ∈ oc.body, a.hasF = false
  grd : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → ∃ g ∈ oc.body, g.guards j
  grdq : ∀ q ∈ oc.heq ++ oc.hne, ∀ j, (q.1 = .z j ∨ q.2 = .z j) → ∃ g ∈ oc.body, g.guards j
  oneRole : ∀ a ∈ oc.body, ∀ b ∈ oc.body, ∀ j, a.guards j → b.guards j → a = b

/-- Clauses with one neighbour variable and no equality (the `RShape`
clauses of `Redirect`): these may be read at the neighbour. -/
structure One (oc : OClauseE F Con Rol) : Prop where
  zero : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → j = 0
  noF : (∃ g ∈ oc.body, g.guards 0) → ∀ a ∈ oc.head, a.hasF = false
  heq : oc.heq = []
  hne : oc.hne = []

/-- The obligations of a closed state of the calculus without Nom, except
`nn` (which `NomCount` derives from the syntactic test). -/
structure RealEOK0 (O : List (OClauseE F Con Rol)) (nom : Ind → Con) (r : RealE F Con Rol Ind E) :
    Prop where
  gnd : ∀ e B o, r.V e (.g B o) ↔ r.gc B o
  rootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o
  rootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o'
  rootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o
  childNR : ∀ e i o, r.nx e i = .f i → r.next e i ≠ r.ind o
  rep : ∀ e i j, r.nx e i = .f j → r.nx e j = .f j
  parOK : ∀ e i, r.nx e i = .f i → HasF (r.V e) i → r.par (r.next e i) = e
  yOK : ∀ e i, r.nx e i = .y → r.IsChild e
  ifc : ∀ e i, r.nx e i = .f i → HasF (r.V e) i →
    (∀ B, r.V (r.next e i) (.l (.cx B)) ↔ r.V e (.l (.cn B (.f i)))) ∧
    (∀ B, r.V (r.next e i) (.l (.cn B .y)) ↔ r.V e (.l (.cx B))) ∧
    (∀ R, r.V (r.next e i) (.l (.out R .y)) ↔ r.V e (.l (.inn R (.f i)))) ∧
    (∀ R, r.V (r.next e i) (.l (.inn R .y)) ↔ r.V e (.l (.out R (.f i))))
  nomExact : ∀ o o', r.gc (nom o) o' ↔ r.ind o' = r.ind o
  nonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o)))
  loc : ∀ e, ∀ oc ∈ O, ∀ σ : ℕ → NX F Ind,
    (∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm e (σ j)) →
    (∀ a ∈ oc.body, r.V e (r.inst e σ a)) →
      (∃ a ∈ oc.head, r.V e (r.inst e σ a)) ∨
      (∃ q ∈ oc.heq, r.den e (r.tgt e σ q.1) = r.den e (r.tgt e σ q.2)) ∨
      (∃ q ∈ oc.hne, r.den e (r.tgt e σ q.1) ≠ r.den e (r.tgt e σ q.2))
  inv : ∀ e, ∀ oc ∈ O, One oc → ∀ o : Ind,
    (∀ a ∈ oc.body, r.V e (invX o a)) → ∃ a ∈ oc.head, r.V e (invX o a)

/-- The obligations of a closed state of the calculus without Nom: `RealEOK0`
and `nn`, the absence of the NN case for clauses with several neighbours. -/
structure RealEOK (O : List (OClauseE F Con Rol)) (nom : Ind → Con) (r : RealE F Con Rol Ind E) :
    Prop extends RealEOK0 O nom r where
  nn : ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
    (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧ (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o))

section Model

variable {O : List (OClauseE F Con Rol)} {nom : Ind → Con} {r : RealE F Con Rol Ind E}

theorem hasF_c {V : XA F Con Rol Ind → Prop} {B : Con} {j : F} (h : V (.l (.cn B (.f j)))) :
    HasF V j := ⟨.cn B (.f j), by simp [LA.isF], h⟩
theorem hasF_o {V : XA F Con Rol Ind → Prop} {R : Rol} {j : F} (h : V (.l (.out R (.f j)))) :
    HasF V j := ⟨.out R (.f j), by simp [LA.isF], h⟩
theorem hasF_i {V : XA F Con Rol Ind → Prop} {R : Rol} {j : F} (h : V (.l (.inn R (.f j)))) :
    HasF V j := ⟨.inn R (.f j), by simp [LA.isF], h⟩

/-- The parent of a child. -/
theorem par_of_child (h : RealEOK O nom r) {e : E} (hc : r.IsChild e) :
    ∃ k, r.nx (r.par e) k = .f k ∧ HasF (r.V (r.par e)) k ∧ r.next (r.par e) k = e := by
  obtain ⟨p, k, hk, hf, rfl⟩ := hc
  rw [h.parOK p k hk hf]
  exact ⟨k, hk, hf, rfl⟩

/-- Concept atoms agree with the interpretation at every admissible target. -/
theorem conc_at (h : RealEOK O nom r) {e : E} {t : NX F Ind} (ht : r.Adm e t) (B : Con) :
    r.interp.conc B (r.den e t) ↔ r.V e (atC B t) := by
  rcases t with _ | j | o
  · obtain ⟨k, hk, hf, hn⟩ := par_of_child h ht
    have := (h.ifc _ k hk hf).2.1 B
    rw [hn] at this
    exact this.symm
  · exact (h.ifc e j ht.1 ht.2).1 B
  · show r.V (r.ind o) _ ↔ r.V e (.g B o)
    rw [h.rootC, h.gnd]

/-- A true target atom makes its target admissible (the normal form of a
Skolem term). -/
theorem adm_nx (h : RealEOK O nom r) {e : E} {i : F} (hf : ∀ j, r.nx e i = .f j → HasF (r.V e) j) :
    r.Adm e (r.nx e i) := by
  rcases hx : r.nx e i with _ | j | o
  · exact h.yOK e i hx
  · exact ⟨h.rep e i j hx, hf j hx⟩
  · trivial

/-- A true `R(x, t)` gives the role edge. -/
theorem role_out (h : RealEOK O nom r) {e : E} {t : NX F Ind} (hy : t = .y → r.IsChild e)
    (hfr : ∀ j, t = .f j → r.nx e j = .f j) {R : Rol} (hv : r.V e (atO R t)) :
    r.interp.role R e (r.den e t) := by
  rcases t with _ | j | o
  · obtain ⟨k, hk, hf, hn⟩ := par_of_child h (hy rfl)
    have := (h.ifc _ k hk hf).2.2.1 R
    rw [hn] at this
    exact Or.inr (Or.inl ⟨k, hk, hn, this.1 hv⟩)
  · exact Or.inl ⟨j, hfr j rfl, rfl, hv⟩
  · exact Or.inr (Or.inr (Or.inl ⟨o, rfl, hv⟩))

/-- A true `R(t, x)` gives the role edge. -/
theorem role_in (h : RealEOK O nom r) {e : E} {t : NX F Ind} (hy : t = .y → r.IsChild e)
    (hfr : ∀ j, t = .f j → r.nx e j = .f j) {R : Rol} (hv : r.V e (atI R t)) :
    r.interp.role R (r.den e t) e := by
  rcases t with _ | j | o
  · obtain ⟨k, hk, hf, hn⟩ := par_of_child h (hy rfl)
    have := (h.ifc _ k hk hf).2.2.2 R
    rw [hn] at this
    exact Or.inl ⟨k, hk, hn, this.1 hv⟩
  · exact Or.inr (Or.inl ⟨j, hfr j rfl, rfl, hv⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨o, rfl, hv⟩))

/-- Not an individual. -/
def Anon (r : RealE F Con Rol Ind E) (n : E) : Prop := ∀ o, n ≠ r.ind o

/-- **Cover of an outgoing edge.**  An `R`-successor of `e` is the denotation
of an admissible target whose atom `R(x, t)` is true at `e`, unless `e` is an
individual and the successor an anonymous element pointing into it. -/
theorem cover_out (h : RealEOK O nom r) {e n : E} {R : Rol} (hr : r.interp.role R e n) :
    (∃ t, r.Adm e t ∧ r.den e t = n ∧ r.V e (atO R t)) ∨
      (∃ o, e = r.ind o ∧ Anon r n ∧ r.V n (.ri R o)) := by
  rcases hr with ⟨j, hj, hn, hv⟩ | ⟨j, hj, hn, hv⟩ | ⟨o, hn, hv⟩ | ⟨o, he, hv⟩
  · exact Or.inl ⟨.f j, ⟨hj, hasF_o hv⟩, hn, hv⟩
  · have hc : r.IsChild e := ⟨n, j, hj, hasF_i hv, hn⟩
    have hp : r.par e = n := by rw [← hn]; exact h.parOK n j hj (hasF_i hv)
    refine Or.inl ⟨.y, hc, hp, ?_⟩
    have := (h.ifc n j hj (hasF_i hv)).2.2.1 R
    rw [hn] at this
    exact this.2 hv
  · exact Or.inl ⟨.o o, trivial, hn.symm, hv⟩
  · by_cases ha : ∃ o', n = r.ind o'
    · obtain ⟨o', rfl⟩ := ha
      refine Or.inl ⟨.o o', trivial, rfl, ?_⟩
      show r.V e (.ro R o')
      rw [he, h.rootRo]
      exact (h.rootRi o' R o).1 hv
    · push Not at ha
      exact Or.inr ⟨o, he, ha, hv⟩

/-- **Cover of an incoming edge.** -/
theorem cover_in (h : RealEOK O nom r) {e n : E} {R : Rol} (hr : r.interp.role R n e) :
    (∃ t, r.Adm e t ∧ r.den e t = n ∧ r.V e (atI R t)) ∨
      (∃ o, e = r.ind o ∧ Anon r n ∧ r.V n (.ro R o)) := by
  rcases hr with ⟨j, hj, hn, hv⟩ | ⟨j, hj, hn, hv⟩ | ⟨o, he, hv⟩ | ⟨o, hn, hv⟩
  · have hc : r.IsChild e := ⟨n, j, hj, hasF_o hv, hn⟩
    have hp : r.par e = n := by rw [← hn]; exact h.parOK n j hj (hasF_o hv)
    refine Or.inl ⟨.y, hc, hp, ?_⟩
    have := (h.ifc n j hj (hasF_o hv)).2.2.2 R
    rw [hn] at this
    exact this.2 hv
  · exact Or.inl ⟨.f j, ⟨hj, hasF_i hv⟩, hn, hv⟩
  · by_cases ha : ∃ o', n = r.ind o'
    · obtain ⟨o', rfl⟩ := ha
      refine Or.inl ⟨.o o', trivial, rfl, ?_⟩
      show r.V e (.ri R o')
      rw [he, h.rootRi]
      exact (h.rootRo o' R o).1 hv
    · push Not at ha
      exact Or.inr ⟨o, he, ha, hv⟩
  · exact Or.inl ⟨.o o, trivial, hn.symm, hv⟩

/-- The local guard atom at a target. -/
def LocG (r : RealE F Con Rol Ind E) (e : E) (t : NX F Ind) : OA F Con Rol → Prop
  | .out R _ => r.V e (atO R t)
  | .inn R _ => r.V e (atI R t)
  | _ => True

theorem guards_cases {g : OA F Con Rol} {j : ℕ} (hg : g.guards j) :
    (∃ R, g = .out R (.z j)) ∨ (∃ R, g = .inn R (.z j)) := by
  rcases g with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact hg.elim
  · exact hg.elim
  · rcases t with k | i
    · simp only [OA.guards] at hg; subst hg; exact Or.inl ⟨R, rfl⟩
    · exact hg.elim
  · rcases t with k | i
    · simp only [OA.guards] at hg; subst hg; exact Or.inr ⟨R, rfl⟩
    · exact hg.elim

/-- **The redirected model with merges.**  Clauses of shape `EShape`, a
realisation meeting `RealEOK`: a model of the clauses with equality, the exact
nominal semantics, and the ground model at the individuals. -/
theorem redirectE_model (hO : ∀ oc ∈ O, EShape oc) (h : RealEOK O nom r) :
    ModelE r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧
      (∀ R o o', r.gr R o o' → r.interp.role R (r.ind o) (r.ind o')) := by
  classical
  refine ⟨?_, ?_, fun B o => h.rootC o B, fun R o o' hg =>
    Or.inr (Or.inr (Or.inl ⟨o', rfl, (h.rootRo o R o').2 hg⟩))⟩
  · intro oc hoc d e hb
    have hs := hO oc hoc
    -- the neighbour assignment, guard by guard
    let Good : ℕ → NX F Ind → Prop := fun j t =>
      r.Adm d t ∧ r.den d t = e j ∧ ∀ g ∈ oc.body, g.guards j → LocG r d t g
    -- every guarded neighbour has a good target, or it is the NN case
    have hcov : ∀ j, ∀ g ∈ oc.body, g.guards j →
        (∃ t, Good j t) ∨ (∃ o, d = r.ind o ∧ Anon r (e j) ∧
          ((∃ R, g = .out R (.z j) ∧ r.V (e j) (.ri R o)) ∨
            (∃ R, g = .inn R (.z j) ∧ r.V (e j) (.ro R o)))) := by
      intro j g hg hgj
      have hbg := hb g hg
      rcases guards_cases hgj with ⟨R, rfl⟩ | ⟨R, rfl⟩
      · rcases cover_out h (n := e j) hbg with ⟨t, ha, hd, hv⟩ | ⟨o, hdo, han, hv⟩
        · refine Or.inl ⟨t, ha, hd, fun g' hg' hg'j => ?_⟩
          rw [hs.oneRole g' hg' _ hg j hg'j hgj]; exact hv
        · exact Or.inr ⟨o, hdo, han, Or.inl ⟨R, rfl, hv⟩⟩
      · rcases cover_in h (n := e j) hbg with ⟨t, ha, hd, hv⟩ | ⟨o, hdo, han, hv⟩
        · refine Or.inl ⟨t, ha, hd, fun g' hg' hg'j => ?_⟩
          rw [hs.oneRole g' hg' _ hg j hg'j hgj]; exact hv
        · exact Or.inr ⟨o, hdo, han, Or.inr ⟨R, rfl, hv⟩⟩
    by_cases hnn : ∃ j, ∃ g ∈ oc.body, g.guards j ∧ ¬ ∃ t, Good j t
    · -- the NN case: the clause has one neighbour and is read at it
      obtain ⟨j, g, hg, hgj, hng⟩ := hnn
      rcases hcov j g hg hgj with hgood | ⟨o, hdo, han, hgv⟩
      · exact absurd hgood hng
      have hone : One oc := by
        by_contra hno
        rcases hgv with ⟨R, rfl, hv⟩ | ⟨R, rfl, hv⟩
        · exact (h.nn oc hoc hno _ hg (e j) o han).1 R j rfl hv
        · exact (h.nn oc hoc hno _ hg (e j) o han).2 R j rfl hv
      have hj0 : j = 0 := by
        rcases hgv with ⟨R, rfl, -⟩ | ⟨R, rfl, -⟩
        · exact hone.zero _ (List.mem_append_left _ hg) j rfl
        · exact hone.zero _ (List.mem_append_left _ hg) j rfl
      subst hj0
      subst hdo
      -- every body atom in the neighbour's valuation
      have hbody : ∀ a ∈ oc.body, r.V (e 0) (invX o a) := by
        intro a ha
        have hb' := hb a ha
        have hz := hone.zero a (List.mem_append_left _ ha)
        have hnf := hs.noFb a ha
        rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
        · show r.V (e 0) (.g B o)
          rw [h.gnd]; exact (h.rootC o B).1 hb'
        all_goals rcases t with k | i
        all_goals try (simp [OA.hasF, OA.term?] at hnf)
        all_goals have hk := hz k rfl; subst hk
        · exact hb'
        · have := hs.oneRole _ ha g hg 0 (by simp [OA.guards]) hgj
          subst this
          rcases hgv with ⟨R', h1, hv⟩ | ⟨R', h1, -⟩
          · cases h1; exact hv
          · cases h1
        · have := hs.oneRole _ ha g hg 0 (by simp [OA.guards]) hgj
          subst this
          rcases hgv with ⟨R', h1, -⟩ | ⟨R', h1, hv⟩
          · cases h1
          · cases h1; exact hv
      obtain ⟨a, ha, hva⟩ := h.inv (e 0) oc hoc hone o hbody
      refine Or.inl ⟨a, ha, ?_⟩
      have hz := hone.zero a (List.mem_append_right _ ha)
      have hnf := hone.noF ⟨g, hg, hgj⟩ a ha
      rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
      · exact (h.rootC o B).2 ((h.gnd _ B o).1 hva)
      all_goals rcases t with k | i
      all_goals try (simp [OA.hasF, OA.term?] at hnf)
      all_goals have hk := hz k rfl; subst hk
      · exact hva
      · exact Or.inr (Or.inr (Or.inr ⟨o, rfl, hva⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨o, rfl, hva⟩))
    · -- every guarded neighbour is covered: read the clause at the centre
      push Not at hnn
      let σ : ℕ → NX F Ind := fun j => if hj : ∃ t, Good j t then hj.choose else .y
      have hσ : ∀ j, (∃ g ∈ oc.body, g.guards j) → Good j (σ j) := by
        rintro j ⟨g, hg, hgj⟩
        have hex := hnn j g hg hgj
        simp only [σ, dif_pos hex]
        exact hex.choose_spec
      have hev : ∀ t : OT F, (∀ j, t = .z j → ∃ g ∈ oc.body, g.guards j) →
          evalO r.interp d e t = r.den d (r.tgt d σ t) := by
        intro t ht
        rcases t with j | i
        · exact ((hσ j (ht j rfl)).2.1).symm
        · rfl
      have hbody : ∀ a ∈ oc.body, r.V d (r.inst d σ a) := by
        intro a ha
        have hb' := hb a ha
        have hnf := hs.noFb a ha
        rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
        · exact hb'
        all_goals rcases t with j | i
        all_goals try (simp [OA.hasF, OA.term?] at hnf)
        · have hgj := hs.grd _ (List.mem_append_left _ ha) j rfl
          obtain ⟨ha', hd, -⟩ := hσ j hgj
          show r.V d (atC B (σ j))
          rw [← conc_at h ha', hd]; exact hb'
        · exact (hσ j ⟨_, ha, rfl⟩).2.2 _ ha rfl
        · exact (hσ j ⟨_, ha, rfl⟩).2.2 _ ha rfl
      have hadm : ∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm d (σ j) := fun j hj => (hσ j hj).1
      rcases h.loc d oc hoc σ hadm hbody with ⟨a, ha, hva⟩ | ⟨q, hq, hqe⟩ | ⟨q, hq, hqe⟩
      · refine Or.inl ⟨a, ha, ?_⟩
        have hgrd := hs.grd a (List.mem_append_right _ ha)
        rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
        · exact hva
        all_goals rcases t with j | i
        · obtain ⟨ha', hd, -⟩ := hσ j (hgrd j rfl)
          show r.interp.conc B (e j)
          rw [← hd]; exact (conc_at h ha' B).2 hva
        · show r.interp.conc B (r.den d (r.nx d i))
          refine (conc_at h (adm_nx h fun k hk => ?_) B).2 hva
          simp only [RealE.inst, RealE.tgt, hk, atC] at hva
          exact hasF_c hva
        · obtain ⟨ha', hd, -⟩ := hσ j (hgrd j rfl)
          show r.interp.role R d (e j)
          rw [← hd]
          refine role_out h (fun hy => ?_) (fun k hk => ?_) hva
          · rw [hy] at ha'; exact ha'
          · rw [hk] at ha'; exact ha'.1
        · show r.interp.role R d (r.den d (r.nx d i))
          refine role_out h (fun hy => h.yOK d i hy) (fun k hk => h.rep d i k hk) hva
        · obtain ⟨ha', hd, -⟩ := hσ j (hgrd j rfl)
          show r.interp.role R (e j) d
          rw [← hd]
          refine role_in h (fun hy => ?_) (fun k hk => ?_) hva
          · rw [hy] at ha'; exact ha'
          · rw [hk] at ha'; exact ha'.1
        · show r.interp.role R (r.den d (r.nx d i)) d
          refine role_in h (fun hy => h.yOK d i hy) (fun k hk => h.rep d i k hk) hva
      · have hq' : q ∈ oc.heq ++ oc.hne := List.mem_append_left _ hq
        refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
        rw [hev q.1 (fun j hj => hs.grdq q hq' j (Or.inl hj)),
          hev q.2 (fun j hj => hs.grdq q hq' j (Or.inr hj))]
        exact hqe
      · have hq' : q ∈ oc.heq ++ oc.hne := List.mem_append_right _ hq
        refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
        rw [hev q.1 (fun j hj => hs.grdq q hq' j (Or.inl hj)),
          hev q.2 (fun j hj => hs.grdq q hq' j (Or.inr hj))]
        exact hqe
  · intro o e
    show r.V e _ ↔ _
    by_cases he : ∃ o', e = r.ind o'
    · obtain ⟨o', rfl⟩ := he
      rw [h.rootC, h.nomExact]
    · push Not at he
      exact ⟨fun h' => absurd h' (h.nonRoot e he o), fun h' => absurd h' (he o)⟩

/-- **`nn` from role sets.**  If the ground role atoms `R(x, o)` of anonymous
elements use only roles in `NRo`, their atoms `R(o, x)` only roles in
`NRi`, and no guard of a clause with several neighbours reads such an atom
from the individual's side (`R(x, z)` with `R ∈ NRi`, `R(z, x)` with
`R ∈ NRo`), then `RealEOK.nn` holds. -/
theorem nn_of_roles {O : List (OClauseE F Con Rol)} {r : RealE F Con Rol Ind E}
    {NRo NRi : Rol → Prop}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → NRo R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → NRi R)
    (hcl : ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body,
      (∀ R j, g = .out R (.z j) → ¬ NRi R) ∧ (∀ R j, g = .inn R (.z j) → ¬ NRo R)) :
    ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o)) := by
  intro oc hoc hno g hg n o han
  exact ⟨fun R j hgR hv => (hcl oc hoc hno g hg).1 R j hgR (hri n o R han hv),
    fun R j hgR hv => (hcl oc hoc hno g hg).2 R j hgR (hro n o R han hv)⟩

/-! ## The positive route is an instance

Every realisation of the positive route (`Redirect.RealOK`, which
`PredK.PosRunOK` delivers from KM's closure conditions) with a parent map
meets `RealEOK` for its clauses read as clauses with equality: the
obligations of this module are those of the positive route plus what number
restrictions add (merges, the equality heads, `nn`). -/

/-- A clause without equality as a clause with equality. -/
def embE (oc : OClause F Con Rol) : OClauseE F Con Rol := ⟨oc.body, oc.head, [], []⟩

/-- The positive route's realisation with a parent map. -/
def toE (r : Real F Con Rol Ind E) (par : E → E) : RealE F Con Rol Ind E where
  V := r.V
  nx e i := match r.ρ e i with
    | some o => .o o
    | none => .f i
  next := r.next
  par := par
  ind := r.ind
  gc := r.gc
  gr := r.gr

theorem toE_nx_f {r : Real F Con Rol Ind E} {par : E → E} {e : E} {i j : F}
    (h : (toE r par).nx e i = .f j) : r.ρ e i = none ∧ j = i := by
  simp only [toE] at h
  rcases hr : r.ρ e i with _ | o <;> rw [hr] at h
  · exact ⟨rfl, (NX.f.inj h).symm⟩
  · cases h

theorem toE_nx_none {r : Real F Con Rol Ind E} {par : E → E} {e : E} {i : F}
    (h : r.ρ e i = none) : (toE r par).nx e i = .f i := by
  simp only [toE, h]

theorem one_of_rshape {oc : OClause F Con Rol} (h : RShape oc) : One (embE oc) :=
  ⟨h.zero, h.noF, rfl, rfl⟩

theorem eshape_of_rshape {oc : OClause F Con Rol} (h : RShape oc) : EShape (embE oc) := by
  refine ⟨h.guarded.1, h.guarded.2, fun q hq => by simp [embE] at hq, ?_⟩
  intro a ha b hb j hja hjb
  have hz : ∀ x ∈ oc.body, x.guards j → j = 0 := by
    intro x hx hxj
    rcases guards_cases hxj with ⟨R, rfl⟩ | ⟨R, rfl⟩
    · exact h.zero _ (List.mem_append_left _ hx) j rfl
    · exact h.zero _ (List.mem_append_left _ hx) j rfl
  have := hz a ha hja; subst this
  exact h.oneRole a ha b hb hja hjb

/-- The instance of an atom with neighbour terms `z₀` only is the positive
route's instance at the target of `z₀`. -/
theorem inst_toE {r : Real F Con Rol Ind E} {par : E → E} {e : E} {σ : ℕ → NX F Ind}
    {t : NX F Ind} (ht : ∀ i, t = .f i → r.ρ e i = none) {a : OA F Con Rol}
    (hz : ∀ j, a.term? = some (.z j) → j = 0 ∧ σ 0 = t) :
    (toE r par).inst e σ a = instX (r.ρ e) (fun _ => t) a := by
  rcases a with B | ⟨B, u⟩ | ⟨R, u⟩ | ⟨R, u⟩
  · rfl
  all_goals rcases u with j | i
  all_goals first
    | (obtain ⟨rfl, hs⟩ := hz j rfl
       simp only [RealE.inst, RealE.tgt, instX, hs]
       rcases t with _ | k | o
       · rfl
       · simp [atC, atO, atI, SyncEq.rwA, ht k rfl]
       · rfl)
    | (simp only [RealE.inst, RealE.tgt, instX, toE]
       rcases hr : r.ρ e i with _ | o <;> simp [atC, atO, atI, SyncEq.rwA, hr])

/-- **The positive route's obligations give `RealEOK`.** -/
theorem realEOK_of_realOK {O : List (OClause F Con Rol)} {nom : Ind → Con}
    {r : Real F Con Rol Ind E} (hO : ∀ oc ∈ O, RShape oc) (h : RealOK O nom r) (par : E → E)
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = e) :
    RealEOK (O.map embE) nom (toE r par) where
  gnd := h.gnd
  rootC := h.rootC
  rootRo := h.rootRo
  rootRi := h.rootRi
  childNR e i o hi := h.childNR e i o (toE_nx_f hi).1
  rep e i j hi := by
    obtain ⟨h1, rfl⟩ := toE_nx_f hi
    exact toE_nx_none h1
  parOK e i hi hf := hpar e i (toE_nx_f hi).1 hf
  yOK e i hi := by
    simp only [toE] at hi
    rcases hr : r.ρ e i with _ | o <;> rw [hr] at hi <;> cases hi
  ifc e i hi hf := h.ifc e i (toE_nx_f hi).1 hf
  nomExact o o' := by
    show r.gc (nom o) o' ↔ r.ind o' = r.ind o
    rw [h.nomExact]
    exact ⟨fun h' => h' ▸ rfl, fun h' => h.indInj h'⟩
  nonRoot := h.nonRoot
  loc e oc' hoc' σ hadm hb := by
    classical
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    have hs := hO oc hoc
    -- the target of `z₀`: `σ 0` if `z₀` is guarded, else the predecessor
    let t : NX F Ind := if (∃ g ∈ oc.body, g.guards 0) then σ 0 else .y
    have ht : ∀ i, t = .f i → r.ρ e i = none := by
      intro i hti
      by_cases hg : ∃ g ∈ oc.body, g.guards 0
      · simp only [t, if_pos hg] at hti
        have := hadm 0 hg
        rw [hti] at this
        exact (toE_nx_f this.1).1
      · simp only [t, if_neg hg] at hti; cases hti
    have hz : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → j = 0 ∧ σ 0 = t := by
      intro a ha j hj
      have hj0 := hs.zero a ha j hj
      subst hj0
      obtain ⟨g, hg, hg0⟩ := hs.guarded.2 a ha 0 hj
      refine ⟨rfl, ?_⟩
      simp only [t, if_pos (⟨g, hg, hg0⟩ : ∃ g ∈ oc.body, g.guards 0)]
    have hadmT : AdmT (r.ρ e) t := by
      rcases ht' : t with _ | i | o
      · trivial
      · exact ht i ht'
      · trivial
    obtain ⟨a, ha, hva⟩ := h.loc e oc hoc t hadmT (fun a ha => by
      rw [← inst_toE ht (hz a (List.mem_append_left _ ha))]; exact hb a ha)
    exact Or.inl ⟨a, ha, by rw [inst_toE ht (hz a (List.mem_append_right _ ha))]; exact hva⟩
  inv e oc' hoc' _ o hb := by
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    exact h.inv e oc hoc o hb
  nn oc' hoc' hno := by
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    exact absurd (one_of_rshape (hO oc hoc)) hno

/-- `redirectE_model` on the positive route: the clauses hold with the exact
nominal semantics (the statement of `Redirect.redirect_model`, recovered
through the new obligations). -/
theorem redirectE_of_real {O : List (OClause F Con Rol)} {nom : Ind → Con}
    {r : Real F Con Rol Ind E} (hO : ∀ oc ∈ O, RShape oc) (h : RealOK O nom r) (par : E → E)
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = e) :
    ModelE (toE r par).interp (O.map embE) ∧
      ∀ o e, (toE r par).interp.conc (nom o) e ↔ e = r.ind o :=
  let h' := redirectE_model (fun oc hoc => by
    obtain ⟨oc, hoc', rfl⟩ := List.mem_map.1 hoc
    exact eshape_of_rshape (hO oc hoc')) (realEOK_of_realOK hO h par hpar)
  ⟨h'.1, h'.2.1⟩

end Model

end ContextCalculus.CBAlg.RedirectEq
