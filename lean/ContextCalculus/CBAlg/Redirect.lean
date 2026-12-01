import ContextCalculus.CBAlg.SyncEq

/-!
# The redirected model: successors in `{o}` are the individual `o`

`SyncEq.nv_sync_not_derivable` shows that the engine's rules do not make a
Skolem successor in a nominal `{o}` carry the names of `o` (`SyncOK`); what Eq
on `f_i(x) ≈ o` gives is that the context's clauses hold when the successor
**is** `o` (`SyncEq.redir_sat`).  This module builds the model that uses
exactly that: every successor that an element's valuation places in a nominal
is redirected to the individual, every other successor is a child element.

The construction is stated over an abstract **realisation** (`Real`): a type
of elements, each with an extended valuation `V e` over the atoms `XA` of an
ordinary context with individual terms, its redirection `ρ e` (`f_i ↦ o`), its
children `next e i`, the individuals `ind o`, and a ground valuation `gc`,
`gr` (the ground context's model).  The interpretation (`Real.interp`):

* `B` holds at `e` iff `V e (B(x))`;
* `f_i(e)` is `ind o` if `ρ e i = some o`, else `next e i`;
* `R(a, b)` holds iff one of the four sources says so: the parent's
  `R(x, f_i(x))` or `R(f_i(x), x)` towards a child, or a ground role atom
  `R(x, o)`, `R(o, x)` in the valuation of the non-individual end.

`RealOK` lists what each element must satisfy; these are the obligations a
closed engine state has to meet (sections 4.28, 4.29 of
docs/CB-ALGORITHM-PROOF.md):

* `gnd`, `rootC`, `rootRo`, `rootRi`: every element reads ground atoms in the
  ground model (ground agreement, plan step R2), and individuals carry it;
* `ifc`: a child's `x`- and `y`-atoms are its parent's view (the interface of
  `Forest.lean`);
* `nomExact`, `nonRoot`: the ground model puts `o'` into `{o}` only for
  `o' = o` (no equality between individuals), and no non-individual element is
  in a nominal (an element in `{o}` is redirected by its parent);
* `loc`: every ontology clause instance with the centre at the element and the
  neighbour at its predecessor `y`, a successor `f_i(x)` (redirected by `ρ`),
  or an individual `o` holds in its valuation (Hyper in an ordinary context,
  with `z ↦ o` allowed, composed with the Eq rewrite; plan step R3, first
  part);
* `inv`: every ontology clause instance with the centre at an individual `o`
  and the neighbour at the element holds in the element's valuation (the
  paper's r-Succ of `R(o, y)` / `R(y, o)`, Hyper in the ground context, r-Pred
  of `B(y)` back; plan step R3, second part).

**`redirect_model`**: for clauses of KM's normal form with at most one
neighbour variable, one body role atom, and no Skolem head next to a neighbour
(`RShape`), the interpretation is a model of the clauses, satisfies the
nominal semantics `{o}^I = {ind o}` exactly, and carries the ground model at
the individuals.  No name-uniformity (`SyncOK`) is used.
-/

namespace ContextCalculus.CBAlg.Redirect

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq

set_option linter.unusedSectionVars false

variable {F Con Rol Ind E : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Where an instance sends the neighbour variable: the predecessor `y`, a
successor `f_i(x)`, or an individual `o`. -/
inductive NX (F Ind : Type) where
  | y : NX F Ind
  | f : F → NX F Ind
  | o : Ind → NX F Ind

/-- Instance of an ontology atom at an element (`x ↦ x`), the neighbours by
`σ`, every successor position rewritten by `ρ` (Eq on `f_i(x) ≈ o`). -/
def instX (ρ : F → Option Ind) (σ : ℕ → NX F Ind) : OA F Con Rol → XA F Con Rol Ind
  | .cx B => .l (.cx B)
  | .cn B (.f i) => SyncEq.rwA ρ (.cn B (.f i))
  | .out R (.f i) => SyncEq.rwA ρ (.out R (.f i))
  | .inn R (.f i) => SyncEq.rwA ρ (.inn R (.f i))
  | .cn B (.z j) => match σ j with
    | .y => .l (.cn B .y)
    | .f i => SyncEq.rwA ρ (.cn B (.f i))
    | .o o => .g B o
  | .out R (.z j) => match σ j with
    | .y => .l (.out R .y)
    | .f i => SyncEq.rwA ρ (.out R (.f i))
    | .o o => .ro R o
  | .inn R (.z j) => match σ j with
    | .y => .l (.inn R .y)
    | .f i => SyncEq.rwA ρ (.inn R (.f i))
    | .o o => .ri R o

/-- Instance of an ontology atom with the centre at the individual `o` and
the neighbours at the element, read in the element's valuation:
`B(x) ↦ B(o)`, `B(z) ↦ B(x)`, `R(x, z) ↦ R(o, x)`, `R(z, x) ↦ R(x, o)`.
(Skolem atoms do not occur in the clauses this is used for.) -/
def invX (o : Ind) : OA F Con Rol → XA F Con Rol Ind
  | .cx B => .g B o
  | .cn B _ => .l (.cx B)
  | .out R _ => .ri R o
  | .inn R _ => .ro R o

/-- A realisation: elements with extended valuations, redirections and
children, the individuals, and the ground model. -/
structure Real (F Con Rol Ind E : Type) where
  V : E → XA F Con Rol Ind → Prop
  ρ : E → F → Option Ind
  next : E → F → E
  ind : Ind → E
  gc : Con → Ind → Prop
  gr : Rol → Ind → Ind → Prop

namespace Real

variable (r : Real F Con Rol Ind E)

/-- The Skolem function: redirected successors are individuals. -/
def fn (i : F) (e : E) : E :=
  match r.ρ e i with
  | some o => r.ind o
  | none => r.next e i

/-- Roles: from a parent's successor atoms, or from a ground role atom of
the non-individual end. -/
def role (R : Rol) (a b : E) : Prop :=
  (∃ i, r.ρ a i = none ∧ r.next a i = b ∧ r.V a (.l (.out R (.f i)))) ∨
  (∃ i, r.ρ b i = none ∧ r.next b i = a ∧ r.V b (.l (.inn R (.f i)))) ∨
  (∃ o, b = r.ind o ∧ r.V a (.ro R o)) ∨
  (∃ o, a = r.ind o ∧ r.V b (.ri R o))

/-- The redirected interpretation. -/
def interp : Interp F Con Rol E where
  conc B e := r.V e (.l (.cx B))
  role := r.role
  fn := r.fn

end Real

/-- Some atom over `f_i(x)` is true: the successor exists. -/
def HasF (V : XA F Con Rol Ind → Prop) (i : F) : Prop :=
  ∃ a : LA F Con Rol, a.isF i = true ∧ V (.l a)

/-- The neighbour targets an instance at an element may use: the
predecessor, a successor that is not redirected, or an individual. -/
def AdmT (ρ : F → Option Ind) : NX F Ind → Prop
  | .y => True
  | .f i => ρ i = none
  | .o _ => True

/-- What a realisation must satisfy (the obligations of a closed state). -/
structure RealOK (O : List (OClause F Con Rol)) (nom : Ind → Con) (r : Real F Con Rol Ind E) :
    Prop where
  gnd : ∀ e B o, r.V e (.g B o) ↔ r.gc B o
  rootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o
  rootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o'
  rootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o
  indInj : Function.Injective r.ind
  childNR : ∀ e i o, r.ρ e i = none → r.next e i ≠ r.ind o
  ifc : ∀ e i, r.ρ e i = none → HasF (r.V e) i →
    (∀ B, r.V (r.next e i) (.l (.cx B)) ↔ r.V e (.l (.cn B (.f i)))) ∧
    (∀ B, r.V (r.next e i) (.l (.cn B .y)) ↔ r.V e (.l (.cx B))) ∧
    (∀ R, r.V (r.next e i) (.l (.out R .y)) ↔ r.V e (.l (.inn R (.f i)))) ∧
    (∀ R, r.V (r.next e i) (.l (.inn R .y)) ↔ r.V e (.l (.out R (.f i))))
  nomExact : ∀ o o', r.gc (nom o) o' ↔ o' = o
  nonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o)))
  loc : ∀ e, ∀ oc ∈ O, ∀ t : NX F Ind, AdmT (r.ρ e) t →
    (∀ a ∈ oc.body, r.V e (instX (r.ρ e) (fun _ => t) a)) →
      ∃ a ∈ oc.head, r.V e (instX (r.ρ e) (fun _ => t) a)
  inv : ∀ e, ∀ oc ∈ O, ∀ o : Ind,
    (∀ a ∈ oc.body, r.V e (invX o a)) → ∃ a ∈ oc.head, r.V e (invX o a)

/-- Clauses of KM's normal form without number restrictions: guarded, one
neighbour variable `z₀`, one body role atom, and no Skolem head next to a
neighbour (existentials have concept bodies). -/
structure RShape (oc : OClause F Con Rol) : Prop where
  guarded : oc.Guarded
  zero : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → j = 0
  oneRole : ∀ a ∈ oc.body, ∀ b ∈ oc.body, a.guards 0 → b.guards 0 → a = b
  noF : (∃ g ∈ oc.body, g.guards 0) → ∀ a ∈ oc.head, a.hasF = false

section Model

variable {O : List (OClause F Con Rol)} {nom : Ind → Con} {r : Real F Con Rol Ind E}

theorem rwA_of_none {ρ : F → Option Ind} {i : F} (h : ρ i = none) (a : LA F Con Rol)
    (ha : a.isF i = true) : (SyncEq.rwA ρ a : XA F Con Rol Ind) = .l a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · rfl
  all_goals
    rcases t with _ | j
    · rfl
    · simp only [LA.isF, decide_eq_true_eq] at ha
      subst ha
      simp [SyncEq.rwA, h]

/-- One way of reading an instance with the neighbour `n` of the centre `d`:
an element `d'` and an atom map `W` such that concept atoms agree with the
interpretation, true role atoms are true in it, and the clause instances
hold. -/
structure Pack (O : List (OClause F Con Rol)) (r : Real F Con Rol Ind E) (d n : E)
    (W : OA F Con Rol → XA F Con Rol Ind) (d' : E) : Prop where
  cx : ∀ B, r.interp.conc B d ↔ r.V d' (W (.cx B))
  cz : ∀ B, r.interp.conc B n ↔ r.V d' (W (.cn B (.z 0)))
  out : ∀ R, r.V d' (W (.out R (.z 0))) → r.interp.role R d n
  inn : ∀ R, r.V d' (W (.inn R (.z 0))) → r.interp.role R n d
  cl : ∀ oc ∈ O, (∀ a ∈ oc.body, r.V d' (W a)) → ∃ a ∈ oc.head, r.V d' (W a)

/-- The neighbour is a child `f_i(d)`. -/
theorem pack_f (h : RealOK O nom r) {d : E} {i : F} (hρ : r.ρ d i = none)
    (hf : HasF (r.V d) i) :
    Pack O r d (r.next d i) (instX (r.ρ d) (fun _ => .f i)) d := by
  obtain ⟨h1, -, -, -⟩ := h.ifc d i hρ hf
  refine ⟨fun B => Iff.rfl, fun B => ?_, fun R hR => ?_, fun R hR => ?_, fun oc hoc => h.loc d oc hoc _ hρ⟩
  · simp only [instX, rwA_of_none hρ (.cn B (.f i)) (by simp [LA.isF])]
    exact h1 B
  · simp only [instX, rwA_of_none hρ (.out R (.f i)) (by simp [LA.isF])] at hR
    exact Or.inl ⟨i, hρ, rfl, hR⟩
  · simp only [instX, rwA_of_none hρ (.inn R (.f i)) (by simp [LA.isF])] at hR
    exact Or.inr (Or.inl ⟨i, hρ, rfl, hR⟩)

/-- The neighbour is the parent `n` of `d = f_i(n)`. -/
theorem pack_y (h : RealOK O nom r) {n : E} {i : F} (hρ : r.ρ n i = none)
    (hf : HasF (r.V n) i) :
    Pack O r (r.next n i) n (instX (r.ρ (r.next n i)) (fun _ => .y)) (r.next n i) := by
  obtain ⟨-, h2, h3, h4⟩ := h.ifc n i hρ hf
  refine ⟨fun B => Iff.rfl, fun B => (h2 B).symm, fun R hR => ?_, fun R hR => ?_,
    fun oc hoc => h.loc _ oc hoc _ trivial⟩
  · exact Or.inr (Or.inl ⟨i, hρ, rfl, (h3 R).1 hR⟩)
  · exact Or.inl ⟨i, hρ, rfl, (h4 R).1 hR⟩

/-- The neighbour is an individual `o`, read through the ground atoms of
`d`. -/
theorem pack_o (h : RealOK O nom r) (d : E) (o : Ind) :
    Pack O r d (r.ind o) (instX (r.ρ d) (fun _ => .o o)) d := by
  refine ⟨fun B => Iff.rfl, fun B => ?_, fun R hR => ?_, fun R hR => ?_, fun oc hoc => h.loc d oc hoc _ trivial⟩
  · show r.V (r.ind o) _ ↔ r.V d (.g B o)
    rw [h.rootC, h.gnd]
  · exact Or.inr (Or.inr (Or.inl ⟨o, rfl, hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o, rfl, hR⟩))

/-- The centre is an individual `o`, the neighbour `n` reads it through its
ground atoms. -/
theorem pack_inv (h : RealOK O nom r) (n : E) (o : Ind) :
    Pack O r (r.ind o) n (invX o) n := by
  refine ⟨fun B => ?_, fun B => Iff.rfl, fun R hR => ?_, fun R hR => ?_, fun oc hoc => h.inv n oc hoc o⟩
  · show r.V (r.ind o) _ ↔ r.V n (.g B o)
    rw [h.rootC, h.gnd]
  · exact Or.inr (Or.inr (Or.inr ⟨o, rfl, hR⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨o, rfl, hR⟩))

/-- A clause with a neighbour holds at `d` with neighbour `e 0` once a pack
reads its guard as true. -/
theorem close_nbr {oc : OClause F Con Rol} (hoc : oc ∈ O) (hs : RShape oc) {d n d' : E}
    {W : OA F Con Rol → XA F Con Rol Ind} (hp : Pack O r d n W d') {g : OA F Con Rol}
    (hg : g ∈ oc.body) (hg0 : g.guards 0) (hW : r.V d' (W g)) (e : ℕ → E) (he : e 0 = n)
    (hb : ∀ a ∈ oc.body, holdsO r.interp d e a) : ∃ a ∈ oc.head, holdsO r.interp d e a := by
  have hbody : ∀ a ∈ oc.body, r.V d' (W a) := by
    intro a ha
    have hz := hs.zero a (List.mem_append_left _ ha)
    have hnf := hs.guarded.1 a ha
    have hb' := hb a ha
    rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
    · exact (hp.cx B).1 hb'
    all_goals rcases t with j | i
    all_goals try (simp [OA.hasF, OA.term?] at hnf)
    all_goals have hj := hz j rfl; subst hj
    · simp only [holdsO, evalO, he] at hb'
      exact (hp.cz B).1 hb'
    · have := hs.oneRole _ ha g hg (by simp [OA.guards]) hg0; subst this; exact hW
    · have := hs.oneRole _ ha g hg (by simp [OA.guards]) hg0; subst this; exact hW
  obtain ⟨a, ha, hWa⟩ := hp.cl oc hoc hbody
  refine ⟨a, ha, ?_⟩
  have hz := hs.zero a (List.mem_append_right _ ha)
  have hnf := hs.noF ⟨g, hg, hg0⟩ a ha
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact (hp.cx B).2 hWa
  all_goals rcases t with j | i
  all_goals try (simp [OA.hasF, OA.term?] at hnf)
  all_goals have hj := hz j rfl; subst hj
  · simp only [holdsO, evalO, he]; exact (hp.cz B).2 hWa
  · simp only [holdsO, evalO, he]; exact hp.out R hWa
  · simp only [holdsO, evalO, he]; exact hp.inn R hWa

theorem hasF_of {V : XA F Con Rol Ind → Prop} {i : F} {a : LA F Con Rol} (ha : a.isF i = true)
    (hV : V (.l a)) : HasF V i := ⟨a, ha, hV⟩

/-- **The redirected model.**  For clauses of shape `RShape`, a realisation
meeting `RealOK` gives a model of the clauses with the exact nominal semantics
and the ground model at the individuals. -/
theorem redirect_model (hO : ∀ oc ∈ O, RShape oc) (h : RealOK O nom r) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧
      (∀ R o o', r.interp.role R (r.ind o) (r.ind o') ↔ r.gr R o o') := by
  classical
  refine ⟨?_, ?_, fun B o => h.rootC o B, ?_⟩
  · intro oc hoc d e hb
    have hs := hO oc hoc
    by_cases hg : ∃ g ∈ oc.body, g.guards 0
    · obtain ⟨g, hgb, hg0⟩ := hg
      have hbg := hb g hgb
      rcases g with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
      · exact hg0.elim
      · exact hg0.elim
      · rcases t with j | i
        · simp only [OA.guards] at hg0; subst hg0
          simp only [holdsO, evalO] at hbg
          rcases hbg with ⟨i, hρ, hn, hV⟩ | ⟨i, hρ, hn, hV⟩ | ⟨o, hn, hV⟩ | ⟨o, hd, hV⟩
          · refine close_nbr hoc hs (pack_f h hρ (hasF_of (a := .out R (.f i)) (by simp [LA.isF]) hV))
              hgb (by simp [OA.guards]) ?_ e hn.symm hb
            simp only [instX, rwA_of_none hρ (.out R (.f i)) (by simp [LA.isF])]; exact hV
          · subst hn
            refine close_nbr hoc hs (pack_y h hρ (hasF_of (a := .inn R (.f i)) (by simp [LA.isF]) hV))
              hgb (by simp [OA.guards]) ?_ e rfl hb
            exact ((h.ifc _ i hρ (hasF_of (a := .inn R (.f i)) (by simp [LA.isF]) hV)).2.2.1 R).2 hV
          · exact close_nbr hoc hs (pack_o h d o) hgb (by simp [OA.guards]) hV e hn hb
          · subst hd
            exact close_nbr hoc hs (pack_inv h (e 0) o) hgb (by simp [OA.guards]) hV e rfl hb
        · exact hg0.elim
      · rcases t with j | i
        · simp only [OA.guards] at hg0; subst hg0
          simp only [holdsO, evalO] at hbg
          rcases hbg with ⟨i, hρ, hn, hV⟩ | ⟨i, hρ, hn, hV⟩ | ⟨o, hd, hV⟩ | ⟨o, hn, hV⟩
          · subst hn
            refine close_nbr hoc hs (pack_y h hρ (hasF_of (a := .out R (.f i)) (by simp [LA.isF]) hV))
              hgb (by simp [OA.guards]) ?_ e rfl hb
            exact ((h.ifc _ i hρ (hasF_of (a := .out R (.f i)) (by simp [LA.isF]) hV)).2.2.2 R).2 hV
          · refine close_nbr hoc hs (pack_f h hρ (hasF_of (a := .inn R (.f i)) (by simp [LA.isF]) hV))
              hgb (by simp [OA.guards]) ?_ e hn.symm hb
            simp only [instX, rwA_of_none hρ (.inn R (.f i)) (by simp [LA.isF])]; exact hV
          · subst hd
            exact close_nbr hoc hs (pack_inv h (e 0) o) hgb (by simp [OA.guards]) hV e rfl hb
          · exact close_nbr hoc hs (pack_o h d o) hgb (by simp [OA.guards]) hV e hn hb
        · exact hg0.elim
    · -- no neighbour: atoms over `x` and Skolem heads only
      have hnz : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? ≠ some (.z j) := by
        intro a ha j hj
        obtain ⟨g, hg', hgj⟩ := hs.guarded.2 a ha j hj
        have := hs.zero a ha j hj; subst this
        exact hg ⟨g, hg', hgj⟩
      have hbody : ∀ a ∈ oc.body, r.V d (instX (r.ρ d) (fun _ => .y) a) := by
        intro a ha
        have hz := hnz a (List.mem_append_left _ ha)
        have hnf := hs.guarded.1 a ha
        rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
        · exact hb _ ha
        all_goals rcases t with j | i
        all_goals first
          | exact absurd rfl (hz j)
          | simp [OA.hasF, OA.term?] at hnf
      obtain ⟨a, ha, hVa⟩ := h.loc d oc hoc .y trivial hbody
      refine ⟨a, ha, ?_⟩
      have hz := hnz a (List.mem_append_right _ ha)
      rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
      · exact hVa
      all_goals rcases t with j | i
      all_goals try exact absurd rfl (hz j)
      all_goals
        simp only [holdsO, evalO, Real.interp, Real.fn]
        simp only [instX] at hVa
        rcases hρ : r.ρ d i with _ | o
      · rw [rwA_of_none hρ _ (by simp [LA.isF])] at hVa
        exact ((h.ifc d i hρ (hasF_of (by simp [LA.isF]) hVa)).1 B).2 hVa
      · rw [SyncEq.rwA_cn hρ] at hVa
        exact (h.rootC o B).2 ((h.gnd d B o).1 hVa)
      · rw [rwA_of_none hρ _ (by simp [LA.isF])] at hVa
        exact Or.inl ⟨i, hρ, rfl, hVa⟩
      · simp only [SyncEq.rwA, hρ] at hVa
        exact Or.inr (Or.inr (Or.inl ⟨o, rfl, hVa⟩))
      · rw [rwA_of_none hρ _ (by simp [LA.isF])] at hVa
        exact Or.inr (Or.inl ⟨i, hρ, rfl, hVa⟩)
      · simp only [SyncEq.rwA, hρ] at hVa
        exact Or.inr (Or.inr (Or.inr ⟨o, rfl, hVa⟩))
  · intro o e
    show r.V e _ ↔ _
    by_cases he : ∃ o', e = r.ind o'
    · obtain ⟨o', rfl⟩ := he
      rw [h.rootC, h.nomExact]
      exact ⟨fun h' => h' ▸ rfl, fun h' => h.indInj h'⟩
    · push Not at he
      exact ⟨fun h' => absurd h' (h.nonRoot e he o), fun h' => absurd h' (he o)⟩
  · intro R o o'
    constructor
    · rintro (⟨i, hρ, hn, -⟩ | ⟨i, hρ, hn, -⟩ | ⟨o'', hn, hV⟩ | ⟨o'', hd, hV⟩)
      · exact absurd hn (h.childNR _ i o' hρ)
      · exact absurd hn (h.childNR _ i o hρ)
      · rw [← h.indInj hn] at hV; exact (h.rootRo o R o').1 hV
      · rw [← h.indInj hd] at hV; exact (h.rootRi o' R o).1 hV
    · intro hg
      exact Or.inr (Or.inr (Or.inl ⟨o', rfl, (h.rootRo o R o').2 hg⟩))

end Model

end ContextCalculus.CBAlg.Redirect
