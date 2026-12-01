import ContextCalculus.CBAlg.EqPred
import ContextCalculus.CBAlg.GroundProc
import ContextCalculus.CBAlg.Equality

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

Step 2 (Hyper at the individuals):

* `encS`: every encoding of a ground atom (a role atom between two
  individuals has two; Eq into `R(f(o'), o)` produces the `inn` one, KM
  stores one atom); `hypRes`, `HypClosed`: Hyper with equality at every
  individual, for every encoding of the body instances.
* **`geq_hyper`**: under `HypClosed`, every ontology clause with equality
  whose body has no Skolem term holds in `gI` at every individual element,
  for every choice of neighbours among the normal forms.

Not yet: the forest below the irreducible Skolem terms, the interface with
the successor contexts (`y ≈ o`), the engine's run
(docs/CB-ALGORITHM-PROOF.md section 4.56).
-/

namespace ContextCalculus.CBAlg.GroundEq

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred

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

variable {nf : GT F Ind → GT F Ind} (J : GP Con Rol Ind → GT F Ind → Prop)

/-- The normal forms: the domain of the model. -/
abbrev NF (nf : GT F Ind → GT F Ind) := {t : GT F Ind // nf t = t}

/-- The interpretation on the normal forms: `B` by `J`, `R` by either
encoding, `f_k(o)` denotes `nf (f_k(o))`. -/
def gI (hid : ∀ u, nf (nf u) = nf u) : Interp F Con Rol (NF nf) where
  conc B d := J (.c B) d.1
  role R d e := (∃ o, d.1 = .i o ∧ J (.out R o) e.1) ∨ (∃ o, e.1 = .i o ∧ J (.inn R o) d.1)
  fn k d := match d.1 with
    | .i o => ⟨nf (.f k o), hid _⟩
    | .f _ _ => d

/-- The individuals. -/
def gind (hfix : ∀ o, nf (.i o) = .i o) : Ind → NF nf := fun o => ⟨.i o, hfix o⟩

variable {J}

/-- **Every ground term denotes its normal form.** -/
theorem evG_gI (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o) (t : GT F Ind) :
    (evG (gI J hid) (gind hfix) t).1 = nf t := by
  cases t with
  | i o => exact (hfix o).symm
  | f k o => rfl

/-- Atoms of the ground context: no role atom between two Skolem terms. -/
def GAOK : GA F Con Rol Ind → Prop
  | .r _ (.f _ _) (.f _ _) => False
  | _ => True

/-- **An atom true in the candidate valuation is true in `gI`.** -/
theorem holdsG_of_val (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o)
    (a : GA F Con Rol Ind) (ha : GAOK a) (h : EqPred.val nf J (encA a)) :
    holdsG (gI J hid) (gind hfix) a := by
  cases a with
  | c B t =>
    show J (.c B) (evG (gI J hid) (gind hfix) t).1
    rw [evG_gI hid hfix]; exact h
  | r R s t =>
    show (∃ o, (evG (gI J hid) (gind hfix) s).1 = .i o ∧ J (.out R o) (evG (gI J hid) (gind hfix) t).1) ∨
      (∃ o, (evG (gI J hid) (gind hfix) t).1 = .i o ∧ J (.inn R o) (evG (gI J hid) (gind hfix) s).1)
    rw [evG_gI hid hfix, evG_gI hid hfix]
    rcases s with o | ⟨k, o⟩
    · exact Or.inl ⟨o, hfix o, h⟩
    · rcases t with o' | ⟨k', o'⟩
      · exact Or.inr ⟨o', hfix o', h⟩
      · exact ha.elim

/-- **Concept atoms are read exactly.** -/
theorem holdsG_c_iff (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o) (B : Con)
    (t : GT F Ind) :
    holdsG (gI J hid) (gind hfix) (.c B t) ↔ EqPred.val nf J (encA (.c B t)) := by
  show J (.c B) (evG (gI J hid) (gind hfix) t).1 ↔ J (.c B) (nf t)
  rw [evG_gI hid hfix]

/-- **Equations are read exactly.** -/
theorem evG_eq_iff (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o) (s t : GT F Ind) :
    evG (gI J hid) (gind hfix) s = evG (gI J hid) (gind hfix) t ↔ EqPred.val nf J (.e s t) := by
  rw [Subtype.ext_iff, evG_gI hid hfix, evG_gI hid hfix]; rfl

/-! ## Step 2: Hyper at the individuals -/

/-- Every encoding of a ground atom (a role atom between two individuals has
two: Eq into `R(f(o'), o)` produces the `inn` one). -/
def encS : GA F Con Rol Ind → Finset (MA (GT F Ind) (GP Con Rol Ind))
  | .c B t => {.p (.c B) t}
  | .r R (.i o) (.i o') => {.p (.out R o) (.i o'), .p (.inn R o') (.i o)}
  | .r R (.i o) (.f k o') => {.p (.out R o) (.f k o')}
  | .r R (.f k o) (.i o') => {.p (.inn R o') (.f k o)}
  | .r _ (.f k o) (.f _ _) => {.p .junk (.f k o)}

/-- An ontology term at the individual `o` with neighbours `σ`. -/
def instTG (o : Ind) (σ : ℕ → GT F Ind) : OT F → GT F Ind
  | .z j => σ j
  | .f k => .f k o

variable (tr : GT F Ind → ℕ)

/-- An oriented equation atom. -/
def eqA (s t : GT F Ind) : MA (GT F Ind) (GP Con Rol Ind) :=
  .e (EqFlat.ori tr s t).1 (EqFlat.ori tr s t).2

/-- The Hyper resolvent of an ontology clause with equality at `o`: the
premises' other literals, the head instance, the head equations, and the
head inequations as body equations. -/
def hypRes (o : Ind) (σ : ℕ → GT F Ind) (oc : OClauseE F Con Rol)
    (prem : OA F Con Rol → GEC F Con Rol Ind) (pick : OA F Con Rol → MA (GT F Ind) (GP Con Rol Ind)) :
    GEC F Con Rol Ind :=
  ⟨oc.body.toFinset.biUnion (fun a => (prem a).neg) ∪
      (oc.hne.map (fun q => eqA tr (instTG o σ q.1) (instTG o σ q.2))).toFinset,
    oc.body.toFinset.biUnion (fun a => (prem a).pos.erase (pick a)) ∪
      (oc.head.map (fun a => encA (instG o σ a))).toFinset ∪
      (oc.heq.map (fun q => eqA tr (instTG o σ q.1) (instTG o σ q.2))).toFinset⟩

variable (lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ)

/-- **Closure of the ground context under Hyper at every individual**, for
every encoding of the body instances. -/
def HypClosed (O : List (OClauseE F Con Rol)) (S : Finset (GEC F Con Rol Ind)) : Prop :=
  ∀ o, ∀ oc ∈ O, ∀ (σ : ℕ → GT F Ind) (prem : OA F Con Rol → GEC F Con Rol Ind)
    (pick : OA F Con Rol → MA (GT F Ind) (GP Con Rol Ind)),
    (∀ a ∈ oc.body, pick a ∈ encS (instG o σ a) ∧ prem a ∈ S ∧
      StrictMaxR (EqPred.rk lr) (prem a) (pick a)) →
    EqPred.Subsumed (hypRes tr o σ oc prem pick) S

variable {tr lr}

theorem val_eqA (s t : GT F Ind) : EqPred.val nf J (eqA tr s t) ↔ nf s = nf t := by
  unfold eqA EqFlat.ori
  split_ifs
  · rfl
  · exact eq_comm

theorem gaok_instG (o : Ind) (σ : ℕ → GT F Ind) (a : OA F Con Rol) : GAOK (instG o σ a) := by
  cases a with
  | cx B => trivial
  | cn B t => cases t <;> trivial
  | out R t => cases t <;> trivial
  | inn R t =>
    cases t with
    | z j =>
      show GAOK (.r R (σ j) (.i o))
      cases σ j <;> trivial
    | f k => trivial

section Hyper

variable (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o)

theorem evalO_gI (o : Ind) (e : ℕ → NF nf) (t : OT F) :
    evalO (gI J hid) (gind hfix o) e t = evG (gI J hid) (gind hfix) (instTG o (fun j => (e j).1) t) := by
  apply Subtype.ext
  rw [evG_gI hid hfix]
  cases t with
  | z j => exact (e j).2.symm
  | f k => rfl

theorem holdsO_iff_instG (o : Ind) (e : ℕ → NF nf) (a : OA F Con Rol) :
    holdsO (gI J hid) (gind hfix o) e a ↔
      holdsG (gI J hid) (gind hfix) (instG o (fun j => (e j).1) a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Iff.rfl
  · show (gI J hid).conc B (evalO (gI J hid) (gind hfix o) e t) ↔ _
    rw [evalO_gI hid hfix]
    cases t <;> exact Iff.rfl
  · show (gI J hid).role R (gind hfix o) (evalO (gI J hid) (gind hfix o) e t) ↔ _
    rw [evalO_gI hid hfix]
    cases t <;> exact Iff.rfl
  · show (gI J hid).role R (evalO (gI J hid) (gind hfix o) e t) (gind hfix o) ↔ _
    rw [evalO_gI hid hfix]
    cases t <;> exact Iff.rfl

/-- A true body atom (no Skolem term) has a true encoding over a normal form. -/
theorem body_enc (o : Ind) (e : ℕ → NF nf) (a : OA F Con Rol) (hf : a.hasF = false)
    (h : holdsO (gI J hid) (gind hfix o) e a) :
    ∃ q u, MA.p q u ∈ encS (instG o (fun j => (e j).1) a) ∧ nf u = u ∧ J q u := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact ⟨.c B, .i o, by simp [instG, encS], hfix o, h⟩
  · rcases t with j | k
    · exact ⟨.c B, (e j).1, by simp [instG, encS], (e j).2, h⟩
    · simp [OA.hasF, OA.term?] at hf
  · rcases t with j | k
    · rcases h with ⟨o', ho', hJ⟩ | ⟨o', ho', hJ⟩
      · cases ho'
        refine ⟨.out R o, (e j).1, ?_, (e j).2, hJ⟩
        show _ ∈ encS (.r R (.i o) (e j).1)
        rcases (e j).1 with o'' | ⟨k, o''⟩ <;> simp [encS]
      · have ho'' : (e j).1 = .i o' := ho'
        refine ⟨.inn R o', .i o, ?_, hfix o, hJ⟩
        show _ ∈ encS (.r R (.i o) (e j).1)
        rw [ho'']; simp [encS]
    · simp [OA.hasF, OA.term?] at hf
  · rcases t with j | k
    · rcases h with ⟨o', ho', hJ⟩ | ⟨o', ho', hJ⟩
      · have ho'' : (e j).1 = .i o' := ho'
        refine ⟨.out R o', .i o, ?_, hfix o, hJ⟩
        show _ ∈ encS (.r R (e j).1 (.i o))
        rw [ho'']; simp [encS]
      · cases ho'
        refine ⟨.inn R o, (e j).1, ?_, (e j).2, hJ⟩
        show _ ∈ encS (.r R (e j).1 (.i o))
        rcases (e j).1 with o'' | ⟨k, o''⟩ <;> simp [encS]
    · simp [OA.hasF, OA.term?] at hf

/-- **Step 2: every ontology clause holds at every individual element** of
the model of the ground context, when the ground clauses are closed under
Hyper at the individuals (`HypClosed`) and the bodies have no Skolem term. -/
theorem geq_hyper {S : Finset (GEC F Con Rol Ind)} {O : List (OClauseE F Con Rol)}
    (hsat : ∀ c ∈ S, c.sat (EqPred.val nf J))
    (hsupp : ∀ q u, nf u = u → J q u → EqPred.Supp lr S nf J q u)
    (hhyp : HypClosed tr lr O S) (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false)
    (o : Ind) (oc : OClauseE F Con Rol) (hoc : oc ∈ O) (e : ℕ → NF nf)
    (hbody : ∀ a ∈ oc.body, holdsO (gI J hid) (gind hfix o) e a) :
    (∃ a ∈ oc.head, holdsO (gI J hid) (gind hfix o) e a) ∨
      (∃ q ∈ oc.heq, evalO (gI J hid) (gind hfix o) e q.1 = evalO (gI J hid) (gind hfix o) e q.2) ∨
      (∃ q ∈ oc.hne, evalO (gI J hid) (gind hfix o) e q.1 ≠ evalO (gI J hid) (gind hfix o) e q.2) := by
  classical
  set σ : ℕ → GT F Ind := fun j => (e j).1
  have hval : ∀ t t', evalO (gI J hid) (gind hfix o) e t = evalO (gI J hid) (gind hfix o) e t' ↔
      nf (instTG o σ t) = nf (instTG o σ t') := by
    intro t t'
    rw [evalO_gI hid hfix, evalO_gI hid hfix, Subtype.ext_iff, evG_gI hid hfix, evG_gI hid hfix]
  by_cases hne : ∃ q ∈ oc.hne, evalO (gI J hid) (gind hfix o) e q.1 ≠ evalO (gI J hid) (gind hfix o) e q.2
  · exact Or.inr (Or.inr hne)
  push Not at hne
  -- a productive premise for every body atom
  have hpre : ∀ a ∈ oc.body, ∃ m c, m ∈ encS (instG o σ a) ∧ c ∈ S ∧
      StrictMaxR (EqPred.rk lr) c m ∧ (∀ b ∈ c.neg, EqPred.val nf J b) ∧
      ∀ b ∈ c.pos, b ≠ m → ¬ EqPred.val nf J b := by
    intro a ha
    obtain ⟨q, u, hm, hu, hJ⟩ := body_enc hid hfix o e a (hbf oc hoc a ha) (hbody a ha)
    obtain ⟨c, hc, hsm, hn, hp⟩ := hsupp q u hu hJ
    exact ⟨_, c, hm, hc, hsm, hn, hp⟩
  haveI : Nonempty (GEC F Con Rol Ind) := ⟨PClause.bot⟩
  haveI : Nonempty (MA (GT F Ind) (GP Con Rol Ind)) := ⟨.e (.i o) (.i o)⟩
  choose! pick prem hpk hpS hpM hpN hpP using hpre
  obtain ⟨d, hd, hdn, hdp⟩ := hhyp o oc hoc σ prem pick
    (fun a ha => ⟨hpk a ha, hpS a ha, hpM a ha⟩)
  obtain ⟨x, hx, hxt⟩ := hsat d hd (by
    intro b hb
    rcases Finset.mem_union.1 (hdn hb) with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
      exact hpN a (List.mem_toFinset.1 ha) b hba
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      rw [val_eqA]; exact (hval q.1 q.2).1 (hne q hq))
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_erase] at hxa
      exact absurd hxt (hpP a (List.mem_toFinset.1 ha) x hxa.2 hxa.1)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact Or.inl ⟨a, ha, (holdsO_iff_instG hid hfix o e a).2
        (holdsG_of_val hid hfix _ (gaok_instG o σ a) hxt)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact Or.inr (Or.inl ⟨q, hq, (hval q.1 q.2).2 ((val_eqA _ _).1 hxt)⟩)

end Hyper

end ContextCalculus.CBAlg.GroundEq
