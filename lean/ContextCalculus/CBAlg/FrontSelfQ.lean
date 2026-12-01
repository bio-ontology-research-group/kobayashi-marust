import ContextCalculus.CBAlg.FrontSelfE

/-!
# Number restrictions on roles with loops: the merge role

`FrontSelfE` eliminates the loop atom `R(x, x)` from clauses with equality
only when no counted role has loops (`LoopOK`): an equation variable sent
to `x` gives an equation `x ≈ z` between the centre and a neighbour, which
the equality model construction (`EqGlobal`, `ShapeE.eqF`) does not admit.
Probe `s30_probes/l8` shows that dropping those instances loses answers.

This file removes the condition.  The equation `x ≈ z` of an instance is
written as a role atom `E(x, z)` of a fresh **merge role** `E` (`none` in
`Option Rol`), and the clause set gets the congruence clauses of `E`:

* `E(x,z) ∧ B(z) → B(x)` for every concept `B` over a term,
* `E(x,z) ∧ R(x,z) → R_self(x)` and `E(x,z) ∧ R(z,x) → R_self(x)` for every
  role `R` (`R_self` is the loop symbol `.inr R` of `FrontSelf`),
* `E(x,z₁) ∧ E(x,z₂) → z₁ ≈ z₂` and `E(x,z) → E(z,x)`.

The resulting set `elimQ O` has no loop atom and no equation with `x`, so
it lies in the fragment of the equality theorems.

* From a model of `O`, the merge role read as identity gives a model of
  `elimQ O` (`selfQ_modelE`).
* From a model `J` of `elimQ O` whose Skolem functions have no fixed point,
  the model `red J` treats every `E`-neighbour of an element as the element
  itself: role edges into `E`-neighbours are dropped, the loop of `R` is
  read off `R_self`, and a Skolem successor that is an `E`-neighbour is the
  element itself (`red_smodelE`).  The two-copy model `twoC` removes fixed
  points of the Skolem functions from any model of a guarded clause set
  (`twoC_modelE`).
* **`elimQ_entailsE_iff`**, **`elimQ_unsatE_iff`**,
  **`elimQ_consistentE_iff`**: the answers of `O` and `elimQ O` coincide,
  for every guarded `O` whose head inequations are between Skolem terms
  (KM's `≥ n R.C` clauses); no loop-role condition.
* **`km_selfQ_entails_iff`** (and `unsat`, `consistent`): one run of the
  engine instance with equality on `elimQ O` gives the answers of `O`.
-/

namespace ContextCalculus.CBAlg.FrontSelfQ

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal FrontSelf FrontSelfE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F Con Rol : Type}

local notation "QA" => OA F (Con ⊕ Rol) (Option Rol)
local notation "QC" => OClauseE F (Con ⊕ Rol) (Option Rol)

/-! ## The translation -/

/-- The atom after `z_j ↦ x` for `j ∈ T`, roles of the source under `some`. -/
def tQ (T : List ℕ) : SAt F Con Rol → OA F (Con ⊕ Rol) (Option Rol)
  | .self R => .cx (.inr R)
  | .o (.cx B) => .cx (.inl B)
  | .o (.cn B (.z j)) => if j ∈ T then .cx (.inl B) else .cn (.inl B) (.z j)
  | .o (.cn B (.f i)) => .cn (.inl B) (.f i)
  | .o (.out R (.z j)) => if j ∈ T then .cx (.inr R) else .out (some R) (.z j)
  | .o (.out R (.f i)) => .out (some R) (.f i)
  | .o (.inn R (.z j)) => if j ∈ T then .cx (.inr R) else .inn (some R) (.z j)
  | .o (.inn R (.f i)) => .inn (some R) (.f i)

/-- The term is a variable sent to `x`. -/
def xT (T : List ℕ) : OT F → Bool
  | .z j => decide (j ∈ T)
  | .f _ => false

/-- The merge atom of an equation with exactly one side sent to `x`. -/
def eqX (T : List ℕ) (q : OT F × OT F) : Option (OA F (Con ⊕ Rol) (Option Rol)) :=
  if xT T q.1 = true ∧ xT T q.2 = false then some (.out none q.2)
  else if xT T q.2 = true ∧ xT T q.1 = false then some (.out none q.1) else none

/-- The equations with no side sent to `x`. -/
def keepQ (T : List ℕ) (q : OT F × OT F) : Bool := !xT T q.1 && !xT T q.2

def instQ (T : List ℕ) (oc : SClauseE F Con Rol) : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨oc.body.map (tQ T), oc.head.map (tQ T) ++ oc.heq.filterMap (eqX T),
    oc.heq.filter (keepQ T), oc.hne⟩

/-- Some equation has both sides sent to `x` (the instance is a tautology). -/
def trivT (T : List ℕ) (oc : SClauseE F Con Rol) : Bool :=
  oc.heq.any (fun q => xT T q.1 && xT T q.2)

/-! ## Congruence clauses of the merge role -/

def congC (B : Con) : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨[.out none (.z 0), .cn (.inl B) (.z 0)], [.cx (.inl B)], [], []⟩
def congO (R : Rol) : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨[.out none (.z 0), .out (some R) (.z 0)], [.cx (.inr R)], [], []⟩
def congI (R : Rol) : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨[.out none (.z 0), .inn (some R) (.z 0)], [.cx (.inr R)], [], []⟩
def congF : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨[.out none (.z 0), .out none (.z 1)], [], [(.z 0, .z 1)], []⟩
def congS : OClauseE F (Con ⊕ Rol) (Option Rol) :=
  ⟨[.out none (.z 0)], [.inn none (.z 0)], [], []⟩

def congA : SAt F Con Rol → List (OClauseE F (Con ⊕ Rol) (Option Rol))
  | .o (.cn B _) => [congC B]
  | .o (.out R _) => [congO R, congI R]
  | .o (.inn R _) => [congO R, congI R]
  | _ => []

/-- **The loop-free, `x`-equation-free clause set.** -/
def elimQ (O : List (SClauseE F Con Rol)) : List (OClauseE F (Con ⊕ Rol) (Option Rol)) :=
  O.flatMap (fun oc => ((svarsE oc).sublists.filter (fun T => !trivT T oc)).map (fun T => instQ T oc)) ++
    (O.flatMap (fun oc => (oc.body ++ oc.head).flatMap congA) ++ [congF, congS])

/-- Head inequations between Skolem terms only (KM's `≥ n R.C`). -/
def OT.IsF : OT F → Prop
  | .f _ => True
  | .z _ => False

def HneF (oc : SClauseE F Con Rol) : Prop := ∀ q ∈ oc.hne, OT.IsF q.1 ∧ OT.IsF q.2

theorem mem_inst {O : List (SClauseE F Con Rol)} {oc : SClauseE F Con Rol} (hoc : oc ∈ O)
    {T : List ℕ} (hT : T.Sublist (svarsE oc)) (htr : trivT T oc = false) : instQ T oc ∈ elimQ O :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2
    ⟨T, List.mem_filter.2 ⟨List.mem_sublists.2 hT, by simp [htr]⟩, rfl⟩⟩)

theorem mem_cong {O : List (SClauseE F Con Rol)} {oc : SClauseE F Con Rol} (hoc : oc ∈ O)
    {a : SAt F Con Rol} (ha : a ∈ oc.body ++ oc.head) {c : QC} (hc : c ∈ congA a) : c ∈ elimQ O :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨oc, hoc, List.mem_flatMap.2 ⟨a, ha, hc⟩⟩))

theorem mem_congF {O : List (SClauseE F Con Rol)} : (congF : QC) ∈ elimQ O :=
  List.mem_append_right _ (List.mem_append_right _ (by simp))

theorem mem_congS {O : List (SClauseE F Con Rol)} : (congS : QC) ∈ elimQ O :=
  List.mem_append_right _ (List.mem_append_right _ (by simp))

/-! ## From a model with loops to a model of `elimQ` -/

section Fwd

variable {D : Type}

/-- The loop symbol denotes the loops, the merge role is identity. -/
def selfQ (I : Interp F Con Rol D) : Interp F (Con ⊕ Rol) (Option Rol) D :=
  ⟨Sum.elim I.conc (fun R d => I.role R d d),
    fun r d w => Option.elim r (d = w) (fun R => I.role R d w), I.fn⟩

theorem holds_selfQ (I : Interp F Con Rol D) (T : List ℕ) (d : D) (e : ℕ → D)
    (a : SAt F Con Rol) :
    holdsO (selfQ I) d e (tQ T a) ↔ holdsS I d (fun j => if j ∈ T then d else e j) a := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
    simp only [tQ, holdsS, holdsO, evalO] <;> (try split_ifs) <;> simp_all [selfQ]

theorem evalO_selfQ (I : Interp F Con Rol D) (T : List ℕ) (d : D) (e : ℕ → D) (t : OT F) :
    evalO I d (fun j => if j ∈ T then d else e j) t =
      if xT T t = true then d else evalO (selfQ I) d e t := by
  cases t <;> simp [evalO, xT, selfQ]

theorem selfQ_modelE {I : Interp F Con Rol D} {O : List (SClauseE F Con Rol)}
    (hI : SModelE I O) (hF : ∀ oc ∈ O, HneF oc) : ModelE (selfQ I) (elimQ O) := by
  classical
  intro oc' hoc' d e hb
  rcases List.mem_append.1 hoc' with h | h
  · obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 h
    obtain ⟨T, hTs, rfl⟩ := List.mem_map.1 hT
    have htr : trivT T oc = false := by simpa using (List.mem_filter.1 hTs).2
    set e' : ℕ → D := fun j => if j ∈ T then d else e j
    rcases hI oc hoc d e' (fun a ha =>
        (holds_selfQ I T d e a).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with
      ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
    · exact Or.inl ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩),
        (holds_selfQ I T d e a).2 hh⟩
    · have hnt : ¬ (xT T q.1 = true ∧ xT T q.2 = true) := by
        intro ⟨h1, h2⟩
        have : trivT T oc = true := List.any_eq_true.2 ⟨q, hq, by simp [h1, h2]⟩
        rw [htr] at this; cases this
      rw [evalO_selfQ, evalO_selfQ] at hh
      by_cases h1 : xT T q.1 = true
      · have h2 : xT T q.2 = false := by simpa [h1] using hnt
        rw [if_pos h1, if_neg (by simp [h2])] at hh
        refine Or.inl ⟨.out none q.2, List.mem_append_right _ (List.mem_filterMap.2 ⟨q, hq, ?_⟩), ?_⟩
        · simp [eqX, h1, h2]
        · simpa [holdsO, selfQ] using hh
      · have h1' : xT T q.1 = false := by simpa using h1
        by_cases h2 : xT T q.2 = true
        · rw [if_neg h1, if_pos h2] at hh
          refine Or.inl ⟨.out none q.1, List.mem_append_right _
            (List.mem_filterMap.2 ⟨q, hq, ?_⟩), ?_⟩
          · simp [eqX, h1', h2]
          · simpa [holdsO, selfQ] using hh.symm
        · rw [if_neg h1, if_neg h2] at hh
          have h2' : xT T q.2 = false := by simpa using h2
          exact Or.inr (Or.inl ⟨q, List.mem_filter.2 ⟨hq, by simp [keepQ, h1', h2']⟩, hh⟩)
    · obtain ⟨h1, h2⟩ := hF oc hoc q hq
      refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
      rcases hq1 : q.1 with j | i
      · rw [hq1] at h1; cases h1
      rcases hq2 : q.2 with k | l
      · rw [hq2] at h2; cases h2
      rw [hq1, hq2] at hh
      simpa [evalO, selfQ] using hh
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨oc, -, hc⟩ := List.mem_flatMap.1 h
      obtain ⟨a, -, hca⟩ := List.mem_flatMap.1 hc
      rcases a with (B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩) | R <;> simp only [congA] at hca <;>
        simp at hca <;> (try rcases hca with rfl | rfl) <;>
        first
          | (have h1 : d = e 0 := hb (.out none (.z 0)) (by simp [congC])
             have h2 : I.conc B (e 0) := hb (.cn (.inl B) (.z 0)) (by simp [congC])
             exact Or.inl ⟨_, List.mem_singleton_self _, by rw [← h1] at h2; exact h2⟩)
          | (have h1 : d = e 0 := hb (.out none (.z 0)) (by simp [congO])
             have h2 : I.role R d (e 0) := hb (.out (some R) (.z 0)) (by simp [congO])
             exact Or.inl ⟨_, List.mem_singleton_self _, by rw [← h1] at h2; exact h2⟩)
          | (have h1 : d = e 0 := hb (.out none (.z 0)) (by simp [congI])
             have h2 : I.role R (e 0) d := hb (.inn (some R) (.z 0)) (by simp [congI])
             exact Or.inl ⟨_, List.mem_singleton_self _, by rw [← h1] at h2; exact h2⟩)
    · simp at h
      rcases h with rfl | rfl
      · have h1 : d = e 0 := hb (.out none (.z 0)) (by simp [congF])
        have h2 : d = e 1 := hb (.out none (.z 1)) (by simp [congF])
        exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, by
          change e 0 = e 1; rw [← h1, ← h2]⟩)
      · have h1 : d = e 0 := hb (.out none (.z 0)) (by simp [congS])
        exact Or.inl ⟨_, List.mem_singleton_self _, by change e 0 = d; exact h1.symm⟩

end Fwd

/-! ## Removing fixed points of Skolem functions: two copies -/

section Two

variable {F Con Rol D : Type}

open Classical in
/-- `q` is in the copy adjacent to `p`. -/
def Adj (p q : D × Bool) : Prop := q.2 = if q.1 = p.1 then !p.2 else p.2

theorem adj_symm {p q : D × Bool} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  by_cases hq : q.1 = p.1
  · rw [if_pos hq] at h; rw [if_pos hq.symm, h]; simp
  · rw [if_neg hq] at h; rw [if_neg (Ne.symm hq), h]

theorem adj_ext {p q r : D × Bool} (hq : Adj p q) (hr : Adj p r) : q = r ↔ q.1 = r.1 := by
  constructor
  · rintro rfl; rfl
  · intro h
    refine Prod.ext h ?_
    unfold Adj at hq hr
    rw [hq, hr, h]

theorem adj_ne {p q : D × Bool} (h : Adj p q) : q ≠ p := by
  rintro rfl
  unfold Adj at h
  rw [if_pos rfl] at h
  cases hq : q.2 <;> simp [hq] at h

open Classical in
noncomputable def twoC (I : Interp F Con Rol D) : Interp F Con Rol (D × Bool) :=
  ⟨fun B p => I.conc B p.1,
    fun R p q => I.role R p.1 q.1 ∧ Adj p q,
    fun i p => (I.fn i p.1, if I.fn i p.1 = p.1 then !p.2 else p.2)⟩

theorem adj_fn (I : Interp F Con Rol D) (i : F) (p : D × Bool) : Adj p ((twoC I).fn i p) := by
  simp [Adj, twoC]

theorem twoC_fn_ne (I : Interp F Con Rol D) (i : F) (p : D × Bool) : (twoC I).fn i p ≠ p :=
  adj_ne (adj_fn I i p)

/-- The term is adjacent: a variable whose value is adjacent, or a Skolem term. -/
theorem holds_twoC (I : Interp F Con Rol D) (p : D × Bool) (e : ℕ → D × Bool) (a : OA F Con Rol)
    (ha : ∀ j, a.term? = some (.z j) → Adj p (e j)) :
    holdsO (twoC I) p e a ↔ holdsO I p.1 (fun j => (e j).1) a := by
  rcases a with B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩
  · rfl
  · rfl
  · rfl
  · have := ha j rfl
    simp [holdsO, evalO, twoC, this]
  · have := adj_fn I i p
    simp only [holdsO, evalO]
    exact ⟨fun h => h.1, fun h => ⟨h, this⟩⟩
  · have := adj_symm (ha j rfl)
    simp [holdsO, evalO, twoC, this]
  · have := adj_symm (adj_fn I i p)
    simp only [holdsO, evalO]
    exact ⟨fun h => h.1, fun h => ⟨h, this⟩⟩

theorem guard_adj {I : Interp F Con Rol D} {p : D × Bool} {e : ℕ → D × Bool} {g : OA F Con Rol}
    {j : ℕ} (hg : g.guards j) (hh : holdsO (twoC I) p e g) : Adj p (e j) := by
  rcases g with B | ⟨B, t⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩ <;> simp only [OA.guards] at hg
  · subst hg; exact hh.2
  · subst hg; exact adj_symm hh.2

/-- **Two copies keep every guarded clause set with equality.** -/
theorem twoC_modelE {I : Interp F Con Rol D} {L : List (OClauseE F Con Rol)}
    (hg : ∀ oc ∈ L, GuardedE oc) (hI : ModelE I L) : ModelE (twoC I) L := by
  intro oc hoc p e hb
  obtain ⟨_, hg2, hg3⟩ := hg oc hoc
  have hadj : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → Adj p (e j) := by
    intro a ha j hj
    obtain ⟨g, hgm, hgj⟩ := hg2 a ha j hj
    exact guard_adj hgj (hb g hgm)
  have hev : ∀ q ∈ oc.heq ++ oc.hne, ∀ t ∈ [q.1, q.2],
      Adj p (evalO (twoC I) p e t) ∧ (evalO (twoC I) p e t).1 = evalO I p.1 (fun j => (e j).1) t := by
    intro q hq t ht
    rcases t with j | i
    · have hj : q.1 = .z j ∨ q.2 = .z j := by simp at ht; rcases ht with h | h <;> simp [h]
      obtain ⟨g, hgm, hgj⟩ := hg3 q hq j hj
      exact ⟨guard_adj hgj (hb g hgm), rfl⟩
    · exact ⟨adj_fn I i p, rfl⟩
  rcases hI oc hoc p.1 (fun j => (e j).1) (fun a ha =>
      (holds_twoC I p e a (hadj a (List.mem_append_left _ ha))).1 (hb a ha)) with
    ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · exact Or.inl ⟨a, ha, (holds_twoC I p e a (hadj a (List.mem_append_right _ ha))).2 hh⟩
  · have h1 := hev q (List.mem_append_left _ hq) q.1 (by simp)
    have h2 := hev q (List.mem_append_left _ hq) q.2 (by simp)
    exact Or.inr (Or.inl ⟨q, hq, (adj_ext h1.1 h2.1).2 (by rw [h1.2, h2.2]; exact hh)⟩)
  · have h1 := hev q (List.mem_append_right _ hq) q.1 (by simp)
    have h2 := hev q (List.mem_append_right _ hq) q.2 (by simp)
    exact Or.inr (Or.inr ⟨q, hq, fun h => hh (by rw [← h1.2, ← h2.2, h])⟩)

end Two

/-! ## From a model of `elimQ` to a model with loops: merging -/

section Bwd

variable {D : Type}

open Classical

open Classical in
/-- Every `E`-neighbour of an element is the element itself. -/
noncomputable def red (J : Interp F (Con ⊕ Rol) (Option Rol) D) : Interp F Con Rol D :=
  ⟨fun B d => J.conc (.inl B) d,
    fun R d w => (d = w ∧ J.conc (.inr R) d) ∨ (d ≠ w ∧ J.role (some R) d w ∧ ¬ J.role none d w),
    fun i d => if J.role none d (J.fn i d) then d else J.fn i d⟩

variable {J : Interp F (Con ⊕ Rol) (Option Rol) D}

theorem red_fn (i : F) (d : D) :
    (red J).fn i d = if J.role none d (J.fn i d) then d else J.fn i d := rfl

/-- Body direction (no Skolem terms in bodies). -/
theorem holds_red_body (T : List ℕ) (d : D) (e : ℕ → D) (a : SAt F Con Rol)
    (hF : a.hasF = false) (hTa : ∀ j, a.var? = some j → (j ∈ T ↔ e j = d))
    (hh : holdsS (red J) d e a) : holdsO J d e (tQ T a) := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · exact hh
  · have h := hTa j rfl
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO]; simpa [holdsS, holdsO, evalO, red, hj] using hh
    · simp only [tQ, if_neg (fun h' => hj (h.1 h'))]; exact hh
  · simp [SAt.hasF, OA.hasF, OA.term?] at hF
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, red] at hh
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO]
      rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd hj.symm h1
    · simp only [tQ, if_neg (fun h' => hj (h.1 h')), holdsO, evalO]
      rcases hh with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · exact absurd h1.symm hj
      · exact h2
  · simp [SAt.hasF, OA.hasF, OA.term?] at hF
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, red] at hh
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO]
      rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [hj] at h2; exact h2
      · exact absurd hj h1
    · simp only [tQ, if_neg (fun h' => hj (h.1 h')), holdsO, evalO]
      rcases hh with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · exact absurd h1 hj
      · exact h2
  · simp [SAt.hasF, OA.hasF, OA.term?] at hF
  · simp only [holdsS, red] at hh
    simp only [tQ, holdsO]
    rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd rfl h1

/-- Head direction, using the congruence clauses of the atom's symbols. -/
theorem holds_red_head (T : List ℕ) (d : D) (e : ℕ → D) (a : SAt F Con Rol)
    (hlf : ∀ i d, J.fn i d ≠ d)
    (hsym : ∀ d w, J.role none d w → J.role none w d)
    (hTa : ∀ j, a.var? = some j → (j ∈ T ↔ e j = d))
    (hN : ∀ j, a.var? = some j → j ∉ T → ¬ J.role none d (e j))
    (hC : ∀ B t, a = .o (.cn B t) → ∀ d w, J.role none d w → J.conc (.inl B) w → J.conc (.inl B) d)
    (hO : ∀ R, (∃ t, a = .o (.out R t) ∨ a = .o (.inn R t)) →
      (∀ d w, J.role none d w → J.role (some R) d w → J.conc (.inr R) d) ∧
      (∀ d w, J.role none d w → J.role (some R) w d → J.conc (.inr R) d))
    (hh : holdsO J d e (tQ T a)) : holdsS (red J) d e a := by
  classical
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · exact hh
  · have h := hTa j rfl
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO] at hh
      simpa [holdsS, holdsO, evalO, red, hj] using hh
    · simp only [tQ, if_neg (fun h' => hj (h.1 h'))] at hh; exact hh
  · simp only [tQ, holdsO, evalO] at hh
    simp only [holdsS, holdsO, evalO, red_fn]
    split_ifs with hE
    · exact hC B _ rfl d _ hE hh
    · exact hh
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, red]
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO] at hh
      exact Or.inl ⟨hj.symm, hh⟩
    · have hjT : j ∉ T := fun h' => hj (h.1 h')
      simp only [tQ, if_neg hjT, holdsO, evalO] at hh
      exact Or.inr ⟨fun h' => hj h'.symm, hh, hN j rfl hjT⟩
  · simp only [tQ, holdsO, evalO] at hh
    simp only [holdsS, holdsO, evalO, red_fn]
    split_ifs with hE
    · exact Or.inl ⟨rfl, (hO R ⟨_, Or.inl rfl⟩).1 d _ hE hh⟩
    · exact Or.inr ⟨fun h' => hlf i d h'.symm, hh, hE⟩
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, red]
    by_cases hj : e j = d
    · simp only [tQ, if_pos (h.2 hj), holdsO] at hh
      exact Or.inl ⟨hj, by rw [hj]; exact hh⟩
    · have hjT : j ∉ T := fun h' => hj (h.1 h')
      simp only [tQ, if_neg hjT, holdsO, evalO] at hh
      exact Or.inr ⟨hj, hh, fun hE => hN j rfl hjT (hsym _ _ hE)⟩
  · simp only [tQ, holdsO, evalO] at hh
    simp only [holdsS, holdsO, evalO, red_fn]
    split_ifs with hE
    · exact Or.inl ⟨rfl, (hO R ⟨_, Or.inr rfl⟩).2 d _ hE hh⟩
    · exact Or.inr ⟨hlf i d, hh, fun h' => hE (hsym _ _ h')⟩
  · simp only [tQ, holdsO] at hh
    exact Or.inl ⟨rfl, hh⟩

theorem cong_facts {L : List QC} (hJ : ModelE J L) :
    ((congS : QC) ∈ L → ∀ d w, J.role none d w → J.role none w d) ∧
    ((congF : QC) ∈ L → ∀ d w₁ w₂, J.role none d w₁ → J.role none d w₂ → w₁ = w₂) ∧
    (∀ B, (congC B : QC) ∈ L → ∀ d w, J.role none d w → J.conc (.inl B) w → J.conc (.inl B) d) ∧
    (∀ R, (congO R : QC) ∈ L → ∀ d w, J.role none d w → J.role (some R) d w → J.conc (.inr R) d) ∧
    (∀ R, (congI R : QC) ∈ L → ∀ d w, J.role none d w → J.role (some R) w d → J.conc (.inr R) d) := by
  refine ⟨fun hm d w h1 => ?_, fun hm d w₁ w₂ h1 h2 => ?_, fun B hm d w h1 h2 => ?_,
    fun R hm d w h1 h2 => ?_, fun R hm d w h1 h2 => ?_⟩
  · have := hJ _ hm d (fun _ => w) (by simp [congS, holdsO, evalO, h1])
    simpa [congS, holdsO, evalO] using this
  · have := hJ _ hm d (fun j => if j = 0 then w₁ else w₂) (by simp [congF, holdsO, evalO, h1, h2])
    simpa [congF, holdsO, evalO] using this
  · have := hJ _ hm d (fun _ => w) (by simp [congC, holdsO, evalO, h1, h2])
    simpa [congC, holdsO, evalO] using this
  · have := hJ _ hm d (fun _ => w) (by simp [congO, holdsO, evalO, h1, h2])
    simpa [congO, holdsO, evalO] using this
  · have := hJ _ hm d (fun _ => w) (by simp [congI, holdsO, evalO, h1, h2])
    simpa [congI, holdsO, evalO] using this

theorem guards_var {g : SAt F Con Rol} {j : ℕ} (h : g.guards j) : g.var? = some j := by
  rcases g with (B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩) | S <;>
    simp_all [SAt.guards, OA.guards, SAt.var?, OA.term?]

/-- **The merged model is a model of the clause set with loops.** -/
theorem red_smodelE {O : List (SClauseE F Con Rol)} (hJ : ModelE J (elimQ O))
    (hlf : ∀ i d, J.fn i d ≠ d) (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc) :
    SModelE (red J) O := by
  classical
  obtain ⟨hS, hFn, hC, hO, hI⟩ := cong_facts hJ
  have hsym := hS mem_congS
  have hfun := hFn mem_congF
  intro oc hoc d e hb
  obtain ⟨hg1, hg2, hg3⟩ := hg oc hoc
  set T := (svarsE oc).filter (fun j => decide (e j = d))
  have hTa : ∀ j ∈ svarsE oc, (j ∈ T ↔ e j = d) := by
    intro j hj; simp [T, List.mem_filter, hj]
  -- a variable outside `T` is not an `E`-neighbour
  have hN : ∀ j ∈ svarsE oc, j ∉ T → ¬ J.role none d (e j) := by
    intro j hj hjT hE
    have hne : e j ≠ d := fun h => hjT ((hTa j hj).2 h)
    obtain ⟨g, hgm, hgj⟩ : ∃ g ∈ oc.body, g.guards j := by
      obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 hj
      exact hg2 a ha j hav
    have hh := hb g hgm
    rcases g with (B | ⟨B, t⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
      simp only [SAt.guards, OA.guards] at hgj
    · subst hgj
      simp only [holdsS, holdsO, evalO, red] at hh
      rcases hh with ⟨h1, -⟩ | ⟨-, -, h3⟩
      · exact hne h1.symm
      · exact h3 hE
    · subst hgj
      simp only [holdsS, holdsO, evalO, red] at hh
      rcases hh with ⟨h1, -⟩ | ⟨-, -, h3⟩
      · exact hne h1
      · exact h3 (hsym _ _ hE)
  have hvar : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → j ∈ svarsE oc :=
    fun a ha j hj => var_memE ha j hj
  have heqv : ∀ q ∈ oc.heq ++ oc.hne, ∀ j, (q.1 = .z j ∨ q.2 = .z j) → j ∈ svarsE oc := by
    intro q hq j hj
    obtain ⟨g, hgm, hgj⟩ := hg3 q hq j hj
    exact hvar g (List.mem_append_left _ hgm) j (guards_var hgj)
  -- the red value of a term not sent to `x`
  have hval : ∀ t, xT T t = false → (∀ j, t = .z j → j ∈ svarsE oc) →
      evalO (red J) d e t = if J.role none d (evalO J d e t) then d else evalO J d e t := by
    intro t ht hv
    rcases t with j | i
    · have hjT : j ∉ T := by simpa [xT] using ht
      simp [evalO, hN j (hv j rfl) hjT]
    · rfl
  by_cases htr : trivT T oc = true
  · obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 htr
    simp only [Bool.and_eq_true] at hq'
    refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
    rcases h1 : q.1 with j | i
    · rcases h2 : q.2 with k | l
      · rw [h1] at hq'; rw [h2] at hq'
        simp only [xT, decide_eq_true_eq] at hq'
        have hj := (hTa j (List.mem_filter.1 hq'.1).1).1 hq'.1
        have hk := (hTa k (List.mem_filter.1 hq'.2).1).1 hq'.2
        simp [evalO, hj, hk]
      · rw [h2] at hq'; simp [xT] at hq'
    · rw [h1] at hq'; simp [xT] at hq'
  have htr' : trivT T oc = false := by simpa using htr
  have hmem := mem_inst hoc (T := T) List.filter_sublist htr'
  rcases hJ _ hmem d e (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact holds_red_body T d e a (hg1 a ha)
        (fun j hj => hTa j (hvar a (List.mem_append_left _ ha) j hj)) (hb a ha)) with
    ⟨a', ha', hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · rcases List.mem_append.1 ha' with ha' | ha'
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      have haa := List.mem_append_right oc.body ha
      refine Or.inl ⟨a, ha, holds_red_head T d e a hlf hsym
        (fun j hj => hTa j (hvar a haa j hj)) (fun j hj hjT => hN j (hvar a haa j hj) hjT)
        (fun B t h => ?_) (fun R ⟨t, h⟩ => ?_) hh⟩
      · subst h; exact hC B (mem_cong hoc haa (by simp [congA]))
      · rcases h with h | h <;> subst h <;>
          exact ⟨hO R (mem_cong hoc haa (by simp [congA])), hI R (mem_cong hoc haa (by simp [congA]))⟩
    · obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 ha'
      have hqm : q ∈ oc.heq ++ oc.hne := List.mem_append_left _ hq
      refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
      -- the side sent to `x` has value `d`; the other is an `E`-neighbour
      have hx : ∀ t, xT T t = true → evalO (red J) d e t = d := by
        intro t ht
        rcases t with j | i
        · simp only [xT, decide_eq_true_eq] at ht
          exact (hTa j (List.mem_filter.1 ht).1).1 ht
        · simp [xT] at ht
      have hy : ∀ t, xT T t = false → (∀ j, t = .z j → j ∈ svarsE oc) →
          J.role none d (evalO J d e t) → evalO (red J) d e t = d := by
        intro t ht hv hE
        rw [hval t ht hv, if_pos hE]
      unfold eqX at hqe
      split_ifs at hqe with c1 c2
      · cases hqe
        rw [hx _ c1.1, hy _ c1.2 (fun j h => heqv q hqm j (Or.inr h)) (by simpa [holdsO] using hh)]
      · cases hqe
        rw [hx _ c2.1, hy _ c2.2 (fun j h => heqv q hqm j (Or.inl h)) (by simpa [holdsO] using hh)]
  · obtain ⟨hq, hk⟩ := List.mem_filter.1 hq
    have hqm : q ∈ oc.heq ++ oc.hne := List.mem_append_left _ hq
    simp only [keepQ, Bool.and_eq_true, Bool.not_eq_true'] at hk
    refine Or.inr (Or.inl ⟨q, hq, ?_⟩)
    rw [hval _ hk.1 (fun j h => heqv q hqm j (Or.inl h)),
      hval _ hk.2 (fun j h => heqv q hqm j (Or.inr h)), hh]
  · obtain ⟨h1, h2⟩ := hF oc hoc q hq
    refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
    rcases hq1 : q.1 with j | i
    · rw [hq1] at h1; cases h1
    rcases hq2 : q.2 with k | l
    · rw [hq2] at h2; cases h2
    rw [hq1, hq2] at hh
    simp only [evalO] at hh ⊢
    rw [red_fn, red_fn]
    split_ifs with e1 e2 e2
    · exact fun _ => hh (hfun _ _ _ e1 e2)
    · exact fun h => hlf l d h.symm
    · exact fun h => hlf i d h
    · exact hh

end Bwd

/-! ## Shape conditions -/

theorem tQ_hasF (T : List ℕ) (a : SAt F Con Rol) (h : a.hasF = false) : (tQ T a).hasF = false := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
    simp_all [tQ, SAt.hasF, OA.hasF, OA.term?] <;> split_ifs <;> rfl

theorem tQ_term (T : List ℕ) (a : SAt F Con Rol) (j : ℕ) (h : (tQ T a).term? = some (.z j)) :
    j ∉ T ∧ a.var? = some j := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
    simp only [tQ] at h <;> (try split_ifs at h) <;>
    simp_all [OA.term?, SAt.var?]

theorem tQ_guards (T : List ℕ) (g : SAt F Con Rol) (j : ℕ) (hj : j ∉ T) (h : g.guards j) :
    (tQ T g).guards j := by
  rcases g with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;>
    simp_all [SAt.guards, OA.guards, tQ]

theorem elimQ_guardedE {O : List (SClauseE F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (hF : ∀ oc ∈ O, HneF oc) :
    ∀ oc ∈ elimQ O, GuardedE oc := by
  intro oc' hoc'
  rcases List.mem_append.1 hoc' with h | h
  · obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 h
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
    obtain ⟨h1, h2, h3⟩ := hg oc hoc
    have hguard : ∀ j, j ∉ T → (∃ g ∈ oc.body, g.guards j) →
        ∃ g ∈ (instQ T oc).body, g.guards j := by
      rintro j hjT ⟨g, hg, hgj⟩
      exact ⟨tQ T g, List.mem_map.2 ⟨g, hg, rfl⟩, tQ_guards T g j hjT hgj⟩
    refine ⟨fun a' ha' => ?_, fun a ha j hj => ?_, fun q hq j hj => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact tQ_hasF T a (h1 a ha)
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hjT, hv⟩ := tQ_term T a0 j hj
        exact hguard j hjT (h2 a0 (List.mem_append_left _ ha0) j hv)
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hjT, hv⟩ := tQ_term T a0 j hj
        exact hguard j hjT (h2 a0 (List.mem_append_right _ ha0) j hv)
      obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 ha
      · unfold eqX at hqe
        split_ifs at hqe with c1 c2
        · cases hqe
          simp only [OA.term?, Option.some.injEq] at hj
          have hjT : j ∉ T := by have := c1.2; rw [hj] at this; simpa [xT] using this
          exact hguard j hjT (h3 q (List.mem_append_left _ hq) j (Or.inr hj))
        · cases hqe
          simp only [OA.term?, Option.some.injEq] at hj
          have hjT : j ∉ T := by have := c2.2; rw [hj] at this; simpa [xT] using this
          exact hguard j hjT (h3 q (List.mem_append_left _ hq) j (Or.inl hj))
    · simp only [instQ, List.mem_append, List.mem_filter] at hq
      rcases hq with ⟨hq, hk⟩ | hq
      · simp only [keepQ, Bool.and_eq_true, Bool.not_eq_true'] at hk
        have hjT : j ∉ T := by
          rcases hj with hj | hj
          · have := hk.1; rw [hj] at this; simpa [xT] using this
          · have := hk.2; rw [hj] at this; simpa [xT] using this
        exact hguard j hjT (h3 q (List.mem_append_left _ hq) j hj)
      · -- inequations are between Skolem terms
        obtain ⟨hf1, hf2⟩ := hF oc hoc q hq
        rcases hj with hj | hj
        · rw [hj] at hf1; cases hf1
        · rw [hj] at hf2; cases hf2
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨oc, -, hc⟩ := List.mem_flatMap.1 h
      obtain ⟨a, -, hca⟩ := List.mem_flatMap.1 hc
      rcases a with (B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩) | R <;> simp only [congA] at hca <;>
        simp at hca <;> (try rcases hca with rfl | rfl) <;>
        refine ⟨?_, ?_, ?_⟩ <;>
        simp [congC, congO, congI, OA.hasF, OA.term?, OA.guards]
    · simp at h
      rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        simp [congF, congS, OA.hasF, OA.term?, OA.guards]

theorem tQ_congr {T T' : List ℕ} {a : SAt F Con Rol}
    (h : ∀ j, a.var? = some j → (j ∈ T ↔ j ∈ T')) : tQ T a = tQ T' a := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;> simp only [tQ] <;>
    (try have := h k rfl) <;> simp_all [SAt.var?, OA.term?]

theorem tQ_termF (T : List ℕ) (a : OA F Con Rol) (i : F) (h : a.term? = some (.f i)) :
    (tQ T (.o a)).term? = some (.f i) := by
  rcases a with B | ⟨B, (k | i')⟩ | ⟨R, (k | i')⟩ | ⟨R, (k | i')⟩ <;> simp_all [OA.term?, tQ]

theorem creates_instQ [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    {O : List (SClauseE F Con Rol)} {oc : SClauseE F Con Rol} {T : List ℕ} {t : OT F}
    (h : CreatesS O oc t) : Creates (elimQ O) (instQ T oc) t := by
  classical
  rcases t with j | i
  · trivial
  · obtain ⟨oc', hoc', hsub, he, hn, a, hh, ha⟩ := h
    set T' := (svarsE oc').filter (fun j => decide (j ∈ T))
    have htr : trivT T' oc' = false := by simp [trivT, he]
    refine ⟨instQ T' oc', mem_inst hoc' List.filter_sublist htr, fun b' hb' => ?_, ?_, hn,
      tQ T' (.o a), ?_, tQ_termF T' a i ha⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      refine List.mem_map.2 ⟨b, hsub b hb, tQ_congr fun j hj => ?_⟩
      have hjs := var_memE (List.mem_append_left _ hb) j hj
      simp [T', List.mem_filter, hjs]
    · simp [instQ, he]
    · simp [instQ, hh, he]

theorem elimQ_ineqOK [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    {O : List (SClauseE F Con Rol)} (h : IneqOKS O) : IneqOK (elimQ O) := by
  intro oc' hoc' q hq
  rcases List.mem_append.1 hoc' with h' | h'
  · obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 h'
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
    obtain ⟨h1, h2⟩ := h oc hoc q hq
    exact ⟨creates_instQ h1, creates_instQ h2⟩
  · exfalso
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨oc, -, hc⟩ := List.mem_flatMap.1 h'
      obtain ⟨a, -, hca⟩ := List.mem_flatMap.1 hc
      rcases a with (B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩) | R <;> simp only [congA] at hca <;>
        simp at hca <;> (try rcases hca with rfl | rfl) <;>
        simp_all [congC, congO, congI]
    · simp at h'
      rcases h' with rfl | rfl <;> simp_all [congF, congS]

/-! ## The answers -/

section Answers

variable {O : List (SClauseE F Con Rol)}

theorem red_twoC_modelE (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc) {D : Type}
    {J : Interp F (Con ⊕ Rol) (Option Rol) D} (hJ : ModelE J (elimQ O)) :
    SModelE (red (twoC J)) O :=
  red_smodelE (twoC_modelE (elimQ_guardedE hg hF) hJ) (twoC_fn_ne J) hg hF

/-- **Loops eliminated with equality, no loop-role condition: subsumption.** -/
theorem elimQ_entailsE_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc) (A B : Con) :
    SEntailsE O A B ↔ EntailsE (elimQ O) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (red (twoC J)) (red_twoC_modelE hg hF hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfQ I) (selfQ_modelE hI hF) d hA

theorem elimQ_unsatE_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc) (A : Con) :
    SUnsatE O A ↔ UnsatE (elimQ O) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (red (twoC J)) (red_twoC_modelE hg hF hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfQ I) (selfQ_modelE hI hF) d hA

theorem elimQ_consistentE_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc) :
    SConsistentE O ↔
      ∃ (D : Type) (J : Interp F (Con ⊕ Rol) (Option Rol) D), ModelE J (elimQ O) ∧ Nonempty D := by
  constructor
  · rintro ⟨D, I, hI, hne⟩
    exact ⟨D, selfQ I, selfQ_modelE hI hF, hne⟩
  · rintro ⟨D, J, hJ, ⟨d⟩⟩
    exact ⟨D × Bool, red (twoC J), red_twoC_modelE hg hF hJ, ⟨(d, false)⟩⟩

end Answers

/-! ## One run of the engine instance with equality -/

section EndToEnd

open EqRust EqProc FrontSRIQ

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
variable {O : List (SClauseE F Con Rol)} {SC : Finset (Con ⊕ Rol)}

attribute [local irreducible] saturateE runE

variable {fr : GF (elimQ O) → ℕ} {rid : GR (elimQ O) → ℕ}

/-- **Self with number restrictions on any role, one run, subsumption**: the
run of the engine instance with equality on the clause set with the merge
role reads off exactly the subsumptions of the clause set with loops. -/
theorem km_selfQ_entails_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
    (hineq : IneqOKS O) (hSC : symsCE (elimQ O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) {A B : Con}
    (hA : .inl A ∈ SC) (hB : .inl B ∈ SC) :
    (PClause.bot ∈ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl (some (pull SC (.inl A)))) ∨
      unitG (.p (.c (pull SC (.inl B))) none) ∈
        saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl (some (pull SC (.inl A))))) ↔
      SEntailsE O A B := by
  rw [km_gen_rust_entails_iff (elimQ_guardedE hg hF) (elimQ_ineqOK hineq) hSC hfr hrid hA hB,
    elimQ_entailsE_iff hg hF]

theorem km_selfQ_unsat_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
    (hineq : IneqOKS O) (hSC : symsCE (elimQ O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) {A : Con} (hA : .inl A ∈ SC) :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl (some (pull SC (.inl A)))) ↔
      SUnsatE O A := by
  rw [km_gen_rust_unsat_iff (elimQ_guardedE hg hF) (elimQ_ineqOK hineq) hSC hfr hrid hA,
    elimQ_unsatE_iff hg hF]

theorem km_selfQ_consistent_iff (hg : ∀ oc ∈ O, oc.Guarded) (hF : ∀ oc ∈ O, HneF oc)
    (hineq : IneqOKS O) (hSC : symsCE (elimQ O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) :
    PClause.bot ∉ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl none) ↔
      SConsistentE O := by
  rw [km_gen_rust_consistent_iff (elimQ_guardedE hg hF) (elimQ_ineqOK hineq) hSC hfr hrid,
    elimQ_consistentE_iff hg hF]

end EndToEnd

end ContextCalculus.CBAlg.FrontSelfQ
