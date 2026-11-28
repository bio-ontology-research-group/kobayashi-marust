import ContextCalculus.CBAlg.FrontSelf
import ContextCalculus.CBAlg.FrontSRIQ

/-!
# Self-loop atoms together with equality (number restrictions)

The elimination of `FrontSelf` extended to clauses with head equations and
inequations (`OClauseE`: `≤ n R.C`, `≥ n R.C`, functionality).  The two-copy
model of `FrontSelf` does not keep equations, so the roles are split by a
set `Lr` of **loop roles** (the roles that may have loops: those of the Self
and reflexivity axioms and every role above them):

* an edge of a role outside `Lr` always changes the copy, so all neighbours
  counted under such a role lie in one copy and equations between them are
  equations of first components;
* a role in `Lr` keeps loops, read off the loop symbol.

`LoopOK Lr O` asks that every neighbour variable of a head equation or
inequation, and of a role atom over a role outside `Lr`, is guarded by a body
role atom over a role outside `Lr`, and that loop atoms in heads are over
roles in `Lr`.  This is OWL 2's restriction that Self and number
restrictions are on simple roles with the extra condition that **no counted
role has loops**; a number restriction on a role with loops needs the
`x ≈ z` instances (the paper's `x ≈ y` predecessor trigger), which are not
covered.  No variable of an equation is ever sent to `x` (`elimSE`).

* **`elimSE_entailsE_iff`**, **`elimSE_unsatE_iff`**,
  **`elimSE_consistentE_iff`**: the answers of `O` and `elimSE O` coincide.
* **`elimSE_guardedE`**, **`elimSE_ineqOK`**: the shape conditions of the
  equality procedure are kept.
* **`km_selfE_entails_iff`**, **`km_selfE_unsat_iff`**,
  **`km_selfE_consistent_iff`**: one run of the engine instance with
  equality (`km_gen_rust_*`) on `elimSE O` gives the answers of `O`.
-/

namespace ContextCalculus.CBAlg.FrontSelfE

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal FrontSelf

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

structure SClauseE (F Con Rol : Type) where
  body : List (SAt F Con Rol)
  head : List (SAt F Con Rol)
  heq : List (OT F × OT F)
  hne : List (OT F × OT F)

section Sem

variable {D : Type} (I : Interp F Con Rol D)

def SModelE (O : List (SClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ (d : D) (e : ℕ → D), (∀ a ∈ oc.body, holdsS I d e a) →
    (∃ a ∈ oc.head, holdsS I d e a) ∨ (∃ q ∈ oc.heq, evalO I d e q.1 = evalO I d e q.2) ∨
      (∃ q ∈ oc.hne, evalO I d e q.1 ≠ evalO I d e q.2)

end Sem

def SEntailsE (O : List (SClauseE F Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), SModelE I O → ∀ d, I.conc A d → I.conc B d

def SUnsatE (O : List (SClauseE F Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), SModelE I O → ∀ d, ¬ I.conc A d

def SConsistentE (O : List (SClauseE F Con Rol)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D), SModelE I O ∧ Nonempty D

/-! ## The elimination -/

def tvar : OT F → Option ℕ
  | .z j => some j
  | .f _ => none

/-- Variables of the equations and inequations. -/
def eqVars (oc : SClauseE F Con Rol) : List ℕ :=
  (oc.heq ++ oc.hne).flatMap (fun q => [q.1, q.2].filterMap tvar)

def svarsE (oc : SClauseE F Con Rol) : List ℕ := (oc.body ++ oc.head).filterMap SAt.var?

def instSE (T : List ℕ) (oc : SClauseE F Con Rol) : OClauseE F (Con ⊕ Rol) Rol :=
  ⟨oc.body.map (tA T), oc.head.map (tA T), oc.heq, oc.hne⟩

/-- Instances for every set of neighbour variables outside the equations. -/
def elimSE (O : List (SClauseE F Con Rol)) : List (OClauseE F (Con ⊕ Rol) Rol) :=
  O.flatMap (fun oc =>
    ((svarsE oc).filter (fun j => decide (j ∉ eqVars oc))).sublists.map (fun T => instSE T oc))

/-- The role of a role atom over the variable `z_j`. -/
def _root_.ContextCalculus.CBAlg.FrontSelf.SAt.roleAt (j : ℕ) : SAt F Con Rol → Option Rol
  | .o (.out R (.z k)) => if k = j then some R else none
  | .o (.inn R (.z k)) => if k = j then some R else none
  | _ => none

/-- `j` is guarded in the body by a role outside the loop roles. -/
def NGuard (Lr : Rol → Prop) (oc : SClauseE F Con Rol) (j : ℕ) : Prop :=
  ∃ g ∈ oc.body, ∃ R, g.roleAt j = some R ∧ ¬ Lr R

/-- The loop-role condition. -/
def LoopOK (Lr : Rol → Prop) (oc : SClauseE F Con Rol) : Prop :=
  (∀ j ∈ eqVars oc, NGuard Lr oc j) ∧
    (∀ a ∈ oc.body ++ oc.head, ∀ j R, a.roleAt j = some R → ¬ Lr R → NGuard Lr oc j) ∧
    (∀ R, SAt.self R ∈ oc.head → Lr R)

variable {D : Type}

theorem holdsE_selfI (I : Interp F Con Rol D) (T : List ℕ) (d : D) (e : ℕ → D)
    (oc : SClauseE F Con Rol) (hT : ∀ j ∈ T, j ∉ eqVars oc) (q : OT F × OT F)
    (hq : q ∈ oc.heq ++ oc.hne) :
    evalO (selfI I) d e q.1 = evalO I d (fun j => if j ∈ T then d else e j) q.1 ∧
      evalO (selfI I) d e q.2 = evalO I d (fun j => if j ∈ T then d else e j) q.2 := by
  have hv : ∀ t ∈ [q.1, q.2], ∀ j, t = .z j → j ∉ T := by
    intro t ht j hj hjT
    exact hT j hjT (List.mem_flatMap.2 ⟨q, hq, List.mem_filterMap.2 ⟨t, ht, by subst hj; rfl⟩⟩)
  constructor
  · rcases h : q.1 with j | i
    · have := hv _ (by simp) j h; simp [evalO, this]
    · simp [evalO, selfI]
  · rcases h : q.2 with j | i
    · have := hv _ (by simp) j h; simp [evalO, this]
    · simp [evalO, selfI]

theorem selfI_modelE {I : Interp F Con Rol D} {O : List (SClauseE F Con Rol)}
    (hI : SModelE I O) : ModelE (selfI I) (elimSE O) := by
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc'
  obtain ⟨T, hTs, rfl⟩ := List.mem_map.1 hT
  have hTe : ∀ j ∈ T, j ∉ eqVars oc := fun j hj => by
    have := (List.mem_sublists.1 hTs).subset hj
    simpa using (List.mem_filter.1 this).2
  rcases hI oc hoc d _ (fun a ha =>
      (holds_selfI I T d e a).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with
    ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · exact Or.inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (holds_selfI I T d e a).2 hh⟩
  · obtain ⟨h1, h2⟩ := holdsE_selfI I T d e oc hTe q (List.mem_append_left _ hq)
    exact Or.inr (Or.inl ⟨q, hq, by rw [h1, h2]; exact hh⟩)
  · obtain ⟨h1, h2⟩ := holdsE_selfI I T d e oc hTe q (List.mem_append_right _ hq)
    exact Or.inr (Or.inr ⟨q, hq, by rw [h1, h2]; exact hh⟩)

open Classical in
/-- The model with loops on loop roles only; other edges change the copy. -/
noncomputable def unSE (J : Interp F (Con ⊕ Rol) Rol D) (Lr : Rol → Prop) :
    Interp F Con Rol (D × Bool) :=
  ⟨fun B p => J.conc (.inl B) p.1,
    fun R p q => if Lr R then (p = q ∧ J.conc (.inr R) p.1) ∨ (p ≠ q ∧ J.role R p.1 q.1)
      else (q.2 = !p.2 ∧ J.role R p.1 q.1),
    fun i p => (J.fn i p.1, !p.2)⟩

theorem unSE_fn_ne (J : Interp F (Con ⊕ Rol) Rol D) (Lr : Rol → Prop) (i : F) (p : D × Bool) :
    (unSE J Lr).fn i p ≠ p := by
  intro h
  have := congrArg Prod.snd h
  cases hp : p.2 <;> simp [unSE, hp] at this

/-- A body guard outside the loop roles puts the neighbour in the other copy. -/
theorem bit_of_guard {J : Interp F (Con ⊕ Rol) Rol D} {Lr : Rol → Prop} {p : D × Bool}
    {e : ℕ → D × Bool} {g : SAt F Con Rol} {j : ℕ} {R : Rol} (hg : g.roleAt j = some R)
    (hR : ¬ Lr R) (hh : holdsS (unSE J Lr) p e g) : (e j).2 = !p.2 := by
  rcases g with (B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩) | S <;>
    simp only [SAt.roleAt] at hg <;> (try split_ifs at hg) <;> (try cases hg)
  · subst_vars
    simp only [holdsS, holdsO, evalO, unSE, if_neg hR] at hh
    exact hh.1
  · subst_vars
    simp only [holdsS, holdsO, evalO, unSE, if_neg hR] at hh
    rw [hh.1]; simp

theorem tvar_eq {t : OT F} {j : ℕ} : tvar t = some j ↔ t = .z j := by
  cases t <;> simp [tvar]

section Atoms

variable (J : Interp F (Con ⊕ Rol) Rol D) (Lr : Rol → Prop) (p : D × Bool) (e : ℕ → D × Bool)
  (T : List ℕ)

/-- Body direction. -/
theorem holds_unSE_body (a : SAt F Con Rol)
    (hTa : ∀ j, a.var? = some j → (j ∈ T ↔ e j = p))
    (hh : holdsS (unSE J Lr) p e a) : holdsO J p.1 (fun j => (e j).1) (tA T a) := by
  have hf := unSE_fn_ne J Lr
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · simpa [holdsS, holdsO, tA, unSE] using hh
  · have h := hTa j rfl
    by_cases hj : e j = p
    · simpa [holdsS, holdsO, tA, unSE, evalO, h.2 hj, hj] using hh
    · simpa [holdsS, holdsO, tA, unSE, evalO, show j ∉ T from fun h' => hj (h.1 h')] using hh
  · simpa [holdsS, holdsO, tA, unSE, evalO] using hh
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, unSE] at hh
    by_cases hj : e j = p
    · simp only [tA, if_pos (h.2 hj), holdsO]
      split_ifs at hh with hR
      · rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2
        · exact absurd hj.symm h1
      · exfalso; rw [hj] at hh; cases hp : p.2 <;> simp [hp] at hh
    · simp only [tA, if_neg (show j ∉ T from fun h' => hj (h.1 h')), holdsO, evalO]
      split_ifs at hh with hR
      · rcases hh with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1.symm hj
        · exact h2
      · exact hh.2
  · simp only [holdsS, holdsO, evalO, unSE] at hh
    simp only [tA, holdsO, evalO]
    split_ifs at hh with hR
    · rcases hh with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1.symm (hf i p)
      · exact h2
    · exact hh.2
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, unSE] at hh
    by_cases hj : e j = p
    · simp only [tA, if_pos (h.2 hj), holdsO]
      split_ifs at hh with hR
      · rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
        · rw [hj] at h2; exact h2
        · exact absurd hj h1
      · exfalso; rw [hj] at hh; cases hp : p.2 <;> simp [hp] at hh
    · simp only [tA, if_neg (show j ∉ T from fun h' => hj (h.1 h')), holdsO, evalO]
      split_ifs at hh with hR
      · rcases hh with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hj
        · exact h2
      · exact hh.2
  · simp only [holdsS, holdsO, evalO, unSE] at hh
    simp only [tA, holdsO, evalO]
    split_ifs at hh with hR
    · rcases hh with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (hf i p)
      · exact h2
    · exact hh.2
  · simp only [holdsS, unSE] at hh
    simp only [tA, holdsO]
    split_ifs at hh with hR
    · rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd rfl h1
    · exfalso; cases hp : p.2 <;> simp [hp] at hh

/-- Head direction, for atoms whose role atoms outside the loop roles have
their neighbour in the other copy and whose loop atoms are over loop roles. -/
theorem holds_unSE_head (a : SAt F Con Rol)
    (hTa : ∀ j, a.var? = some j → (j ∈ T ↔ e j = p))
    (hbit : ∀ j R, a.roleAt j = some R → ¬ Lr R → (e j).2 = !p.2)
    (hself : ∀ R, a = .self R → Lr R)
    (hh : holdsO J p.1 (fun j => (e j).1) (tA T a)) : holdsS (unSE J Lr) p e a := by
  have hf := unSE_fn_ne J Lr
  classical
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · simpa [holdsS, holdsO, tA, unSE] using hh
  · have h := hTa j rfl
    by_cases hj : e j = p
    · simpa [holdsS, holdsO, tA, unSE, evalO, h.2 hj, hj] using hh
    · simpa [holdsS, holdsO, tA, unSE, evalO, show j ∉ T from fun h' => hj (h.1 h')] using hh
  · simpa [holdsS, holdsO, tA, unSE, evalO] using hh
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, unSE]
    by_cases hj : e j = p
    · simp only [tA, if_pos (h.2 hj), holdsO] at hh
      by_cases hR : Lr R
      · rw [if_pos hR]; exact Or.inl ⟨hj.symm, hh⟩
      · exfalso; have := hbit j R (by simp [SAt.roleAt]) hR
        rw [hj] at this; cases hp : p.2 <;> simp [hp] at this
    · simp only [tA, if_neg (show j ∉ T from fun h' => hj (h.1 h')), holdsO, evalO] at hh
      by_cases hR : Lr R
      · rw [if_pos hR]; exact Or.inr ⟨fun h' => hj h'.symm, hh⟩
      · rw [if_neg hR]; exact ⟨hbit j R (by simp [SAt.roleAt]) hR, hh⟩
  · simp only [tA, holdsO, evalO] at hh
    simp only [holdsS, holdsO, evalO]
    by_cases hR : Lr R
    · simp only [unSE, if_pos hR]
      exact Or.inr ⟨fun h' => hf i p h'.symm, hh⟩
    · simp only [unSE, if_neg hR]; exact ⟨by simp, hh⟩
  · have h := hTa j rfl
    simp only [holdsS, holdsO, evalO, unSE]
    by_cases hj : e j = p
    · simp only [tA, if_pos (h.2 hj), holdsO] at hh
      by_cases hR : Lr R
      · rw [if_pos hR]; exact Or.inl ⟨hj, by rw [hj]; exact hh⟩
      · exfalso; have := hbit j R (by simp [SAt.roleAt]) hR
        rw [hj] at this; cases hp : p.2 <;> simp [hp] at this
    · simp only [tA, if_neg (show j ∉ T from fun h' => hj (h.1 h')), holdsO, evalO] at hh
      by_cases hR : Lr R
      · rw [if_pos hR]; exact Or.inr ⟨hj, hh⟩
      · rw [if_neg hR]
        refine ⟨?_, hh⟩
        rw [hbit j R (by simp [SAt.roleAt]) hR]; simp
  · simp only [tA, holdsO, evalO] at hh
    simp only [holdsS, holdsO, evalO]
    by_cases hR : Lr R
    · simp only [unSE, if_pos hR]
      exact Or.inr ⟨hf i p, hh⟩
    · simp only [unSE, if_neg hR]; exact ⟨by simp, hh⟩
  · simp only [tA, holdsO] at hh
    simp only [holdsS, unSE, if_pos (hself R rfl)]
    exact Or.inl ⟨trivial, hh⟩

end Atoms

theorem var_memE {oc : SClauseE F Con Rol} {a : SAt F Con Rol} (ha : a ∈ oc.body ++ oc.head) :
    ∀ j, a.var? = some j → j ∈ svarsE oc := fun _ hj => List.mem_filterMap.2 ⟨a, ha, hj⟩

theorem roleAt_var {a : SAt F Con Rol} {j : ℕ} {R : Rol} (h : a.roleAt j = some R) :
    a.var? = some j := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩) | S <;>
    simp only [SAt.roleAt] at h <;> (try split_ifs at h) <;> simp_all [SAt.var?, OA.term?]

theorem unSE_modelE {J : Interp F (Con ⊕ Rol) Rol D} {Lr : Rol → Prop}
    {O : List (SClauseE F Con Rol)} (hL : ∀ oc ∈ O, LoopOK Lr oc)
    (hJ : ModelE J (elimSE O)) : SModelE (unSE J Lr) O := by
  classical
  intro oc hoc p e hb
  obtain ⟨hL1, hL2, hL3⟩ := hL oc hoc
  -- a guard outside the loop roles puts its variable in the other copy
  have hng : ∀ j, NGuard Lr oc j → (e j).2 = !p.2 := by
    rintro j ⟨g, hg, R, hgR, hR⟩
    exact bit_of_guard hgR hR (hb g hg)
  have hne : ∀ j, NGuard Lr oc j → e j ≠ p := by
    intro j hj h; have := hng j hj; rw [h] at this; cases hp : p.2 <;> simp [hp] at this
  set T := ((svarsE oc).filter (fun j => decide (j ∉ eqVars oc))).filter (fun j => decide (e j = p))
  have hTs : T ∈ ((svarsE oc).filter (fun j => decide (j ∉ eqVars oc))).sublists :=
    List.mem_sublists.2 List.filter_sublist
  have hmem : instSE T oc ∈ elimSE O :=
    List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2 ⟨T, hTs, rfl⟩⟩
  have hTa : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → (j ∈ T ↔ e j = p) := by
    intro a ha j hj
    have hjs := var_memE ha j hj
    constructor
    · intro h; simpa using (List.mem_filter.1 h).2
    · intro h
      refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨hjs, ?_⟩, by simpa using h⟩
      simp only [decide_eq_true_eq]
      exact fun hq => hne j (hL1 j hq) h
  rcases hJ _ hmem p.1 (fun j => (e j).1) (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact holds_unSE_body J Lr p e T a
        (hTa a (List.mem_append_left _ ha)) (hb a ha)) with
    ⟨a', ha', hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    have haa := List.mem_append_right oc.body ha
    exact Or.inl ⟨a, ha, holds_unSE_head J Lr p e T a (hTa a haa)
      (fun j R h hR => hng j (hL2 a haa j R h hR)) (fun R h => hL3 R (h ▸ ha)) hh⟩
  · -- every term of an equation lies in the other copy
    have hc : ∀ t ∈ [q.1, q.2], (evalO (unSE J Lr) p e t).2 = !p.2 ∧
        (evalO (unSE J Lr) p e t).1 = evalO J p.1 (fun j => (e j).1) t := by
      intro t ht
      rcases t with j | i
      · refine ⟨hng j (hL1 j (List.mem_flatMap.2 ⟨q, List.mem_append_left _ hq,
          List.mem_filterMap.2 ⟨_, ht, rfl⟩⟩)), rfl⟩
      · exact ⟨rfl, rfl⟩
    refine Or.inr (Or.inl ⟨q, hq, Prod.ext ?_ ?_⟩)
    · rw [(hc q.1 (by simp)).2, (hc q.2 (by simp)).2]; exact hh
    · rw [(hc q.1 (by simp)).1, (hc q.2 (by simp)).1]
  · refine Or.inr (Or.inr ⟨q, hq, fun h => hh ?_⟩)
    have : ∀ t, (evalO (unSE J Lr) p e t).1 = evalO J p.1 (fun j => (e j).1) t := by
      intro t; cases t <;> rfl
    rw [← this, ← this, h]

/-- **Loops eliminated with equality: subsumption.** -/
theorem elimSE_entailsE_iff {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)}
    (hL : ∀ oc ∈ O, LoopOK Lr oc) (A B : Con) :
    SEntailsE O A B ↔ EntailsE (elimSE O) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (unSE J Lr) (unSE_modelE hL hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfI I) (selfI_modelE hI) d hA

theorem elimSE_unsatE_iff {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)}
    (hL : ∀ oc ∈ O, LoopOK Lr oc) (A : Con) :
    SUnsatE O A ↔ UnsatE (elimSE O) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h (D × Bool) (unSE J Lr) (unSE_modelE hL hJ) (d, false) hA
  · intro h D I hI d hA
    exact h D (selfI I) (selfI_modelE hI) d hA

theorem elimSE_consistentE_iff {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)}
    (hL : ∀ oc ∈ O, LoopOK Lr oc) :
    SConsistentE O ↔ ∃ (D : Type) (J : Interp F (Con ⊕ Rol) Rol D), ModelE J (elimSE O) ∧ Nonempty D := by
  constructor
  · rintro ⟨D, I, hI, hne⟩
    exact ⟨D, selfI I, selfI_modelE hI, hne⟩
  · rintro ⟨D, J, hJ, ⟨d⟩⟩
    exact ⟨D × Bool, unSE J Lr, unSE_modelE hL hJ, ⟨(d, false)⟩⟩

/-! ## Shape conditions -/

/-- Guarded clauses with loops and equality. -/
def SClauseE.Guarded (oc : SClauseE F Con Rol) : Prop :=
  (∀ a ∈ oc.body, a.hasF = false) ∧
    (∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → ∃ g ∈ oc.body, g.guards j) ∧
    ∀ q ∈ oc.heq ++ oc.hne, ∀ j, (q.1 = .z j ∨ q.2 = .z j) → ∃ g ∈ oc.body, g.guards j

theorem elimSE_guardedE {O : List (SClauseE F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded) :
    ∀ oc ∈ elimSE O, GuardedE oc := by
  intro oc' hoc'
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc'
  obtain ⟨T, hTs, rfl⟩ := List.mem_map.1 hT
  have hTe : ∀ j ∈ T, j ∉ eqVars oc := fun j hj => by
    have := (List.mem_sublists.1 hTs).subset hj
    simpa using (List.mem_filter.1 this).2
  obtain ⟨h1, h2, h3⟩ := hg oc hoc
  refine ⟨fun a' ha' => ?_, fun a ha j hj => ?_, fun q hq j hj => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact tA_hasF T a (h1 a ha)
  · have ha' : a ∈ (oc.body ++ oc.head).map (tA T) := by simpa [instSE] using ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨hjT, hv⟩ := tA_term T a0 j hj
    obtain ⟨g, hg, hgj⟩ := h2 a0 ha0 j hv
    exact ⟨tA T g, List.mem_map.2 ⟨g, hg, rfl⟩, tA_guards T g j hjT hgj⟩
  · obtain ⟨g, hg, hgj⟩ := h3 q hq j hj
    have hjT : j ∉ T := fun h => hTe j h (List.mem_flatMap.2 ⟨q, hq, by
      rcases hj with h' | h' <;> simp [h', tvar]⟩)
    exact ⟨tA T g, List.mem_map.2 ⟨g, hg, rfl⟩, tA_guards T g j hjT hgj⟩

/-- The clause creating a Skolem term of a head inequation. -/
def CreatesS (O : List (SClauseE F Con Rol)) (oc : SClauseE F Con Rol) : OT F → Prop
  | .z _ => True
  | .f i => ∃ oc' ∈ O, (∀ a ∈ oc'.body, a ∈ oc.body) ∧ oc'.heq = [] ∧ oc'.hne = [] ∧
      ∃ a, oc'.head = [.o a] ∧ a.term? = some (.f i)

def IneqOKS (O : List (SClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ q ∈ oc.hne, CreatesS O oc q.1 ∧ CreatesS O oc q.2

theorem tA_congr {T T' : List ℕ} {a : SAt F Con Rol}
    (h : ∀ j, a.var? = some j → (j ∈ T ↔ j ∈ T')) : tA T a = tA T' a := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨R, (k | i)⟩ | ⟨R, (k | i)⟩) | R <;> simp only [tA] <;>
    (try have := h k rfl) <;> simp_all [SAt.var?, OA.term?]

theorem creates_inst [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    {O : List (SClauseE F Con Rol)} {oc : SClauseE F Con Rol} {T : List ℕ} {t : OT F}
    (h : CreatesS O oc t) : Creates (elimSE O) (instSE T oc) t := by
  classical
  rcases t with j | i
  · trivial
  · obtain ⟨oc', hoc', hsub, he, hn, a, hh, ha⟩ := h
    set T' := ((svarsE oc').filter (fun j => decide (j ∉ eqVars oc'))).filter (fun j => decide (j ∈ T))
    refine ⟨instSE T' oc', List.mem_flatMap.2 ⟨oc', hoc', List.mem_map.2 ⟨T',
      List.mem_sublists.2 List.filter_sublist, rfl⟩⟩, fun b' hb' => ?_, he, hn, tA T' (.o a), ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      refine List.mem_map.2 ⟨b, hsub b hb, tA_congr fun j hj => ?_⟩
      have hjs := var_memE (List.mem_append_left _ hb) j hj
      have hev : eqVars oc' = [] := by simp [eqVars, he, hn]
      simp [T', List.mem_filter, hjs, hev]
    · simp [instSE, hh]
    · rcases a with B | ⟨B, (k | i')⟩ | ⟨R, (k | i')⟩ | ⟨R, (k | i')⟩ <;>
        simp_all [OA.term?, tA]

theorem elimSE_ineqOK [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    {O : List (SClauseE F Con Rol)} (h : IneqOKS O) : IneqOK (elimSE O) := by
  intro oc' hoc' q hq
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc'
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
  obtain ⟨h1, h2⟩ := h oc hoc q hq
  exact ⟨creates_inst h1, creates_inst h2⟩

/-! ## One run of the engine instance with equality -/

section EndToEnd

open EqRust EqProc FrontSRIQ

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
variable {O : List (SClauseE F Con Rol)} {SC : Finset (Con ⊕ Rol)}

attribute [local irreducible] saturateE runE

variable {fr : GF (elimSE O) → ℕ} {rid : GR (elimSE O) → ℕ}

/-- **Self with number restrictions, one run, subsumption**: on a clause set
with loop atoms and equality meeting the loop-role condition, the run of the
engine instance with equality on the self-free clause set reads off exactly
the subsumptions of the clause set with loops. -/
theorem km_selfE_entails_iff {Lr : Rol → Prop} (hL : ∀ oc ∈ O, LoopOK Lr oc)
    (hg : ∀ oc ∈ O, oc.Guarded) (hineq : IneqOKS O) (hSC : symsCE (elimSE O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) {A B : Con}
    (hA : .inl A ∈ SC) (hB : .inl B ∈ SC) :
    (PClause.bot ∈ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl (some (pull SC (.inl A)))) ∨
      unitG (.p (.c (pull SC (.inl B))) none) ∈
        saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl (some (pull SC (.inl A))))) ↔
      SEntailsE O A B := by
  rw [km_gen_rust_entails_iff (elimSE_guardedE hg) (elimSE_ineqOK hineq) hSC hfr hrid hA hB,
    elimSE_entailsE_iff hL]

theorem km_selfE_unsat_iff {Lr : Rol → Prop} (hL : ∀ oc ∈ O, LoopOK Lr oc)
    (hg : ∀ oc ∈ O, oc.Guarded) (hineq : IneqOKS O) (hSC : symsCE (elimSE O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) {A : Con} (hA : .inl A ∈ SC) :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl (some (pull SC (.inl A)))) ↔
      SUnsatE O A := by
  rw [km_gen_rust_unsat_iff (elimSE_guardedE hg) (elimSE_ineqOK hineq) hSC hfr hrid hA,
    elimSE_unsatE_iff hL]

theorem km_selfE_consistent_iff {Lr : Rol → Prop} (hL : ∀ oc ∈ O, LoopOK Lr oc)
    (hg : ∀ oc ∈ O, oc.Guarded) (hineq : IneqOKS O) (hSC : symsCE (elimSE O) ⊆ SC)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) :
    PClause.bot ∉ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl none) ↔
      SConsistentE O := by
  rw [km_gen_rust_consistent_iff (elimSE_guardedE hg) (elimSE_ineqOK hineq) hSC hfr hrid,
    elimSE_consistentE_iff hL]

end EndToEnd

end ContextCalculus.CBAlg.FrontSelfE
