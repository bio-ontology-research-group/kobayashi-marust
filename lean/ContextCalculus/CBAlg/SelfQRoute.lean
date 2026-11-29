import ContextCalculus.CBAlg.FrontSelfQ

/-!
# KM's choice between the loop clauses and the merge-role form

`engine/src/selfq.rs` decides, for a clause set with loop atoms in the
source language of `FrontSelfQ.elimQ`, whether the CB engine runs on the
clauses as they are (with loop atoms renamed, `FrontSelfE.elimSE`) or on
`elimQ` (docs/CB-ALGORITHM-PROOF.md, section 4.49). It computes a loop-role
set `Lr` (the least set closed under the Horn part of `LoopOK`) and keeps the
clauses exactly when every clause passes the Boolean test `loopOKb Lr`.

* `loopOK_of_b`: the Boolean test implies `LoopOK`, so the clauses that KM
  keeps are covered by `FrontSelfE.km_selfE_*`.
* **`km_selfRoute_entails_iff`**, **`km_selfRoute_unsat_iff`**,
  **`km_selfRoute_consistent_iff`**: whichever form the pass picks, for any
  `Lr`, one run of the engine instance with equality on it gives exactly the
  answers of the clause set with loops.
* `nv_route_keep`, `nv_route_merge`: the two branches are both taken (the
  witness of `NVLoopRun` keeps its clauses; the probe `s30_probes/l8` goes
  to `elimQ` for every `Lr`).
-/

namespace ContextCalculus.CBAlg.SelfQRoute

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal FrontSelf FrontSelfE FrontSelfQ

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq Rol]

/-- `NGuard` as a Boolean, for a loop-role set given as a list. -/
def nguardB (Lr : List Rol) (oc : SClauseE F Con Rol) (j : ℕ) : Bool :=
  oc.body.any (fun g => match g.roleAt j with
    | some R => !decide (R ∈ Lr)
    | none => false)

/-- The second condition of `LoopOK` at one atom. -/
def atomOKb (Lr : List Rol) (oc : SClauseE F Con Rol) (a : SAt F Con Rol) : Bool :=
  match a.var? with
  | some j => match a.roleAt j with
    | some R => decide (R ∈ Lr) || nguardB Lr oc j
    | none => true
  | none => true

/-- The third condition of `LoopOK` at one head atom. -/
def selfOKb (Lr : List Rol) : SAt F Con Rol → Bool
  | .self R => decide (R ∈ Lr)
  | _ => true

/-- **The test of `selfq.rs`** (`loop_ok_exists` with its least `Lr`). -/
def loopOKb (Lr : List Rol) (oc : SClauseE F Con Rol) : Bool :=
  (eqVars oc).all (nguardB Lr oc) && (oc.body ++ oc.head).all (atomOKb Lr oc) &&
    oc.head.all (selfOKb Lr)

theorem nguard_of_b {Lr : List Rol} {oc : SClauseE F Con Rol} {j : ℕ}
    (h : nguardB Lr oc j = true) : NGuard (· ∈ Lr) oc j := by
  obtain ⟨g, hg, hR⟩ := List.any_eq_true.1 h
  revert hR
  cases hgj : g.roleAt j with
  | none => simp
  | some R => intro hR; exact ⟨g, hg, R, hgj, by simpa using hR⟩

theorem roleAt_some {a : SAt F Con Rol} {j : ℕ} {R : Rol} (h : a.roleAt j = some R) :
    a.var? = some j := roleAt_var h

theorem loopOK_of_b {Lr : List Rol} {oc : SClauseE F Con Rol} (h : loopOKb Lr oc = true) :
    LoopOK (· ∈ Lr) oc := by
  simp only [loopOKb, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun j hj => nguard_of_b (h1 j hj), fun a ha j R hR hnot => ?_, fun R hR => ?_⟩
  · have hv := roleAt_some hR
    have := h2 a ha
    simp only [atomOKb, hv, hR, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd h hnot
    · exact nguard_of_b h
  · simpa [selfOKb] using h3 _ hR

/-! ## Both branches end to end -/

section EndToEnd

open EqRust EqProc FrontSRIQ

variable [DecidableEq F] [DecidableEq Con]
variable {O : List (SClauseE F Con Rol)}

attribute [local irreducible] saturateE runE

/-- **Subsumption on the form KM picks.** If every clause passes the test,
KM runs on `elimSE O`, otherwise on `elimQ O`; either way the run's answer is
`O`'s. -/
theorem km_selfRoute_entails_iff (Lr : List Rol) (hg : ∀ oc ∈ O, oc.Guarded)
    (hF : ∀ oc ∈ O, HneF oc) (hineq : IneqOKS O) {A B : Con} :
    if O.all (loopOKb Lr) then
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimSE O) → ℕ} {rid : GR (elimSE O) → ℕ},
        symsCE (elimSE O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        .inl A ∈ SC → .inl B ∈ SC →
        ((PClause.bot ∈ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid)
            (.inl (some (pull SC (.inl A)))) ∨
          unitG (.p (.c (pull SC (.inl B))) none) ∈
            saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl (some (pull SC (.inl A))))) ↔
          SEntailsE O A B)
    else
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimQ O) → ℕ} {rid : GR (elimQ O) → ℕ},
        symsCE (elimQ O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        .inl A ∈ SC → .inl B ∈ SC →
        ((PClause.bot ∈ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid)
            (.inl (some (pull SC (.inl A)))) ∨
          unitG (.p (.c (pull SC (.inl B))) none) ∈
            saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl (some (pull SC (.inl A))))) ↔
          SEntailsE O A B) := by
  split_ifs with h
  · intro SC fr rid hSC hfr hrid hA hB
    exact km_selfE_entails_iff (fun oc hoc => loopOK_of_b (List.all_eq_true.1 h oc hoc))
      hg hineq hSC hfr hrid hA hB
  · intro SC fr rid hSC hfr hrid hA hB
    exact km_selfQ_entails_iff hg hF hineq hSC hfr hrid hA hB

theorem km_selfRoute_unsat_iff (Lr : List Rol) (hg : ∀ oc ∈ O, oc.Guarded)
    (hF : ∀ oc ∈ O, HneF oc) (hineq : IneqOKS O) {A : Con} :
    if O.all (loopOKb Lr) then
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimSE O) → ℕ} {rid : GR (elimSE O) → ℕ},
        symsCE (elimSE O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        .inl A ∈ SC →
        (PClause.bot ∈ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid)
            (.inl (some (pull SC (.inl A)))) ↔ SUnsatE O A)
    else
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimQ O) → ℕ} {rid : GR (elimQ O) → ℕ},
        symsCE (elimQ O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        .inl A ∈ SC →
        (PClause.bot ∈ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid)
            (.inl (some (pull SC (.inl A)))) ↔ SUnsatE O A) := by
  split_ifs with h
  · intro SC fr rid hSC hfr hrid hA
    exact km_selfE_unsat_iff (fun oc hoc => loopOK_of_b (List.all_eq_true.1 h oc hoc))
      hg hineq hSC hfr hrid hA
  · intro SC fr rid hSC hfr hrid hA
    exact km_selfQ_unsat_iff hg hF hineq hSC hfr hrid hA

theorem km_selfRoute_consistent_iff (Lr : List Rol) (hg : ∀ oc ∈ O, oc.Guarded)
    (hF : ∀ oc ∈ O, HneF oc) (hineq : IneqOKS O) :
    if O.all (loopOKb Lr) then
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimSE O) → ℕ} {rid : GR (elimSE O) → ℕ},
        symsCE (elimSE O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        (PClause.bot ∉ saturateE (rustSetupE (finLE (elimSE O) SC) fr rid) (.inl none) ↔
          SConsistentE O)
    else
      ∀ {SC : Finset (Con ⊕ Rol)} {fr : GF (elimQ O) → ℕ} {rid : GR (elimQ O) → ℕ},
        symsCE (elimQ O) ⊆ SC → Function.Injective fr → Function.Injective rid →
        (PClause.bot ∉ saturateE (rustSetupE (finLE (elimQ O) SC) fr rid) (.inl none) ↔
          SConsistentE O) := by
  split_ifs with h
  · intro SC fr rid hSC hfr hrid
    exact km_selfE_consistent_iff (fun oc hoc => loopOK_of_b (List.all_eq_true.1 h oc hoc))
      hg hineq hSC hfr hrid
  · intro SC fr rid hSC hfr hrid
    exact km_selfQ_consistent_iff hg hF hineq hSC hfr hrid

end EndToEnd

/-! ## Non-vacuity: both branches are taken -/

/-- The witness of `NVLoopRun` (roles `0` loop role, `1` counted): `A ⊑ ∃r.Self`,
`∃r.B ⊑ C`, `Functional(s)`. -/
def keepO : List (SClauseE ℕ ℕ ℕ) :=
  [⟨[.o (.cx 0)], [.self 0], [], []⟩,
   ⟨[.o (.out 0 (.z 0)), .o (.cn 1 (.z 0))], [.o (.cx 2)], [], []⟩,
   ⟨[.o (.out 1 (.z 0)), .o (.out 1 (.z 1))], [], [(.z 0, .z 1)], []⟩]

theorem nv_route_keep : keepO.all (loopOKb [0]) = true := by decide

/-- The probe `s30_probes/l8` without its definers: `A ⊑ ∃r.Self` (`r = 0`),
`A ⊑ ∃s.C` (`s = 1`), `∃s.Self ⊑ B`, `Functional(r)`, `s ⊑ r`. -/
def mergeO : List (SClauseE ℕ ℕ ℕ) :=
  [⟨[.o (.cx 0)], [.self 0], [], []⟩,
   ⟨[.o (.cx 0)], [.o (.out 1 (.f 0))], [], []⟩,
   ⟨[.o (.cx 0)], [.o (.cn 1 (.f 0))], [], []⟩,
   ⟨[.self 1], [.o (.cx 2)], [], []⟩,
   ⟨[.o (.out 0 (.z 0)), .o (.out 0 (.z 1))], [], [(.z 0, .z 1)], []⟩,
   ⟨[.o (.out 1 (.z 0))], [.o (.out 0 (.z 0))], [], []⟩]

/-- No loop-role set passes: `r` must be a loop role (Self head), so the
equation variables of `Functional(r)` have no guard outside the loop roles. -/
theorem nv_route_merge (Lr : List ℕ) : mergeO.all (loopOKb Lr) = false := by
  by_cases h : (0 : ℕ) ∈ Lr
  · have : loopOKb Lr (mergeO[4]'(by decide)) = false := by
      simp [loopOKb, mergeO, eqVars, nguardB, SAt.roleAt, h, tvar]
    simp only [List.all_eq_false]
    exact ⟨_, List.getElem_mem (n := 4) (by decide), by simpa using this⟩
  · have : loopOKb Lr (mergeO[0]'(by decide)) = false := by
      simp [loopOKb, mergeO, selfOKb, h]
    simp only [List.all_eq_false]
    exact ⟨_, List.getElem_mem (n := 0) (by decide), by simpa using this⟩

end ContextCalculus.CBAlg.SelfQRoute
