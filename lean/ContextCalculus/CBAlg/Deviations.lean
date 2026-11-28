import ContextCalculus.CBAlg.Completeness

/-!
# Exact readouts for any sound state closed modulo covering clauses

The Rust engine departs from the model's Succ rule in three places
(docs/CB-ALGORITHM-PROOF.md, section 5):

1. without the label offer it never pushes reachability concepts
   `__trans__`/`__chain__` over `f(x)` (calc.rs `is_succ_trigger`);
2. it skips a concept trigger `C(f(x))` when the successor holds `→ C(x)`
   (engine.rs, trigger skip);
3. it drops a conditional trigger `p` when a kept trigger `q` with the same
   condition derives it by a one-premise clause
   (engine.rs `redundant_class_hypotheses`).

`completeness` (`CBAlg/Completeness.lean`) is proved for `ClosedG`, whose
Succ condition (`SuccCov`) asks only for a *covering clause* in the current
successor (`SuccCovers`, `CBAlg/Basic.lean`).  The three departures are covers:
`covers_unit` (trigger skip), `covers_partner` (class-hypothesis dropping),
`covers_pred` (a successor atom answered by a function-free successor clause,
the reachability case), next to `covers_of_hyp` (the model's own Succ).

This file states the readouts for an arbitrary context structure: whatever
procedure produced it, if its root clauses are sound and it is closed modulo
covering clauses with the shape invariants, the published answers are exact.
The engine-side obligation is then a property of the final state only, and
`KM_CHECK_SUCC_COVER` (engine.rs `check_succ_cover`) checks its Succ part on
each run.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
  {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} {rk : Ctx → LA F Con Rol → ℕ} {q : Ctx}

/-- **Unsatisfiability readout for any sound, cover-closed state.** -/
theorem state_unsat_iff (hcl : ClosedG O st ord) (hsh : PClause.bot ∉ st.S q → Shape st ord rk q)
    (hg : ∀ oc ∈ O, oc.Guarded) (hsound : ∀ c ∈ st.S q, Valid O (st.core q) c) {A : Con}
    (hcore : st.core q = {.cx A}) : PClause.bot ∈ st.S q ↔ Unsat O A := by
  constructor
  · intro hbot D I hm d hA
    obtain ⟨x, hx, -⟩ := hsound _ hbot D I hm d d (by
      rw [hcore]; intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hA)
      (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx
  · intro hU
    by_contra hbot
    obtain ⟨D, I, d, hm, hc, -⟩ := completeness hcl (hsh hbot) hg
    exact hU D I hm d (hc A (by rw [hcore]; exact Finset.mem_singleton_self _))

/-- **Subsumption readout for any sound, cover-closed state**, for a concept
whose atom is rank-least among the root's head atoms. -/
theorem state_entails_iff (hcl : ClosedG O st ord) (hsh : PClause.bot ∉ st.S q → Shape st ord rk q)
    (hg : ∀ oc ∈ O, oc.Guarded) (hsound : ∀ c ∈ st.S q, Valid O (st.core q) c) {A B : Con}
    (hcore : st.core q = {.cx A})
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) :
    (PClause.bot ∈ st.S q ∨ unitC (.cx B) ∈ st.S q) ↔ Entails O A B := by
  have hK : ∀ (D : Type) (I : Interp F Con Rol D) (d : D), I.conc A d →
      ∀ a ∈ st.core q, holdsL I d d a := by
    intro D I d hA a ha; rw [hcore, Finset.mem_singleton] at ha; subst ha; exact hA
  constructor
  · rintro (hbot | hunit)
    · intro D I hm d hA
      obtain ⟨x, hx, -⟩ := hsound _ hbot D I hm d d (hK D I d hA)
        (fun b hb => by simp [PClause.bot] at hb)
      simp [PClause.bot] at hx
    · intro D I hm d hA
      obtain ⟨x, hx, hxt⟩ := hsound _ hunit D I hm d d (hK D I d hA)
        (fun b hb => by simp [unitC] at hb)
      simp only [unitC, Finset.mem_singleton] at hx
      subst hx
      exact hxt
  · intro hE
    by_contra hno
    push Not at hno
    obtain ⟨D, I, d, hm, hc, hread⟩ := completeness hcl (hsh hno.1) hg
    exact hread B hmin hno.2
      (hE D I hm d (hc A (by rw [hcore]; exact Finset.mem_singleton_self _)))

/-- **Consistency readout for any sound, cover-closed state.** -/
theorem state_consistent_iff (hcl : ClosedG O st ord)
    (hsh : PClause.bot ∉ st.S q → Shape st ord rk q) (hg : ∀ oc ∈ O, oc.Guarded)
    (hsound : ∀ c ∈ st.S q, Valid O (st.core q) c) (hcore : st.core q = ∅) :
    PClause.bot ∉ st.S q ↔ Consistent O := by
  constructor
  · intro hbot
    obtain ⟨D, I, d, hm, -, -⟩ := completeness hcl (hsh hbot) hg
    exact ⟨D, I, ⟨d⟩, hm⟩
  · rintro ⟨D, I, ⟨d⟩, hm⟩ hbot
    obtain ⟨x, hx, -⟩ := hsound _ hbot D I hm d d (by rw [hcore]; simp)
      (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx

end ContextCalculus.CBAlg
