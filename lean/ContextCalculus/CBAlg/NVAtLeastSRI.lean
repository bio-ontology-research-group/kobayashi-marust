import ContextCalculus.CBAlg.AtLeastSRI
import ContextCalculus.CBAlg.NVAboxSep

/-!
# Non-vacuity of `AtLeastSRI`

The SRIQ probe `t1` of `FrontSRIQ.NV` (`A ⊑ ∃t.∃t.C`, `Trans(t)`, `t ⊑ r`,
`∃r.C ⊑ D`, with KM's `__trans__` and `__ria__` families) with the at-least
restriction `D ⊑ ≥ 2 s.C` on a third role and the ABox `t(a, b)`,
`t(b, c)`, `C(c)`, `A(a)` of `GroundSRI.NV`.

* `nv_atlS_hyps`: every hypothesis of `km_atlS_abox_run_entails` holds, and
  the clause list has an inequation clause, so `dropNe` removes something.
* `nv_atlS_entails`: the engine's ground run on `dropNe (kmSG …)` reports
  `A ⊑ D` (which needs the transitivity of `t`).
* `nv_atlS_consistent`: the same hypotheses instantiate the consistency
  theorem (the run's ground context lacks the empty clause iff the ontology
  is consistent).
-/

namespace ContextCalculus.CBAlg.AtLeastSRI.NV

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

attribute [local irreducible] Ground.gsaturate Ground.grun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround FrontSRIQ.NV GroundSRI.NV

/-- `D ⊑ ≥ 2 s.C` on the third role. -/
def aX : List (CAxG N3 N3) := [.atLeast 2 (.atom 2) (.name 2) (.atom 1)]

theorem a_atl : AtLeastOnly aX := by
  intro ax hax; simp only [aX, List.mem_singleton] at hax; exact ⟨_, _, _, _, hax⟩

theorem a_trG : trG sIntro sO sRs aX = Front.tr sIntro sO sRs := by
  simp [trG, aX, axDefs, defs]

theorem a_cg : ∀ ax ∈ aX, CovG sRs ax := by
  intro ax hax; simp only [aX, List.mem_singleton] at hax; subst hax
  exact ⟨trivial, trivial, trivial⟩

theorem a_ng : ∀ ax ∈ aX, NegG sIntro ax := by
  intro ax hax; simp only [aX, List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩

theorem a_trAdm : ∀ oc ∈ trG sIntro sO sRs aX, TrAdm sEncs sRb sRs oc := by
  rw [a_trG]; exact s_trAdm

theorem a_enc : ∀ e ∈ sEncs, EncOK (trG sIntro sO sRs aX) sRb e ∧ EncAdm sRb e := by
  rw [a_trG]; exact s_enc

/-- `A ⊑ D` with the RBox, the at-least restriction and the ABox. -/
theorem a_entails : SGEntailsA sO aX sRb tAb [] 0 2 := by
  intro D I ind hI d hA
  exact t_entails D I ind ⟨⟨⟨hI.1.1.1, fun _ h => by cases h⟩, hI.1.2⟩, hI.2⟩ d hA

/-- **Every hypothesis of the run theorems holds**, and the clause list has
an inequation clause and meets `NeOnly`. -/
theorem nv_atlS_hyps :
    (∃ oc ∈ kmSG sIntro sO sRs aX (mkS sEncs), oc.hne ≠ []) ∧
      NeOnly (kmSG sIntro sO sRs aX (mkS sEncs)) ∧ AtomicAB sRs tAb ∧ Mirror ivS sRb ∧
      InvBridged sRb sRs ∧ Covers sO sRs := by
  refine ⟨⟨mapOCE id Sum.inl id ⟨[.cx (qn (.atom 2))], [], [], [(.f (.inr (0, 0)), .f (.inr (0, 1)))]⟩,
    List.mem_append_right _ ?_, by simp [mapOCE]⟩, kmSG_neOnly a_atl, t_ab, s_mirror, s_inv, s_cov⟩
  refine List.mem_map_of_mem ?_
  simp [cardG, cardClG, atLeastCl, pairs, aX]

/-- **The engine's ground run on KM's clauses without the inequation clause
reports `A ⊑ D`.** -/
theorem nv_atlS_entails :
    let R := kmGRun (dropNe (kmSG sIntro sO sRs aX (mkS sEncs))) (trAS (MK := ℕ × ℕ) tAb)
      (namesEX N3 N3) (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true) (fun _ _ => False)
    PClause.bot ∈ R.1 ∨ PClause.bot ∈ R.2 (.inl (some (pull _ (.inl (.inl 0))))) ∨
      unitC (.cx (pull _ (.inl (.inl 2)))) ∈ R.2 (.inl (some (pull _ (.inl (.inl 0))))) :=
  (km_atlS_abox_run_entails rfl rfl a_atl s_cov s_neg a_cg a_ng a_trAdm a_enc s_mirror s_subT
    s_inv t_ab (fun _ h => h) (fun _ _ _ h _ => h) 0 2).1 a_entails

/-- **The consistency theorem applies to the same instance.** -/
theorem nv_atlS_consistent :
    SGConsistentA sO aX sRb tAb [] ↔
      PClause.bot ∉ (kmGRun (dropNe (kmSG sIntro sO sRs aX (mkS sEncs))) (trAS (MK := ℕ × ℕ) tAb)
        (namesEX N3 N3) (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true)
        (fun _ _ => False)).1 :=
  km_atlS_abox_run_consistent rfl rfl a_atl s_cov s_neg a_cg a_ng a_trAdm a_enc s_mirror s_subT
    s_inv t_ab (fun _ h => h) (fun _ _ _ h _ => h)

end ContextCalculus.CBAlg.AtLeastSRI.NV
