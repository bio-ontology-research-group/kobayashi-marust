import ContextCalculus.CBAlg.Composed
import ContextCalculus.CBAlg.NVSRIQ
import ContextCalculus.CBAlg.NVNomSRIDiff

/-!
# Non-vacuity of the composed theorems

One instance per route.  The TBox route: the SRIQG instance of `NVSRIQ`
(an at-least restriction over an inverse role with a transitive role in its
filler, an at-most that closes it; class `0` is unsatisfiable): the router
picks the TBox run and the composed theorem gives `0 ⊑ 1`
(`nv_composed_tbox`).  The ground route: probe `nn10` with three
`DifferentIndividuals` pairs: the router picks the ground run, which reports
inconsistency (`nv_composed_ground`).
-/

namespace ContextCalculus.CBAlg.NVComposed

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff Composed

attribute [local irreducible] EqProc.saturateE EqProc.runE Ground.gsaturate Ground.grun

/-! ## The TBox route -/

section TBox

open FrontSRIQG.NV

abbrev sT : Src C3 R2 (Fin 1) := ⟨hO, hX, hRb, ⟨[], []⟩, [], [], []⟩

theorem sT_tbox : TBoxOnly sT := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The TBox route: the composed theorem gives `0 ⊑ 1`** from the run with
the engine's order (any injective ranks). -/
theorem nv_composed_tbox (t : Tune (fun _ : Fin 1 => (0 : C3)) hIntro hRs hEncs sT)
    (hfr : Function.Injective t.fr) (hrid : Function.Injective t.rid) :
    kmEntails sT t 0 1 := by
  have hE : FEntails (fun _ : Fin 1 => (0 : C3)) sT 0 1 := by
    rw [fentails_tbox _ sT_tbox]
    intro D I hI d hA; exact (h_unsat D I hI d hA).elim
  exact (km_composed_entails sT t
    (fun _ => ⟨hfr, hrid, h_cov, h_neg, h_cg, h_ng, h_trAdm, h_enc, h_mirror,
      (fun p hp => by simp [hRb] at hp), h_card, h_inv⟩)
    (fun h => absurd sT_tbox h) (fun ⟨_, h, _⟩ => by simp at h)
    (fun ⟨_, h, _⟩ => by simp at h)).1 hE

end TBox

/-! ## The ground route -/

section GroundR

open NVNomSRI NVNomSRIDiff

abbrev sG : Src N3 N1 N3 := ⟨O, [], Rb, Ab1, S, negs, diffs⟩

theorem sG_ground : ¬ TBoxOnly sG := fun h => by simp [TBoxOnly] at h

/-- **The ground route: `nn10` with `DifferentIndividuals` is inconsistent,
and the composed readout says so** (any ranks and offer flags, the empty
ground order). -/
theorem nv_composed_ground (t : Tune nom intro rs encs sG) (hord : t.ordG = fun _ _ => False) :
    ¬ FConsistent nom sG ∧ ¬ kmConsistent sG t := by
  have H := km_composed_consistent sG t (fun h => absurd h sG_ground)
    (fun _ => ⟨rfl, Function.injective_id, cov, ncov, trAdm, enc, mirror,
      (fun _ h => by simp at h), inv, atom Ab1 rfl (by simp), src Ab1 rfl, hd,
      (by rw [hord]; exact fun _ h => h), (by rw [hord]; exact fun _ _ _ h _ => h)⟩)
  have hn : ¬ FConsistent nom sG := by
    rw [fconsistent_ground nom rfl sG_ground, nsriD_consistent_iff Function.injective_id
      (src Ab1 rfl) hd]
    exact incons1
  exact ⟨hn, fun h => hn (H.2 h)⟩

end GroundR

end ContextCalculus.CBAlg.NVComposed
