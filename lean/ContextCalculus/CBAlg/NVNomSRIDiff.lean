import ContextCalculus.CBAlg.NomSRIDiff
import ContextCalculus.CBAlg.NVNomSRI
import ContextCalculus.CBAlg.RawChains

/-!
# Non-vacuity of `km_nsriD_run_consistent`

Probe `nn10` of `NVNomSRI` with `DifferentIndividuals(a, b)`,
`DifferentIndividuals(b, c)`, `DifferentIndividuals(a, c)`: every hypothesis
holds; with `r(b, c)` the run's ground context holds the empty clause, and
without it the run's ground context does not, so the pairs are consistent
with the rest of the ontology (`nv_nsriD_free`).
-/

namespace ContextCalculus.CBAlg.NVNomSRIDiff

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff NVNomSRI RawChains

attribute [local irreducible] Ground.gsaturate Ground.grun

abbrev diffs : List (N3 × N3) := [(0, 1), (1, 2), (0, 2)]

theorem hd : ∀ p ∈ diffs, p.1 ≠ p.2 := by decide

variable {L : List (OClause (FQ N3 N1) (MCon N3 N1) (RSym N1))}
  {Af : List (GA (FQ N3 N1) (MCon N3 N1) (RSym N1) N3)}
  (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ)
  (bwd fwd : FinOf (symsRG L Af) → Bool)

/-- **With the pairs, `nn10` is still inconsistent and the run says so.** -/
theorem nv_nsriD_bot (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab1) :
    ¬ SConsistentND nom S O Rb Ab1 negs diffs ∧
      PClause.bot ∈ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).1 := by
  have hiff := km_nsriD_run_consistent (fr := fr) (rr := rr) (bwd := bwd) (fwd := fwd) (ordG := fun _ _ => False) hL hAf
    Function.injective_id cov ncov trAdm enc mirror (fun _ h => by simp at h) inv
    (atom Ab1 rfl (by simp)) (src Ab1 rfl) hd (fun _ h => h) (fun _ _ _ h _ => h)
  refine ⟨fun h => incons1 ((nsriD_consistent_iff Function.injective_id (src Ab1 rfl) hd).1 h), ?_⟩
  by_contra h
  exact incons1 ((nsriD_consistent_iff Function.injective_id (src Ab1 rfl) hd).1 (hiff.2 h))

/-- **Without `r(b, c)` the pairs are consistent, and the run's ground
context does not hold the empty clause.** -/
theorem nv_nsriD_free (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab2) :
    SConsistentND nom S O Rb Ab2 negs diffs ∧
      PClause.bot ∉ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).1 := by
  have hc := (nsriD_consistent_iff (Rb := Rb) Function.injective_id (src Ab2 rfl) hd).2 cons2
  exact ⟨hc, (km_nsriD_run_consistent hL hAf Function.injective_id cov ncov trAdm enc mirror
    (fun _ h => by simp at h) inv (atom Ab2 rfl (by simp)) (src Ab2 rfl) hd
    (fun _ h => h) (fun _ _ _ h _ => h)).1 hc⟩

/-! ## The raw transitivity clause on `nn10` (`RawChains`) -/

/-- **The RBox closure is a `PClosure` for KM's clauses of `nn10`.** -/
theorem nv_raw_closure :
    PClosure (PR Rb) (frB (tcN nom intro O rs negs) (mkS encs)) (trASN nom S Ab1) :=
  rbox_closure (adm_frB trAdm (fun r hr oc hoc =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))
    (fun e he => (enc e he).2) mirror) (fun _ h => by simp at h)

/-- **The raw clause `r(x,z) ∧ r(y,x) → r(y,z)` fired on the facts `r(a,b)`,
`r(b,c)`** gives the `P`-valid unit `r(a,c)`, which the guard of `¬r(a,c)`
refutes. -/
theorem nv_raw_unit :
    ValidGP (PR Rb) (frB (tcN nom intro O rs negs) (mkS encs)) (trASN nom S Ab1)
      (unitG (.r (.inl 0) (.i 0) (.i 2))) :=
  rawG_valid (S₁ := .inl 0) (S₂ := .inl 0) (b := .i 1) (by simp)
    (validGP_of (abox_valid (by simp [trASN, trAS, rsym])))
    (validGP_of (abox_valid (by simp [trASN, trAS, rsym])))

end ContextCalculus.CBAlg.NVNomSRIDiff
