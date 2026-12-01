import ContextCalculus.CBAlg.PredK
import ContextCalculus.CBAlg.RedirectEq
import ContextCalculus.CBAlg.NVPosSrc

/-!
# KM's closure conditions of the positive route give `RealEOK`

`PredK.posnom_model_fullK` turns the closure conditions of a KM run state on
the positive route (`PosRunOK`: Hyper, Pred and r-Pred as KM runs them, the
ground agreement, the candidate valuations) into the realisation obligations
`Redirect.RealOK` and then into a model.  This file exports that middle step
(`realOK_of_posRun`) and composes it with `RedirectEq.realEOK_of_realOK`:

* **`realEOK_of_posRun`**: a run state meeting `PosRunOK` meets the
  obligations `RealEOK` of the model with merges, with the parent map of the
  run's tree.

So on nominal sources without number restrictions the obligations of
`RedirectEq` are derived from KM's closure conditions, exactly as far as the
positive route is; what number restrictions next to nominals add (the merges
`nx`, the equality heads in `loc`, `nn`) is what remains to be derived from
the closure of a context with equality (docs/CB-ALGORITHM-PROOF.md section
4.73).
-/

namespace ContextCalculus.CBAlg.RedirectEqPos

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.GroundReal ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.SoundB ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.RedirectEq

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **The positive route's realisation obligations from KM's closure
conditions** (the middle step of `posnom_model_fullK`). -/
theorem realOK_of_posRun {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R) : RealOK O nom R.r := by
  classical
  let G' : XB F Con Rol Ind → Prop := fun a => match a with
    | .a (.g B o) => R.G B o
    | _ => False
  have hf := ground_forestK (isG := IsGB) upB IfcB gB_ifc gB_up upB_ng R.dep R.par h.hdep R.SE
    R.core R.lt R.rk R.VB G' h.hirr (fun e he => ⟨(h.hroot e he).1, fun a ha => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
      exact (h.hroot e he).2 B o⟩) h.hV h.hinj (fun e p i h' => ifcB_lower (h.htm e p i h'))
    h.hord h.hbody h.hcl h.hps h.hcore h.hdel
  obtain ⟨hgnd, hifc, -⟩ := real_gnd_ifc R.r R.VB h.hVr R.par R.G h.hpar
    (fun e B o => (hf e).2.1 (.a (.g B o)) trivial) (fun e => (hf e).2.2) h.hgc
  refine ⟨hgnd, h.hrootC, h.hrootRo, h.hrootRi, h.hindInj, h.hchildNR, hifc, h.hnomExact,
    h.hnonRoot, fun e oc hoc t ht hb => ?_, fun e oc hoc o hb => ?_⟩
  · simp only [h.hVr] at hb ⊢
    exact loc_of_clB (h.hloc e) (hf e).1 oc hoc t ht hb
  · simp only [h.hVr] at hb ⊢
    exact inv_of_rulesB_fullK (h.hirrr e) (h.hrs e) (h.hhy e) (h.hrp e) (hf e).1 (h.hps e)
      (h.hneq e) (h.hgs e) oc hoc o hb

/-- The parent in the run's tree (itself at a root). -/
def parOf {E : Type} (R : PosRun F Con Rol Ind E) (e : E) : E :=
  match R.par e with
  | some (p, _) => p
  | none => e

/-- **`RealEOK` from KM's closure conditions on the positive route.** -/
theorem realEOK_of_posRun {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R) :
    RealEOK (O.map embE) nom (toE R.r (parOf R)) :=
  realEOK_of_realOK hO (realOK_of_posRun h) (parOf R) (fun e i hρ hf => by
    simp only [parOf, h.hpar e i hρ hf])

/-- And so the model of `RedirectEq` on such a run state. -/
theorem modelE_of_posRun {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R) :
    ModelE (toE R.r (parOf R)).interp (O.map embE) ∧
      ∀ o e, (toE R.r (parOf R)).interp.conc (nom o) e ↔ e = R.r.ind o :=
  redirectE_of_real hO (realOK_of_posRun h) (parOf R) (fun e i hρ hf => by
    simp only [parOf, h.hpar e i hρ hf])

end ContextCalculus.CBAlg.RedirectEqPos

namespace ContextCalculus.CBAlg.RedirectEqPos.NV

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.RedirectEq ContextCalculus.CBAlg.RedirectEqPos
  ContextCalculus.CBAlg.NVPosSrc ContextCalculus.CBAlg.FrontPos ContextCalculus.CBAlg.EngineLoop

/-- Non-vacuity: the run state of section 4.39 over KM's clause types for
the source `A ⊑ D` with one individual (`NVPosSrc`) meets `RealEOK`. -/
theorem nv_realEOK_posSrc : RealEOK (O.map embE) (nomC nom) (toE R.r (parOf R)) :=
  realEOK_of_posRun (fun oc hoc => tr_rshape (intro := intro) Osrc [] oc (tr_src ▸ hoc))
    nv_posRunOK_src

end ContextCalculus.CBAlg.RedirectEqPos.NV
