import ContextCalculus.CBAlg.FrontSelfNG
import ContextCalculus.CBAlg.NVFrontSelfN
import ContextCalculus.CBAlg.NVFrontSelfNQ

/-!
# Non-vacuity of `FrontSelfNA` and `FrontSelfNG`

* `front_entailsAS`: the witness of `NVFrontSelfN` with the ABox `A(a)`
  (positive), so every hypothesis holds.
* `front_entailsQS`, `front_entailsNS`: the witness of `NVFrontSelfNQ`
  (`A ⊑ ∃r.Self`, `Functional(r)`) as a `FrontCheckQ` and a `FrontCheckN`
  input with no number constraint; `frontOKQ` and `frontOKN` accept it.
-/

namespace ContextCalculus.CBAlg.FrontSelfNG.NV

open ContextCalculus.CBAlg EqGlobal FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontSelfNQ FrontSelfNA
  FrontCheck

def Ab : ABoxS (Fin 3) (Fin 1) Empty Empty Unit := ⟨[(.atom (.inl 0), ())], []⟩

theorem nv_front_entailsAS (B : Fin 3) (hB : ∀ R ∈ FrontSelfN.NV.Rs, FrontSelfN.NV.σ R ≠ B) :
    Entails FrontSelfN.NV.E 0 B ↔
      KEntails (MS FrontSelfN.NV.σ FrontSelfN.NV.Rs FrontSelfN.NV.nvS.S.toList) Ab 0 B :=
  front_entailsAS FrontSelfN.NV.nvS Ab FrontSelfN.NV.nv_frontOK FrontSelfN.NV.nv_pru FrontSelfN.NV.nv_O
    FrontSelfN.NV.nv_loopOK FrontSelfN.NV.nv_psi FrontSelfN.NV.nv_h₁ FrontSelfN.NV.nv_h₂
    (by decide) rfl rfl (by decide) hB

def xq : FInQ (Fin 1) (Fin 3) (Fin 2) := ⟨FrontSelfNQ.NV.nvQ, []⟩
def xn : FInN (Fin 1) (Fin 3) (Fin 2) :=
  { t := FrontSelfNQ.NV.nvQ, Ln := [], Lg := [], gtab := fun _ => none, gpath := [] }

theorem nv_frontOKQ : frontOKQ xq = true := by decide +kernel
theorem nv_frontOKN : frontOKN xn [] = true := by decide +kernel

open FrontSelfNQ.NV in
theorem nv_front_entailsQS (B : Fin 3) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O 0 B ↔
      TEntails (fun _ I => DModelQ (selfDI σ Rs I) xq.t.fi.S.toList xq.t.Fs xq.t.Ts xq.Lq) 0 B :=
  front_entailsQS nv_loopOK.inj
    (fun oc hoc a ha R hR => nv_loopOK.roles _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha R hR)
    (fun oc hoc a ha c hc => nv_loopOK.fresh _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha c hc)
    xq nv_frontOKQ rfl rfl rfl (by decide) rfl rfl (by decide) hB

open FrontSelfNQ.NV in
theorem nv_front_entailsNS (B : Fin 3) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    SEntailsE O 0 B ↔
      TEntails (fun _ I => DModelN (selfDI σ Rs I) xn.t.fi.S.toList xn.t.Fs xn.t.Ts xn.Ln xn.Lg) 0 B :=
  front_entailsNS nv_loopOK.inj
    (fun oc hoc a ha R hR => nv_loopOK.roles _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha R hR)
    (fun oc hoc a ha c hc => nv_loopOK.fresh _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha c hc)
    xn nv_frontOKN rfl rfl rfl (by decide) rfl rfl (by decide) hB

end ContextCalculus.CBAlg.FrontSelfNG.NV
