import ContextCalculus.CBAlg.NVCertR
import ContextCalculus.CBAlg.NVCertQ
import ContextCalculus.CBAlg.FrontCheckA

/-!
# Non-vacuity of the ABox readouts (`FrontCheckA`)

* `abR`: an ABox for the source of `NVR.nvR` with a class assertion over a
  source name (`C(a)`), one over a name outside the clause signature
  (`∃u.E(b)`, `u` and `E` extra names) and a role assertion `S(a, b)`.
  `posAB` accepts it (`nv_posAB_R`), so `front_entailsAR` applies to the
  accepted run `nvR` (`nv_front_entailsAR`), and the knowledge base is
  consistent (`nv_consistentAR`).  The same for `NVQ.nvQ` (`nv_front_entailsAQ`).
* `abBot`: an inconsistent ABox (`⊥(a)`) is refused by `posAB`
  (`nv_posAB_bot`); with it every subsumption holds (`bot_kentails`), while
  the TBox of `nvR` does not entail `C ⊑ Q` (`nv_not_entails`), so the
  consistency hypothesis of `lift_entails` is needed.
-/

namespace ContextCalculus.CBAlg.FrontCheck.NVA

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc NVR NVQ

def abR : ABoxS (Fin 8) (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  cas := [(.atom (.inl C), 0), (.ex (.nm (.inr 0)) (.atom (.inr 0)), 1)]
  ras := [(.inl S, 0, 1)]

theorem nv_posAB_R : posAB nvR.t.fi.S.toList abR = true := by decide

theorem nv_front_entailsAR :
    EntailsE nvR.t.OE C C ↔ KEntails (MR nvR) abR C C :=
  front_entailsAR nvR abR nv_frontOKR nv_posAB_R (by decide) (by decide)

theorem nv_consistentAR : ConsistentE nvR.t.OE ∧ KConsistent (MR nvR) abR :=
  front_consistentAR nvR abR nv_frontOKR nv_posAB_R

def abQ : ABoxS (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  cas := [(.atom (.inl 0), 0)]
  ras := [(.inl 0, 0, 0)]

theorem nv_front_entailsAQ :
    EntailsE nvQ.t.OE 0 0 ↔ KEntails (MQ nvQ) abQ 0 0 :=
  front_entailsAQ nvQ abQ nv_frontOKQ (by decide) (by decide) (by decide)

def abBot : ABoxS (Fin 8) (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  cas := [(.bot, 0)]
  ras := []

theorem nv_posAB_bot : posAB nvR.t.fi.S.toList abBot = false := by decide

theorem bot_kentails (A B : Fin 8) : KEntails (MR nvR) abBot A B := by
  intro D I ind _ hab
  exact absurd (hab.1 (.bot, 0) (by simp [abBot])) id

/-- The TBox of `nvR` does not entail `C ⊑ Q`: the one-element model with `C`
true and every other name and role false. -/
theorem nv_not_entails : ¬ TEntails (MR nvR) C Q := by
  intro h
  let I : DI (Fin 8) (Fin 2) Unit := ⟨fun a _ => a = C, fun _ _ _ => False⟩
  have hm : MR nvR Unit I := by
    refine ⟨⟨?_, fun R hR => by simp [nvR] at hR, fun T _ a b c hab => absurd hab id⟩,
      fun c hc => by simp [nvR] at hc⟩
    intro ax hax
    simp [nvR] at hax
    subst hax
    exact fun _ _ h => absurd h id
  exact absurd (h Unit I hm () rfl) (by decide)

end ContextCalculus.CBAlg.FrontCheck.NVA
