import ContextCalculus.CBAlg.SameInd
import ContextCalculus.CBAlg.NVAboxSep

/-!
# Non-vacuity of the `SameIndividual` run theorems

Probe `t1` of `NVSRIQ` with four individuals `a b c b'` = `0 1 2 3`:
`t(a, b)`, `t(b', c)`, `C(c)`, `A(a)`, `SameIndividual(b, b')`.  The
engine's quotient maps `b'` to `b`; every hypothesis of
`km_same_run_entails` holds and the run reports `A ⊑ D`.
-/

namespace ContextCalculus.CBAlg.NVSameInd

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI FrontSRIQ.NV SameInd

attribute [local irreducible] Ground.gsaturate Ground.grun

def ab4 : ABox N3 N3 (Fin 4) := ⟨[(.atom 1, 2), (.atom 0, 0)], [(.name 0, 0, 1), (.name 0, 3, 2)]⟩
def idn4 : List (Fin 4 × Fin 4 × Bool) := [(1, 3, true)]
def ρ4 : Fin 4 → Fin 4 := fun x => if x = 3 then 1 else x

theorem q4 : QuotOK ρ4 idn4 := by
  refine ⟨fun t ht _ => ?_, fun x => ?_⟩
  · simp only [idn4, List.mem_singleton] at ht; subst ht; rfl
  · by_cases h : x = 3
    · subst h; exact .single (Or.inr (by simp [idn4, ρ4]))
    · simp only [ρ4, if_neg h]; exact .refl

theorem ab4_ok : AtomicAB sRs ab4 :=
  ⟨by intro p hp; simp [ab4] at hp; rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩,
    by intro p hp; simp [ab4] at hp; rcases hp with rfl | rfl <;> simp [RoleOK]⟩

theorem ent4 : SGEntailsA sO [] sRb ab4 idn4 0 2 := by
  intro D I ind hI d hA
  obtain ⟨⟨⟨hD, -⟩, hR⟩, -⟩ := hI
  have h1 : ∀ d, gext I (.atom 0) d → gext I (.ex (.name 0) (.ex (.name 0) (.atom 1))) d :=
    hD (.sub (.atom 0) (.ex (.name 0) (.ex (.name 0) (.atom 1)))) (by simp [sO])
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e :=
    hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  obtain ⟨e, he, f, hf, hC⟩ := h1 d hA
  have htt : I.role 0 d f := hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) d e f he hf
  exact h2 d ⟨f, h3 d f htt, hC⟩

/-- **Non-vacuity of `km_same_run_entails`.** -/
theorem nv_same_run :
    PClause.bot ∈ (kmGRun (frS sIntro sO sRs (mkS sEncs)) (trAS (MK := ℕ × ℕ) (ren ρ4 ab4))
        (namesEX N3 N3) (fid _) (fid _) (fun _ => true) (fun _ => true) (fun _ _ => False)).1 ∨
      PClause.bot ∈ (kmGRun (frS sIntro sO sRs (mkS sEncs)) (trAS (MK := ℕ × ℕ) (ren ρ4 ab4))
        (namesEX N3 N3) (fid _) (fid _) (fun _ => true) (fun _ => true) (fun _ _ => False)).2
        (.inl (some (pull _ (.inl (.inl 0))))) ∨
      unitC (.cx (pull _ (.inl (.inl 2)))) ∈
        (kmGRun (frS sIntro sO sRs (mkS sEncs)) (trAS (MK := ℕ × ℕ) (ren ρ4 ab4))
        (namesEX N3 N3) (fid _) (fid _) (fun _ => true) (fun _ => true) (fun _ _ => False)).2
        (.inl (some (pull _ (.inl (.inl 0))))) :=
  (km_same_run_entails q4 (by simp [idn4]) rfl rfl s_cov s_neg s_trAdm s_enc s_mirror s_subT s_inv
    ab4_ok (fun _ h => h) (fun _ _ _ h _ => h) 0 2).1 ent4

end ContextCalculus.CBAlg.NVSameInd
