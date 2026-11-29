import ContextCalculus.CBAlg.FrontSRIQXL
import ContextCalculus.CBAlg.ComposedXL
import ContextCalculus.CBAlg.NVSRIQ

/-!
# Non-vacuity of the source-level loop-role condition

A positive Self axiom together with a number restriction: `Reflexive(r)`,
`A ⊑ ∀r.C`, `Functional(s)`.  The loop roles `Lr = {r}` contain the Self
role, are closed under the (absent) inclusions and bridges, and exclude the
counted role `s`; every hypothesis of `km_sriqgx_src_entails_iff` holds and
the run reads off `A ⊑ C`.  Before this file such an input needed the
clause-level `LoopOK` as a hypothesis.

As a source of the union (`lsx`) the instance goes to the Self route
(`nv_routeXL`), meets `SelfHypS` (`nv_selfHypS`) and entails `A ⊑ C`
(`nv_fentailsXL`), so `km_composedXL_entails` applies to it.
-/

namespace ContextCalculus.CBAlg.FrontSRIQXL.NV

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontQG FrontSRIQG FrontSelf FrontSelfE FrontSRIQX EqGlobal EqRust EqProc FrontSRIQ.NV

abbrev C3 := Fin 3
abbrev R2 := Fin 2

/-- `A = 0`, `C = 2`; `r = 0` (reflexive), `s = 1` (functional). -/
def lO : List (Axiom C3 R2) := [.sub (.atom 0) (.all (.name 0) (.atom 2))]
def lX : List (CAxG C3 R2) := [.func (.name 1)]
def lXs : List (SelfAx C3 R2) := [.refl (.name 0)]
def lRs : List R2 := []
def lIntro : Concept C3 R2 → Bool := fun _ => true
def lRb : RBox (RSym R2) := ⟨[], []⟩
def lEncs : List (Enc C3 R2) := []
def lLr : RSym R2 → Prop := fun ρ => ρ = .inl 0

theorem l_simple (R : RSym R2) : Simple lRb R := simple_of _ (fun c hc _ => by simp [lRb] at hc)

theorem l_loopSrc : LoopSrc lLr lO lRs lX lXs where
  up R S h := by simp [lO] at h
  inv r h := by simp [lRs] at h
  self x hx _ := by simp only [lXs, List.mem_singleton] at hx; subst hx; rfl
  card ax hax := by
    simp only [lX, List.mem_singleton] at hax; subst hax
    simp [lLr, rsym]

theorem l_trAdm : ∀ oc ∈ trG lIntro lO lRs lX, TrAdm lEncs lRb lRs oc :=
  fun _ _ => Or.inl (fun _ _ R _ => l_simple R)

theorem l_enc : ∀ e ∈ lEncs, EncOK (trG lIntro lO lRs lX) lRb e ∧ EncAdm lRb e := by
  simp [lEncs]

theorem l_mirror : Mirror ivS lRb := ⟨fun p hp => by simp [lRb] at hp, fun c hc => by simp [lRb] at hc⟩

theorem l_card : CardSimpleG lRb lX := by
  intro ax hax
  simp only [lX, List.mem_singleton] at hax; subst hax
  exact l_simple _

theorem l_inv : InvBridged lRb lRs := fun r h => by simp [rbRoles, lRb] at h

theorem l_cg : ∀ ax ∈ lX, CovG lRs ax := by
  intro ax hax; simp only [lX, List.mem_singleton] at hax; subst hax; simp [CovG, RoleOK]

theorem l_ng : ∀ ax ∈ lX, NegG lIntro ax := by
  intro ax hax; simp only [lX, List.mem_singleton] at hax; subst hax; simp [NegG]

theorem l_cov : Covers lO lRs := by
  intro ax hax
  simp only [lO, List.mem_singleton] at hax; subst hax; simp [nnf, ConOK, RoleOK]

theorem l_neg : NegCover lIntro lO := by
  intro ax hax
  simp only [lO, List.mem_singleton] at hax; subst hax; simp [nnf, Front.NegOK]

theorem l_self : SelfOK lRb lRs lXs := by
  intro x hx
  simp only [lXs, List.mem_singleton] at hx; subst hx
  exact ⟨trivial, l_simple _⟩

theorem l_entails : SGXEntails lO lX lRb lXs 0 2 := by
  intro D I hI d hA
  have hO := hI.1.1.1 _ (List.mem_singleton_self _)
  have hr : SelfHolds I (.refl (.name 0)) := hI.2 _ (List.mem_singleton_self _)
  exact hO d hA d (hr d)

attribute [local irreducible] saturateE runE

/-- **Non-vacuity of `km_sriqgx_src_entails_iff`**: a reflexive role next to
a functional role; the run reads off `A ⊑ C`. -/
theorem nv_sriqgx_src_entails :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimGX lIntro lO lRs lX lEncs lXs)
        (symsGX lIntro lO lRs lX lEncs lXs)) (fid _) (fid _))
        (.inl (some (gxname lIntro lO lRs lX lEncs lXs 0))) ∨
      unitG (.p (.c (gxname lIntro lO lRs lX lEncs lXs 2)) none) ∈
        saturateE (rustSetupE (finLE (elimGX lIntro lO lRs lX lEncs lXs)
          (symsGX lIntro lO lRs lX lEncs lXs)) (fid _) (fid _))
          (.inl (some (gxname lIntro lO lRs lX lEncs lXs 0))) :=
  (km_sriqgx_src_entails_iff l_loopSrc (fid_inj _) (fid_inj _) l_cov l_neg l_cg l_ng l_trAdm l_enc
    l_mirror (fun p hp => by simp [lRb] at hp) l_card l_inv l_self 0 2).2 l_entails

/-! ## In the router -/

open Composed ComposedI ComposedX ComposedXL

def lsx : SrcX C3 R2 Unit := ⟨⟨⟨lO, lX, lRb, ⟨[], []⟩, [], [], []⟩, []⟩, lXs⟩

theorem nv_routeXL : routeX lsx = .self := by
  have h1 : lsx.selfs ≠ [] := by simp [lsx, lXs]
  have h2 : TBoxOnly lsx.src.base ∧ lsx.src.sames = [] := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  unfold routeX
  rw [if_neg h1, if_pos h2]

theorem nv_selfHypS :
    SelfHypS (intro := lIntro) (rs := lRs) (encs := lEncs) lsx ⟨fid _, fid _⟩ where
  fr := fid_inj _
  rid := fid_inj _
  cov := l_cov
  neg := l_neg
  cg := l_cg
  ng := l_ng
  tr := l_trAdm
  enc := l_enc
  mir := l_mirror
  subT := fun p hp => by simp [lsx, lRb] at hp
  card := l_card
  inv := l_inv
  self := l_self
  loop := ⟨lLr, l_loopSrc⟩

theorem nv_fentailsXL (nom : Unit → C3) : FEntailsX nom lsx 0 2 :=
  (fentailsX_self nom ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ 0 2).2 l_entails

end ContextCalculus.CBAlg.FrontSRIQXL.NV
