import ContextCalculus.CBAlg.FrontSRIQXQ
import ContextCalculus.CBAlg.NVSRIQ
import ContextCalculus.CBAlg.FrontSRIQXL
import ContextCalculus.CBAlg.ComposedXQ

/-!
# Non-vacuity of SRIQ with Self and number restrictions on a loop role

`Reflexive(r)`, `Functional(r)`, `A ⊑ ∃r.C`: the only `r`-successor of an
element is the element itself, so `A ⊑ C`.  The counted role `r` has loops,
so neither the clause-level `LoopOK` nor the source-level `LoopSrc` holds
(`nv_not_loopSrc`), and `km_sriqgx_entails_iff` does not apply.  Every
hypothesis of `km_sriqgxq_entails_iff` holds and the run reads off
`A ⊑ C` (`nv_sriqgxq_entails`).  This is the shape of probe
`s30_probes/l8`.

As a source of the union (`qsx`) the instance goes to the Self route
(`nv_routeXQ`), meets `SelfHypQ` (`nv_selfHypQ`) but not `SelfHypS`
(`nv_not_selfHypS`), and entails `A ⊑ C` (`nv_fentailsXQ`), so
`km_composedXQ_entails` applies to it and `km_composedXL_entails` does not.
-/

namespace ContextCalculus.CBAlg.FrontSRIQXQ.NV

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontQG FrontSRIQG FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL FrontSelfQ EqGlobal EqRust EqProc
  FrontSRIQ.NV

abbrev C3 := Fin 3
abbrev R1 := Fin 1

/-- `A = 0`, `C = 2`; `r = 0`, reflexive and functional. -/
def qO : List (Axiom C3 R1) := [.sub (.atom 0) (.ex (.name 0) (.atom 2))]
def qX : List (CAxG C3 R1) := [.func (.name 0)]
def qXs : List (SelfAx C3 R1) := [.refl (.name 0)]
def qRs : List R1 := []
def qIntro : Concept C3 R1 → Bool := fun _ => true
def qRb : RBox (RSym R1) := ⟨[], []⟩
def qEncs : List (Enc C3 R1) := []

theorem q_simple (R : RSym R1) : Simple qRb R := simple_of _ (fun c hc _ => by simp [qRb] at hc)

theorem q_trAdm : ∀ oc ∈ trG qIntro qO qRs qX, TrAdm qEncs qRb qRs oc :=
  fun _ _ => Or.inl (fun _ _ R _ => q_simple R)

theorem q_enc : ∀ e ∈ qEncs, EncOK (trG qIntro qO qRs qX) qRb e ∧ EncAdm qRb e := by
  simp [qEncs]

theorem q_mirror : Mirror ivS qRb := ⟨fun p hp => by simp [qRb] at hp, fun c hc => by simp [qRb] at hc⟩

theorem q_card : CardSimpleG qRb qX := by
  intro ax hax
  simp only [qX, List.mem_singleton] at hax; subst hax
  exact q_simple _

theorem q_inv : InvBridged qRb qRs := fun r h => by simp [rbRoles, qRb] at h

theorem q_cg : ∀ ax ∈ qX, CovG qRs ax := by
  intro ax hax; simp only [qX, List.mem_singleton] at hax; subst hax; simp [CovG, RoleOK]

theorem q_ng : ∀ ax ∈ qX, NegG qIntro ax := by
  intro ax hax; simp only [qX, List.mem_singleton] at hax; subst hax; simp [NegG]

theorem q_cov : Covers qO qRs := by
  intro ax hax
  simp only [qO, List.mem_singleton] at hax; subst hax; simp [nnf, ConOK, RoleOK]

theorem q_neg : NegCover qIntro qO := by
  intro ax hax
  simp only [qO, List.mem_singleton] at hax; subst hax; simp [nnf, Front.NegOK]

theorem q_self : SelfOK qRb qRs qXs := by
  intro x hx
  simp only [qXs, List.mem_singleton] at hx; subst hx
  exact ⟨trivial, q_simple _⟩

theorem q_entails : SGXEntails qO qX qRb qXs 0 2 := by
  intro D I hI d hA
  have hO := hI.1.1.1 _ (List.mem_singleton_self _)
  have hf : GHolds I (.func (.name 0)) := hI.1.1.2 _ (List.mem_singleton_self _)
  have hr : SelfHolds I (.refl (.name 0)) := hI.2 _ (List.mem_singleton_self _)
  obtain ⟨e, he, hC⟩ := hO d hA
  have : e = d := hf d e d he (hr d)
  subst this
  exact hC

/-- The counted role is the Self role: no loop-role set exists. -/
theorem nv_not_loopSrc (Lr : RSym R1 → Prop) : ¬ LoopSrc Lr qO qRs qX qXs := by
  intro h
  have h1 := h.self (.refl (.name 0)) (List.mem_singleton_self _) (by simp [SelfAx.Neg])
  have h2 := h.card (.func (.name 0)) (List.mem_singleton_self _)
  exact h2 h1

attribute [local irreducible] saturateE runE

/-- **Non-vacuity of `km_sriqgxq_entails_iff`**: a reflexive functional
role; the run reads off `A ⊑ C`. -/
theorem nv_sriqgxq_entails :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimGXQ qIntro qO qRs qX qEncs qXs)
        (symsGXQ qIntro qO qRs qX qEncs qXs)) (fid _) (fid _))
        (.inl (some (gxqname qIntro qO qRs qX qEncs qXs 0))) ∨
      unitG (.p (.c (gxqname qIntro qO qRs qX qEncs qXs 2)) none) ∈
        saturateE (rustSetupE (finLE (elimGXQ qIntro qO qRs qX qEncs qXs)
          (symsGXQ qIntro qO qRs qX qEncs qXs)) (fid _) (fid _))
          (.inl (some (gxqname qIntro qO qRs qX qEncs qXs 0))) :=
  (km_sriqgxq_entails_iff (fid_inj _) (fid_inj _) q_cov q_neg q_cg q_ng q_trAdm q_enc
    q_mirror (fun p hp => by simp [qRb] at hp) q_card q_inv q_self 0 2).2 q_entails

/-! ## In the router -/

open Composed ComposedI ComposedX ComposedXL ComposedXA ComposedXQ

def qsx : SrcX C3 R1 Unit := ⟨⟨⟨qO, qX, qRb, ⟨[], []⟩, [], [], []⟩, []⟩, qXs⟩

theorem nv_routeXQ : routeX qsx = .self ∧ routeXA qsx = .x .self := by
  have h1 : qsx.selfs ≠ [] := by simp [qsx, qXs]
  have h2 : TBoxOnly qsx.src.base ∧ qsx.src.sames = [] := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have hr : routeX qsx = .self := by unfold routeX; rw [if_neg h1, if_pos h2]
  refine ⟨hr, ?_⟩
  rw [routeXA_x (fun h => h.2.1 h2.1), hr]

theorem nv_selfHypQ :
    SelfHypQ (intro := qIntro) (rs := qRs) (encs := qEncs) qsx ⟨fid _, fid _⟩ where
  fr := fid_inj _
  rid := fid_inj _
  cov := q_cov
  neg := q_neg
  cg := q_cg
  ng := q_ng
  tr := q_trAdm
  enc := q_enc
  mir := q_mirror
  subT := fun p hp => by simp [qsx, qRb] at hp
  card := q_card
  inv := q_inv
  self := q_self

theorem nv_not_selfHypS (tx : TuneX qIntro qRs qEncs qsx) :
    ¬ SelfHypS (intro := qIntro) (rs := qRs) (encs := qEncs) qsx tx :=
  fun H => let ⟨Lr, hL⟩ := H.loop; nv_not_loopSrc Lr hL

theorem nv_fentailsXQ (nom : Unit → C3) : FEntailsX nom qsx 0 2 :=
  (fentailsX_self nom ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ 0 2).2 q_entails

end ContextCalculus.CBAlg.FrontSRIQXQ.NV
