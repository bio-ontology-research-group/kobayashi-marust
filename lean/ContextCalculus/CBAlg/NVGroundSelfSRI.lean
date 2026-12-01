import ContextCalculus.CBAlg.GroundSelfSRI
import ContextCalculus.CBAlg.NVAboxSep
import ContextCalculus.CBAlg.ComposedXR

/-!
# Non-vacuity of Self with an ABox and an RBox

The SRIQ probe `t1` of `NVSRIQ` (`A ⊑ ∃r.∃r.B`, `∃s.B ⊑ C`, `r ⊑ s`,
`Trans(r)`, KM's automaton and marker encodings) with the Self axiom
`C ⊑ ¬∃u.Self` on the simple role `u` and the ABox `A(a)`, `u(a, a)`:
transitivity and the inclusion give `C(a)`, which contradicts the loop
`u(a, a)`.  Every hypothesis of `km_sriX_abox_run_consistent` holds and the
run's ground context holds the empty clause (`nv_sriX_abox`).

As a source of the union (`usx`) the earlier routers decline it
(`routeXA usx = .x .decline`: an RBox with individuals and Self), `routeXR`
takes it (`.selfR`), every hypothesis of the new route holds
(`nv_selfRHyp`), and the source is inconsistent (`nv_usx_inconsistent`), so
`km_composedXR_consistent` applies to it.
-/

namespace ContextCalculus.CBAlg.GroundSelfSRI.NV

set_option maxRecDepth 100000

attribute [local irreducible] Ground.gsaturate Ground.grun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI FrontSelf FrontSRIQX GroundSelf
  FrontSRIQ.NV

/-- The ABox `A(a)`, `u(a, a)`. -/
def uAb : ABox N3 N3 Unit := ⟨[(.atom 0, ())], [(.name 2, (), ())]⟩

/-- `C ⊑ ¬∃u.Self`. -/
def uXs : List (SelfAx N3 N3) := [.neg 2 (.name 2)]

theorem u_inconsistent : ¬ SGConsistentAX sO sRb uAb uXs := by
  rintro ⟨D, I, ind, ⟨⟨⟨⟨hD, -⟩, hR⟩, hca, hra, -⟩, hX⟩⟩
  have h1 : ∀ d, gext I (.atom 0) d → gext I (.ex (.name 0) (.ex (.name 0) (.atom 1))) d :=
    hD (.sub (.atom 0) (.ex (.name 0) (.ex (.name 0) (.atom 1)))) (by simp [sO])
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e :=
    hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  have hA : gext I (.atom 0) (ind ()) := hca _ (List.mem_singleton_self _)
  have hu : evalR I (.name 2) (ind ()) (ind ()) := hra _ (List.mem_singleton_self _)
  obtain ⟨e, he, f, hf, hB⟩ := h1 _ hA
  have htt : I.role 0 (ind ()) f := hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) _ e f he hf
  have hC : I.conc 2 (ind ()) := h2 _ ⟨f, h3 _ f htt, hB⟩
  exact (hX _ (List.mem_singleton_self _)) _ hC hu

theorem u_ab : AtomicAB sRs uAb :=
  ⟨by intro p hp; simp [uAb] at hp; subst hp; exact ⟨_, rfl⟩,
    by intro p hp; simp [uAb] at hp; subst hp; simp [RoleOK]⟩

theorem u_self : SelfOK sRb sRs uXs := by
  intro x hx
  simp only [uXs, List.mem_singleton] at hx; subst hx
  exact ⟨trivial, s_simple⟩

/-- **Non-vacuity of `km_sriX_abox_run_consistent`**: every hypothesis holds
and the ground context of the run holds the empty clause. -/
theorem nv_sriX_abox
    {L : List (OClause (FQ N3 N3) (MCon N3 N3 ⊕ RSym N3) (RSym N3))}
    {Af : List (GA (FQ N3 N3) (MCon N3 N3 ⊕ RSym N3) (RSym N3) Unit)}
    (hL : L = FrontSelf.elimS (trSX sIntro sO sRs (mkS sEncs) uXs)) (hAf : Af = (trAS uAb).map renA)
    (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ) (bwd fwd : FinOf (symsRG L Af) → Bool) :
    PClause.bot ∈ (kmGRun L Af (namesSX N3 N3) fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  exact u_inconsistent ((km_sriX_abox_run_consistent hL hAf s_cov s_neg s_trAdm s_enc s_mirror
    s_subT s_inv u_ab u_self (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-! ## In the router -/

open Composed ComposedI ComposedX ComposedXA ComposedXR

def usx : SrcX N3 N3 Unit := ⟨⟨⟨sO, [], sRb, uAb, [], [], []⟩, []⟩, uXs⟩

theorem usx_not_tbox : ¬ TBoxOnly usx.src.base := fun h => by
  have := h.1; simp [usx, uAb] at this

theorem nv_routeXR : routeXA usx = .x .decline ∧ routeXR usx = .selfR := by
  have hA : ¬ SelfARoute usx := fun h => by have := h.2.2.2.1; simp [usx, sRb] at this
  have hR : SelfRRoute usx :=
    ⟨by simp [usx, uXs], usx_not_tbox, rfl, rfl, rfl, rfl, rfl⟩
  have hx : routeX usx = .decline := by
    unfold routeX
    rw [if_neg (by simp [usx, uXs]), if_neg (fun h => usx_not_tbox h.1)]
  refine ⟨?_, ?_⟩
  · unfold routeXA; rw [if_neg hA, hx]
  · unfold routeXR; rw [if_neg hA, if_pos hR]

theorem nv_selfRHyp (tr : TuneR sIntro sRs sEncs usx) (hord : ∀ a b, ¬ tr.ordG a b) :
    SelfRHyp usx tr where
  cov := s_cov
  neg := s_neg
  adm := s_trAdm
  enc := s_enc
  mir := s_mirror
  subT := s_subT
  inv := s_inv
  ab := u_ab
  self := u_self
  irr a := hord a a
  trans a b _ h _ := (hord a b h).elim

theorem nv_usx_inconsistent (nom : Unit → N3) : ¬ FConsistentX nom usx := fun h =>
  u_inconsistent ((fconsistentX_selfR nom
    (⟨by simp [usx, uXs], usx_not_tbox, rfl, rfl, rfl, rfl, rfl⟩ : SelfRRoute usx)).1 h)

end ContextCalculus.CBAlg.GroundSelfSRI.NV
