import ContextCalculus.CBAlg.ComposedXC
import ContextCalculus.CBAlg.NVAtLeastSRIC

/-!
# Non-vacuity of the route for complex class assertions without number restrictions

The source of `AtLeastSRIC.NV` without its at-least restriction: the SRIQ
TBox and RBox of `FrontSRIQ.NV` (`Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`, …) with the
ABox `t(a, b)`, `(∃t.C)(b)`, `(¬D)(a)`, inconsistent through the
transitivity of `t`.

* `nv_gcRoute`, `nv_old_route`: the router used to send it to the ground run
  with `AtomicAB` false; now `routeXC` sends it to `.gc`.
* `nv_atlSCHyp0`: every hypothesis of the route holds for any interning and
  strict ground order.
* `nv_gc_incons`, `nv_gc_bot`: the source is inconsistent and KM's ground run
  holds the empty clause.
* `nv_composedXC`: the composed theorem applies with only the new route's
  hypothesis (the others are guarded by `¬ GcRoute`).
-/

namespace ContextCalculus.CBAlg.ComposedXC.NV

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

attribute [local irreducible] Ground.gsaturate Ground.grun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround AtLeastSRI FrontSRIQ.NV
  AtLeastSRI.NV AtLeastSRIC AtLeastSRIC.NV Composed ComposedI ComposedP ComposedX ComposedXSC
  ComposedXP ComposedXD

def xc : SrcX N3 N3 (Fin 2) := ⟨⟨⟨sO, [], sRb, kAb, [], [], []⟩, []⟩, []⟩

theorem nv_routeI : routeI xc.src = .ground := by
  have h1 : ¬ (TBoxOnly xc.src.base ∧ xc.src.sames = []) := fun h => by
    have := h.1.1; simp [xc, kAb] at this
  have h2 : ¬ PosOK xc.src := fun h => by
    have := h.2.2.2.2.2 (.not (.atom 2), 0) (by simp [xc, kAb])
    simp [nnf, PosC] at this
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_gcRoute : GcRoute xc := by
  refine ⟨nv_routeI, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  obtain ⟨A, hA⟩ := h (.ex (.name 0) (.atom 1), 1) (by simp [xc, kAb])
  cases hA

/-- Before: the ground run, whose `AtomicAB` fails. -/
theorem nv_old_route (nom : Fin 2 → N3) :
    routeXP nom xc = .xd (.xe (.xsc (.xs (.xn (.xr (.xa (.x .ground))))))) ∧ ¬ AtomicAB sRs xc.src.base.Ab :=
  routeXP_of_gc nom nv_gcRoute

theorem nv_routeXC (nom : Fin 2 → N3) : routeXC nom xc = .gc := routeXC_gc nom nv_gcRoute

theorem trG0 : trG sIntro sO sRs ([] : List (CAxG N3 N3)) = Front.tr sIntro sO sRs := by
  simp [trG]

theorem k0_trAdm : ∀ oc ∈ trGA sIntro sO sRs ([] : List (CAxG N3 N3)) kAb, TrAdm sEncs sRb sRs oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · rw [trG0] at h; exact s_trAdm oc h
  · exact k_trAdm oc (List.mem_append_right _ h)

theorem k0_enc : ∀ e ∈ sEncs, EncOK (trGA sIntro sO sRs ([] : List (CAxG N3 N3)) kAb) sRb e ∧
    EncAdm sRb e :=
  fun e he => ⟨encOK_mono (fun _ hc => List.mem_append_left _ (by rw [trG0]; exact hc)) (s_enc e he).1,
    (s_enc e he).2⟩

variable (tc : TuneSC sIntro sRs sEncs xc)

/-- **Every hypothesis of the route holds.** -/
theorem nv_atlSCHyp0 (hirr : ∀ a, ¬ tc.ordG a a)
    (htr : ∀ a b c, tc.ordG a b → tc.ordG b c → tc.ordG a c) : AtlSCHyp xc tc :=
  ⟨s_cov, s_neg, (fun _ h => by cases h), (fun _ h => by cases h), k0_trAdm, k0_enc, s_mirror, s_subT,
    s_inv, k_ab, hirr, htr⟩

/-- **The source is inconsistent** (through `Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`). -/
theorem nv_gc_incons : ¬ SGConsistentA sO [] sRb kAb [] := by
  rintro ⟨D, I, ind, ⟨⟨⟨hD, -⟩, hR⟩, hcas, hras, -⟩⟩
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e :=
    hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  have hb := hcas (.ex (.name 0) (.atom 1), 1) (by simp [kAb])
  have ha := hcas (.not (.atom 2), 0) (by simp [kAb])
  have hab := hras (.name 0, 0, 1) (by simp [kAb])
  obtain ⟨f, hf, hC⟩ := hb
  have htt : I.role 0 (ind 0) f :=
    hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) (ind 0) (ind 1) f hab hf
  exact ha (h2 _ ⟨f, h3 _ _ htt, hC⟩)

/-- **KM's ground run on the route's clauses holds the empty clause.** -/
theorem nv_gc_bot :
    PClause.bot ∈ (kmGRun (dropNe (kmSGA sIntro sO sRs ([] : List (CAxG N3 N3)) kAb (mkS sEncs)))
      (trAS (MK := ℕ × ℕ) kAb) (namesEX N3 N3) (fun _ => 0) (fun _ => 0) (fun _ => true)
      (fun _ => true) (fun _ _ => False)).1 := by
  by_contra hb
  exact nv_gc_incons ((km_atlSC_abox_run_consistent rfl rfl (fun _ h => by cases h) s_cov s_neg
    (fun _ h => by cases h) (fun _ h => by cases h) k0_trAdm k0_enc s_mirror s_subT s_inv k_ab
    (fun _ h => h) (fun _ _ _ h _ => h)).2 hb)

open FrontPos FrontPosS EqRust EqProc ComposedXQ ComposedXA ComposedXR ComposedXN ComposedXS
  GroundEqRoute ComposedXL NomNeg in
/-- **The composed theorem applies to `xc` with only the new route's
hypotheses**, for any tunes of the other routes. -/
theorem nv_composedXC (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2) (hq : RepOK ρ xc.src)
    (t : Tune nom sIntro sRs sEncs (renS ρ xc.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xc) (ta : TuneA sIntro sRs xc) (tr : TuneR sIntro sRs sEncs xc)
    (tn : TuneN sIntro sRs xc) (ts : TuneS sIntro sRs sEncs xc) (te : TuneXE sIntro sRs xc)
    (hirr : ∀ a, ¬ tc.ordG a a) (htr : ∀ a b c, tc.ordG a b → tc.ordG b c → tc.ordG a c) :
    (FConsistentX nom xc ↔ kmConsistentXC xc ρ t P tq ta tr tn ts tc te) ∧ ¬ FConsistentX nom xc := by
  have hne : ∀ {p : Prop}, ¬ GcRoute xc → p := fun h => absurd nv_gcRoute h
  refine ⟨km_composedXC_consistent xc ρ hq t P tq ta tr tn ts tc te hne hne hne hne hne hne hne hne
    hne hne hne hne hne hne hne hne hne hne (fun _ => nv_atlSCHyp0 tc hirr htr), ?_⟩
  rw [fconsistentX_gc nom nv_gcRoute.2]
  exact nv_gc_incons

end ContextCalculus.CBAlg.ComposedXC.NV
