import ContextCalculus.CBAlg.ComposedXN

/-!
# Non-vacuity of the router with at-least restrictions

`nv_routeXN`: the source `A ⊑ ≥ 2 r.B`, `∃ r.B ⊑ D`, ABox `A(a)`, `¬D(a)`
(probe `s34_probes/a4`) is sent to the new route, and every hypothesis of
that route holds (`nv_atlHyp`), so `km_composedXN_consistent` speaks about
it; the source is inconsistent (`nv_xn_inconsistent`), so the published
answer is the empty clause in the run's ground context (`nv_xn_bot`).
-/

namespace ContextCalculus.CBAlg.ComposedXN.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontABox AboxSep Ground
  GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN

attribute [local irreducible] Ground.gsaturate Ground.grun

/-- `A = 0`, `B = 1`, `D = 2`; one role, one individual. -/
abbrev xs : SrcX (Fin 3) Unit Unit :=
  ⟨⟨⟨[.sub (.ex (.name ()) (.atom 1)) (.atom 2)], [.atLeast 2 (.atom 0) (.name ()) (.atom 1)],
    ⟨[], []⟩, ⟨[(.atom 0, ()), (.not (.atom 2), ())], []⟩, [], [], []⟩, []⟩, []⟩

theorem nv_atlOK : AtlOK xs :=
  ⟨rfl, by simp, fun ax hax => by simp only [List.mem_singleton] at hax; exact ⟨_, _, _, _, hax⟩,
    rfl, rfl, rfl, rfl, rfl⟩

theorem nv_routeI : routeI xs.src = .ground := by
  have h1 : ¬ (TBoxOnly xs.src.base ∧ xs.src.sames = []) := fun h => by
    have := h.1.1; simp at this
  have h2 : ¬ PosOK xs.src := fun h => by
    have := h.2.2.2.2.2 ((.not (.atom 2)), ()) (by simp)
    simp [nnf, PosC] at this
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_routeXN : routeXN xs = .atl := routeXN_atl ⟨nv_routeI, nv_atlOK⟩

variable (tn : TuneN (fun _ => false) [] xs)

/-- **Every hypothesis of the new route holds** (for any interning and any
strict ground order). -/
theorem nv_atlHyp (hirr : ∀ a, ¬ tn.ordG a a)
    (htr : ∀ a b c, tn.ordG a b → tn.ordG b c → tn.ordG a c) : AtlHyp xs tn where
  cov := by
    intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨⟨trivial, trivial⟩, trivial⟩
  neg := by intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact (trivial : True)
  cg := by
    intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial, trivial⟩
  ng := by intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩
  ab := by
    refine ⟨fun p hp => ?_, fun p hp => by simp at hp⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  irr := hirr
  trans := htr

theorem nv_xn_inconsistent : ¬ SGConsistentA xs.src.base.O xs.src.base.X ⟨[], []⟩ xs.src.base.Ab [] := by
  rintro ⟨D, I, ind, h⟩
  have hA : I.conc 0 (ind ()) := h.2.1 ((.atom 0), ()) (by simp)
  have hD : ¬ I.conc 2 (ind ()) := h.2.1 ((.not (.atom 2)), ()) (by simp)
  obtain ⟨s, -, hs⟩ := h.1.1.2 _ (List.mem_singleton_self _) (ind ()) hA
  exact hD (h.1.1.1 _ (List.mem_singleton_self _) (ind ()) ⟨s 0, (hs 0).1, (hs 0).2⟩)

/-- **The run of the new route holds the empty clause.** -/
theorem nv_xn_bot (hirr : ∀ a, ¬ tn.ordG a a)
    (htr : ∀ a b c, tn.ordG a b → tn.ordG b c → tn.ordG a c) : PClause.bot ∈ (runN xs tn).1 := by
  by_contra h
  have H := nv_atlHyp tn hirr htr
  exact nv_xn_inconsistent ((km_atl_abox_run_consistent rfl rfl nv_atlOK.2.2.1 H.cov H.neg H.cg H.ng
    H.ab H.irr H.trans).2 h)


open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN in
/-- **The composed theorem applies to `xs` with only the new route's
hypotheses** (the other routes' hypotheses are guarded by `¬ AtlRoute`),
for any tunes of the other routes; it publishes "inconsistent". -/
theorem nv_composedXN (nom : Unit → Fin 3) (ρ : Unit → Unit) (hq : RepOK ρ xs.src)
    {encs : List (Enc (Fin 3) Unit)} (t : Tune nom (fun _ => false) [] encs (renS ρ xs.src.base))
    (P : PosTune (Fin 3) Unit Unit) (tq : TuneXQ (fun _ => false) [] encs xs)
    (ta : TuneA (fun _ => false) [] xs) (tr : TuneR (fun _ => false) [] encs xs)
    (hirr : ∀ a, ¬ tn.ordG a a) (htr : ∀ a b c, tn.ordG a b → tn.ordG b c → tn.ordG a c) :
    (FConsistentX nom xs ↔ kmConsistentXN xs ρ t P tq ta tr tn) ∧
      ¬ kmConsistentXN xs ρ t P tq ta tr tn := by
  have hne : ∀ {p : Prop}, ¬ AtlRoute xs → p := fun h => absurd ⟨nv_routeI, nv_atlOK⟩ h
  have h := km_composedXN_consistent xs ρ hq t P tq ta tr tn
    (by rw [nv_routeXN]; exact fun h => RouteXN.noConfusion h) hne hne hne hne hne hne hne hne
    (fun _ => nv_atlHyp tn hirr htr)
  refine ⟨h, fun hc => nv_xn_inconsistent ?_⟩
  obtain ⟨D, I, ind, -, hm⟩ := h.2 hc
  exact ⟨D, I, ind, (fmodelX_atl nom nv_atlOK I ind).1 hm⟩

end ContextCalculus.CBAlg.ComposedXN.NV
