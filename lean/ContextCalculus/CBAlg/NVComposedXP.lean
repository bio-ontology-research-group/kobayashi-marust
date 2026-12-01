import ContextCalculus.CBAlg.ComposedXP

/-!
# Non-vacuity of the route for positive nominals with an ABox

The source `A ⊑ {o}`, `∃r.⊤ ⊑ C` with the ABox `B(o)`, `r(o, a)` (class
names `0 = A`, `1 = B`, `2 = C`, `3 = {o}`, `4` the fresh nominal name of
`a`; individuals `false = o`, `true = a`): a positive nominal and an ABox.
Before `routeXP` it reached the ground run with `SrcNegS` false
(`nv_old_route`); now it is on the new route (`nv_routeXP`), where both
`A ⊑ B` and `A ⊑ C` hold and need the ABox (`nv_entails`), and the
hypotheses of `fentailsX_posA` and `fconsistentX_posA` are met
(`nv_fentails_posA`, `nv_fconsistent_posA`).
-/

namespace ContextCalculus.CBAlg.NVComposedXP

open ContextCalculus.CBAlg Front FrontRIA FrontABox Composed ComposedI ComposedX FrontPosS NomNeg
  NomSRI ComposedXD ComposedXP

def s : SrcX (Fin 5) Unit Bool :=
  ⟨⟨⟨[.sub (.atom 0) (.atom 3), .sub (.ex (.name ()) .top) (.atom 2)], [], ⟨[], []⟩,
    ⟨[(.atom 1, false)], [(.name (), false, true)]⟩, [false], [], []⟩, []⟩, []⟩

def nom : Bool → Fin 5 := fun b => if b then 4 else 3

theorem nom_inj : Function.Injective nom := by
  intro a b h; cases a <;> cases b <;> simp_all [nom]

theorem outS_iff (A : Fin 5) : OutS nom [false] A ↔ A = 4 := by
  constructor
  · rintro ⟨o, ho, rfl⟩; cases o <;> simp_all [nom]
  · rintro rfl; exact ⟨true, by simp, rfl⟩

theorem hok : PosAOK nom s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [s], Or.inl (by simp [s]), ?_, ?_, ?_⟩
  · intro h
    have h0 := (h.1 _ (List.mem_cons_self ..)).2
    exact h0 ⟨false, by simp [s], rfl⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [AxFree, GFree, s, outS_iff]
  · intro p hp
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; simp [GFree, s, outS_iff]

/-- Before the new route the source went to the ground run, whose
`SrcNegS` it fails. -/
theorem nv_old_route :
    routeXD s = .xe (.xsc (.xs (.xn (.xr (.xa (.x .ground)))))) ∧
      ¬ SrcNegS nom s.src.base.S s.src.base.O s.src.base.Ab s.src.base.negs :=
  routeXD_of_posA nom hok

theorem nv_routeXP : routeXP nom s = .posA := routeXP_posA nom hok

/-- Both subsumptions hold, and each needs an assertion. -/
theorem nv_entails : FEntailsX nom s 0 1 ∧ FEntailsX nom s 0 2 := by
  constructor
  · intro D I ind hm d hA
    obtain ⟨⟨⟨⟨⟨⟨hD, -⟩, -⟩, hcas, -, -⟩, hN, -, -⟩, -⟩, -⟩ := hm
    have h1 := hD _ (List.mem_cons_self ..) d hA
    simp only [gext] at h1
    rw [(hN false (by simp [s]) d).1 h1]
    exact hcas _ (List.mem_cons_self ..)
  · intro D I ind hm d hA
    obtain ⟨⟨⟨⟨⟨⟨hD, -⟩, -⟩, -, hras, -⟩, hN, -, -⟩, -⟩, -⟩ := hm
    have h1 := hD _ (List.mem_cons_self ..) d hA
    simp only [gext] at h1
    rw [(hN false (by simp [s]) d).1 h1]
    have h2 := hD _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (ind false)
    simp only [gext] at h2
    exact h2 ⟨ind true, hras _ (List.mem_cons_self ..), trivial⟩

/-- The new route's semantics applies and agrees. -/
theorem nv_fentails_posA :
    SEntailsPS nom (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb 0 1 ∧
      SEntailsPS nom (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb 0 2 :=
  ⟨(fentailsX_posA nom nom_inj hok (by simp [s, outS_iff]) (by simp [s, outS_iff])).1 nv_entails.1,
    (fentailsX_posA nom nom_inj hok (by simp [s, outS_iff]) (by simp [s, outS_iff])).1 nv_entails.2⟩

theorem nv_fconsistent_posA :
    FConsistentX nom s ↔ SConsistentPS nom (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb :=
  fconsistentX_posA nom nom_inj hok

end ContextCalculus.CBAlg.NVComposedXP
