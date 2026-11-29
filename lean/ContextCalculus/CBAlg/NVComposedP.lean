import ContextCalculus.CBAlg.ComposedP

/-!
# Non-vacuity of the router with the positive route

The source `A ⊑ ∃r.{o}`, `∃r.{o} ⊑ B` (class names `0 = A`, `1 = B`,
`2 = {o}`, one individual `o`, every assertion already a nominal axiom) is a
positive-route source: `routeP` sends it to the positive route, where the
union's semantics is `SEntailsPS`, and the subsumption `A ⊑ B` holds.
-/

namespace ContextCalculus.CBAlg.NVComposedP

open ContextCalculus.CBAlg Front FrontRIA FrontABox Composed ComposedI FrontPosS ComposedP

def s : SrcI (Fin 3) Unit Unit :=
  ⟨⟨[.sub (.atom 0) (.ex (.name ()) (.atom 2)), .sub (.ex (.name ()) (.atom 2)) (.atom 1)], [],
    ⟨[], []⟩, ⟨[], []⟩, [()], [], []⟩, []⟩

abbrev nom : Unit → Fin 3 := fun _ => 2

theorem hp : PosRoute s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun o => ?_, by simp [s]⟩
  cases o; simp [s]

theorem nv_routeP : routeP s = .pos ∧ (FEntailsI nom s 0 1 ↔ SEntailsPS nom s.base.O s.base.Rb 0 1) ∧
    FEntailsI nom s 0 1 := by
  refine ⟨routeP_pos hp, fentailsI_posR nom hp 0 1, ?_⟩
  intro D I ind hm d hA
  have hO := hm.1.1.1.1.1
  have h1 := hO _ (List.mem_cons_self ..) d hA
  have h2 := hO _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d
  simp only [gext] at h1 h2
  exact h2 h1

end ContextCalculus.CBAlg.NVComposedP
