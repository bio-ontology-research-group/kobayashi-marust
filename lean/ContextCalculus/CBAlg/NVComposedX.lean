import ContextCalculus.CBAlg.ComposedX
import ContextCalculus.CBAlg.NVFrontSRIQX

/-!
# Non-vacuity of the router with Self

The SRI instance with Self of `NVFrontSRIQX` (`∃t.B ⊑ C`, `Trans(t)`,
`Reflexive(r)`, `∃r.Self ⊑ C`) as a source of the union: the router sends
it to the Self route, every hypothesis of that route holds, and the source
entails `A ⊑ C`, so `km_composedX_entails` says KM's published answer of the
Self route is `A ⊑ C` (the readout of `nv_srix_entails`).
-/

namespace ContextCalculus.CBAlg.NVComposedX

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG Composed ComposedI ComposedX FrontSelf FrontSRIQX FrontSRIQ.NV FrontSRIQG.NV
  FrontSRIQX.NV

def sx : SrcX C3 R2 Unit := ⟨⟨⟨hO, [], hRb, ⟨[], []⟩, [], [], []⟩, []⟩, xXs⟩

theorem nv_routeX : routeX sx = .self := by
  have h1 : sx.selfs ≠ [] := by simp [sx, xXs]
  have h2 : TBoxOnly sx.src.base ∧ sx.src.sames = [] := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  unfold routeX
  rw [if_neg h1, if_pos h2]

theorem nv_selfHyp :
    SelfHyp (intro := hIntro) (rs := hRs) (encs := xEncs) sx ⟨fid _, fid _⟩ where
  fr := fid_inj _
  rid := fid_inj _
  cov := h_cov
  neg := h_neg
  cg := fun _ h => by cases h
  ng := fun _ h => by cases h
  tr := x_trAdm
  enc := x_enc
  mir := h_mirror
  subT := fun p hp => by simp [sx, hRb] at hp
  card := fun _ h => by cases h
  inv := h_inv
  self := x_self
  loop := ⟨_, loopOK_noCard⟩

theorem nv_fentailsX (nom : Unit → C3) : FEntailsX nom sx 0 2 :=
  (fentailsX_self nom ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ 0 2).2 x_entails

end ContextCalculus.CBAlg.NVComposedX
