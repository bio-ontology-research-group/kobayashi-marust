import ContextCalculus.KoncludeHT.QDecide

/-!
# The exact SHIQ subsumption test against OWL semantics
-/

namespace ContextCalculus.KoncludeHT

variable {cn rn inm : Nat → OWL.IRI}

/-- X-entailment of a named subsumption is OWL entailment of the translated
TBox (injective names). -/
theorem x_entails_iff_owl (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) (O : XTBox) (a b : Nat) :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.sat (.atom a) x → I.sat (.atom b) x) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  constructor
  · intro h Dm Domain _ J hJ x hx
    have := h Domain (xofOWL (cn := cn) (rn := rn) (inm := inm) J) (xofOWL_models J hJ).1 x
      (by simpa [XInterp.sat, xofOWL] using hx)
    simpa [XInterp.sat, xofOWL] using this
  · intro h D I hO x hx
    have hm := xtoOWL_model hcn hrn hinm I x hO
    obtain ⟨b', hb', hxb⟩ := @h OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hx⟩
    rw [hcn hb'] at hxb
    exact hxb

/-- **Exact SHIQ subsumption against OWL semantics.**  With the TOP
encoding of a SHIQ TBox (no role chains) and a SHIQ closure, the SHIQ search
on `A ⊓ ¬B` closes exactly when `A ⊑ B` is entailed under the OWL 2 direct
semantics. -/
theorem owl_q_subsumption_exact (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) {O : XTBox} (hch : O.chains = []) {cl : List XS}
    (hcl : XClosed (xtop O) cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple (xtop O) r)
    {a b : Nat} (ha : (⟨.atom a, false⟩ : XS) ∈ cl) (hb : (⟨.atom b, true⟩ : XS) ∈ cl) :
    QCloses (xtop O) cl (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  rw [q_subsumption_exact (xtop_sound O) (xtop_complete O) (by simp [xtop, hch]) hcl hshiq hsimple
    ha hb]
  exact x_entails_iff_owl hcn hrn hinm O a b

end ContextCalculus.KoncludeHT
