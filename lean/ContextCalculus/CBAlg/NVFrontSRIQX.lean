import ContextCalculus.CBAlg.FrontSRIQX
import ContextCalculus.CBAlg.NVSRIQ

/-!
# Non-vacuity of SRIQ with Self

Both instances extend the SRIQ instance of `NVSRIQ` (`∃t.B ⊑ C`, `Trans(t)`
and its mirror, KM's `__trans__` families, bridges for both roles).

* `nv_srix_entails` (no number restrictions, every role a loop role):
  `Reflexive(r)` and `∃r.Self ⊑ C` on the simple role `r`; `A ⊑ C` holds,
  so one run of the engine instance derives it (`km_srix_entails_iff`).
* `nv_sriqgx_neg_unsat` (number restrictions on `r⁻`, a negative Self
  axiom `Irreflexive(r)`): every hypothesis of `km_sriqgx_neg_unsat_iff`
  holds and the query context of `A` holds the empty clause.
-/

namespace ContextCalculus.CBAlg.FrontSRIQX.NV

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontQG FrontSRIQG FrontSelf FrontSelfE EqGlobal EqRust EqProc FrontSRIQ.NV FrontSRIQG.NV

theorem r_simple : Simple hRb (.inl 1) :=
  simple_of _ (fun c hc hs => by
    have := subR_noin (Rb := hRb) (by simp [hRb]) hs
    simp only [hRb, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases this)

/-! ## SRI with positive Self -/

def xEncs : List (Enc C3 R2) := [.trans [] [.inl 1] [qn F2] (.inl 0)]
def xXs : List (SelfAx C3 R2) := [.refl (.name 1), .sup (.name 1) 2]

theorem x_trAdm : ∀ oc ∈ trG hIntro hO hRs [], TrAdm xEncs hRb hRs oc := by
  intro oc hoc
  simp only [trG, Front.tr, hO, hRs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    axClauses, nnf, defs, bridges, List.mem_append, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, List.nil_append, List.cons_append] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inl ⟨_, List.mem_cons_self .., rfl⟩)
    | exact Or.inr (Or.inr (Or.inr ⟨_, rfl, fun _ _ V _ => all_hrs V⟩))
    | (refine Or.inl (fun a ha R hR => ?_)
       simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at ha
       subst ha; simp [roleOf, cx'] at hR)

theorem x_enc : ∀ e ∈ xEncs, EncOK (trG hIntro hO hRs []) hRb e ∧ EncAdm hRb e := by
  intro e he
  simp only [xEncs, List.mem_singleton] at he
  subst he
  refine ⟨⟨?_, by simp [hRb]⟩, hletW⟩
  simp [trG, Front.tr, hO, axClauses, defs, nnf, consumer, onX, onZ, ratom, cx', F2, qn]

theorem x_self : SelfOK hRb hRs xXs := by
  intro x hx
  simp only [xXs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨trivial, r_simple⟩

theorem x_entails : SGXEntails hO [] hRb xXs 0 2 := by
  intro D I hI d _
  have h1 : SelfHolds I (.refl (.name 1)) := hI.2 _ (by simp [xXs])
  have h2 : SelfHolds I (.sup (.name 1) 2) := hI.2 _ (by simp [xXs])
  exact h2 d (h1 d)

attribute [local irreducible] saturateE runE

/-- **Non-vacuity of `km_srix_entails_iff`**: SRI with a reflexive role
and a Self axiom; the run reads off `A ⊑ C`. -/
theorem nv_srix_entails :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimGX hIntro hO hRs [] xEncs xXs)
        (symsGX hIntro hO hRs [] xEncs xXs)) (fid _) (fid _))
        (.inl (some (gxname hIntro hO hRs [] xEncs xXs 0))) ∨
      unitG (.p (.c (gxname hIntro hO hRs [] xEncs xXs 2)) none) ∈
        saturateE (rustSetupE (finLE (elimGX hIntro hO hRs [] xEncs xXs)
          (symsGX hIntro hO hRs [] xEncs xXs)) (fid _) (fid _))
          (.inl (some (gxname hIntro hO hRs [] xEncs xXs 0))) :=
  (km_srix_entails_iff (fid_inj _) (fid_inj _) h_cov h_neg x_trAdm x_enc h_mirror
    (fun p hp => by simp [hRb] at hp) h_inv x_self 0 2).2 x_entails

/-! ## SRIQ with a negative Self axiom -/

def nXs : List (SelfAx C3 R2) := [.irr (.name 1)]

theorem n_self : SelfOK hRb hRs nXs := by
  intro x hx
  simp only [nXs, List.mem_singleton] at hx
  subst hx; exact ⟨trivial, r_simple⟩

theorem n_neg : ∀ x ∈ nXs, x.Neg := by
  intro x hx; simp only [nXs, List.mem_singleton] at hx; subst hx; trivial

theorem n_unsat : SGXUnsat hO hX hRb nXs 0 := fun D I hI => h_unsat D I hI.1

/-- **Non-vacuity of `km_sriqgx_neg_unsat_iff`.** -/
theorem nv_sriqgx_neg_unsat :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimGX hIntro hO hRs hX hEncs nXs)
      (symsGX hIntro hO hRs hX hEncs nXs)) (fid _) (fid _))
      (.inl (some (gxname hIntro hO hRs hX hEncs nXs 0))) :=
  (km_sriqgx_neg_unsat_iff n_neg (fid_inj _) (fid_inj _) h_cov h_neg h_cg h_ng h_trAdm h_enc h_mirror
    (fun p hp => by simp [hRb] at hp) h_card h_inv n_self 0).2 n_unsat

end ContextCalculus.CBAlg.FrontSRIQX.NV
