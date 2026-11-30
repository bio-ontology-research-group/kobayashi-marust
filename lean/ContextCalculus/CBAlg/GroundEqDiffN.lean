import ContextCalculus.CBAlg.GroundEqDiffC
import ContextCalculus.CBAlg.GroundEqRunN
import ContextCalculus.CBAlg.GroundEqRouteN

/-!
# `DifferentIndividuals` with merged individuals: no run condition

`GroundEqDiffK` reads the `.eqD` answers off KM's run *with* the ground
clauses `a ≈ b → ⊥` of the `DifferentIndividuals` pairs (`ksatD`), but
only under the run condition `NoIndK` (KM's run merges no individuals).
Here the condition goes:

* **Soundness relative to the pairs.** `SatK`: a clause true in one
  interpretation; `*_satD`: KM's ground rules preserve truth in one model of
  the ontology and the ABox (pointwise versions of `GroundEqSound`).
  `ValidKD O A Dc c`: `c` holds in every model of `O, A` in which the
  clauses `Dc` hold; `vinv_runKD`: every clause of KM's run with `Dc` is
  `ValidKD`.
* **The invariants on the run with `Dc`**: `shInv_runKD`, `kinv_runKD`,
  `jinv_runKD`; `ksatD_fixed` (termination), `fixK_of_fixD` (a fixed point
  of `roundKD` is one of `roundK`, so the closure lemmas of `GroundEqRun`
  apply).
* **The merged model keeps the pairs apart.** `km_eq_modelND`: the model
  of `GroundEqModelN.km_eq_modelN` also satisfies every body-free clause of
  the state whose literals are equations between individuals; the
  `a ≈ b → ⊥` clauses are such clauses (`valK nf J` makes `a ≈ b` true iff
  `nf a = nf b`, and the individuals denote their representatives).
* **`km_eqD_run_consistent_iffN`**: KM's run with `Dc` decides consistency
  of the ontology, the ABox and the pairs, with no hypothesis on the run;
  `kmKD_consistent_iffN`, `kmKD_entails_iff` (query contexts) for KM's
  setup `kmK`; the source theorems `km_eqDN_consistent_iff`,
  `km_eqDN_entails_iff` (`.eqD`) and `km_eqDCN_consistent_iff`,
  `km_eqDCN_entails_iff` (`.eqDC`) under `TuneOKN`, no `NoIndK`.
-/

namespace ContextCalculus.CBAlg.GroundEqDiffN

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound GroundEqRun
  GroundEqDiffRun GroundEqN GroundEqNK GroundEqNBody GroundEqJust GroundEqNOwner GroundEqModelN
  GroundEqRunN

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-! ## Rule soundness in one model -/

section SatD

variable {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} (tr : GT F Ind → ℕ)
  {D : Type} {I : Interp F Con Rol D} {ind : Ind → D}

/-- A ground clause true in one interpretation. -/
abbrev SatK (I : Interp F Con Rol D) (ind : Ind → D) (c : KC F Con Rol Ind) : Prop :=
  c.sat (holdsK I ind)

/-- Eq of `s ≈ t` into the equation `s ≈ u`. -/
theorem supPK_satD {c₀ c : KC F Con Rol Ind} {s t u : GT F Ind} (h₀ : SatK I ind c₀)
    (h : SatK I ind c) (hst : KA.e s t ∈ c₀.pos) (hsu : KA.e s u ∈ c.pos) :
    SatK I ind (supPK tr c₀ c s t u) := by
  classical
  intro hneg
  obtain ⟨x, hx, hxt⟩ := h₀ (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    obtain ⟨y, hy, hyt⟩ := h (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hye : y = .e s u
    · subst hye
      refine ⟨oriK tr t u, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      rw [holdsK_oriK]
      exact (hxt : evG I ind s = evG I ind t).symm.trans hyt
    · exact ⟨y, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hye, hy⟩)),
        hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

/-- Eq of `s ≈ t` into the inequation `s ≉ u`. -/
theorem supNK_satD {c₀ c : KC F Con Rol Ind} {s t u : GT F Ind} (h₀ : SatK I ind c₀)
    (h : SatK I ind c) (hst : KA.e s t ∈ c₀.pos) :
    SatK I ind (supNK tr c₀ c s t u) := by
  classical
  intro hneg
  obtain ⟨x, hx, hxt⟩ := h₀ (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    have hst' : evG I ind s = evG I ind t := hxt
    obtain ⟨y, hy, hyt⟩ := h (fun b hb => by
      by_cases hbe : b = .e s u
      · subst hbe
        show evG I ind s = evG I ind u
        by_cases hut : u = t
        · rw [hut]; exact hst'
        · have := hneg (oriK tr t u) (Finset.mem_union_right _ (by
            simp only [if_neg hut]; exact Finset.mem_insert_self _ _))
          rw [holdsK_oriK] at this
          exact hst'.trans this
      · refine hneg b (Finset.mem_union_right _ ?_)
        split_ifs
        · exact Finset.mem_erase.2 ⟨hbe, hb⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbe, hb⟩))
    exact ⟨y, Finset.mem_union_right _ hy, hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

/-- Factor. -/
theorem factK_satD {c : KC F Con Rol Ind} {s t t' : GT F Ind} (h : SatK I ind c)
    (ht' : KA.e s t' ∈ c.pos) (hne : t' ≠ t) : SatK I ind (factK tr c s t t') := by
  classical
  intro hneg
  have htt : evG I ind t = evG I ind t' := by
    have := hneg (oriK tr t t') (Finset.mem_insert_self _ _)
    rwa [holdsK_oriK] at this
  obtain ⟨x, hx, hxt⟩ := h (fun b hb => hneg b (Finset.mem_insert_of_mem hb))
  by_cases hxe : x = .e s t
  · subst hxe
    refine ⟨.e s t', Finset.mem_erase.2 ⟨fun he => hne (by cases he; rfl), ht'⟩, ?_⟩
    exact (hxt : evG I ind s = evG I ind t).trans htt
  · exact ⟨x, Finset.mem_erase.2 ⟨hxe, hx⟩, hxt⟩

/-- Eq of `s ≈ t` into an atom. -/
theorem supRK_satD {c₀ c : KC F Con Rol Ind} {s t : GT F Ind} {x : GA F Con Rol Ind}
    (h₀ : SatK I ind c₀) (h : SatK I ind c) (hx : KA.a x ∈ c.pos) :
    SatK I ind (supRK c₀ c s t x) := by
  classical
  intro hneg
  obtain ⟨y, hy, hyt⟩ := h₀ (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hye : y = .e s t
  · subst hye
    have hst : evG I ind s = evG I ind t := hyt
    obtain ⟨z, hz, hzt⟩ := h (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hze : z = .a x
    · subst hze
      exact ⟨.a (rwG s t x), Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        (holdsG_rwG I ind hst x).2 hzt⟩
    · exact ⟨z, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hze, hz⟩)),
        hzt⟩
  · exact ⟨y, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hye, hy⟩), hyt⟩

/-- **Hyper with equality at an individual is sound.** -/
theorem hypResK_satD (hM : ModelK I ind O A) {oc : OClauseE F Con Rol} (hoc : oc ∈ O) (o : Ind) (σ : ℕ → GT F Ind)
    (prem : OA F Con Rol → KC F Con Rol Ind) (hprem : ∀ a ∈ oc.body, SatK I ind (prem a)) :
    SatK I ind (hypResK tr o σ oc prem) := by
  classical
  intro hneg
  set e : ℕ → D := fun j => evG I ind (σ j)
  have hev : ∀ t, evalO I (ind o) e t = evG I ind (instTG o σ t) := by
    intro t; cases t <;> rfl
  by_cases hex : ∃ a ∈ oc.body, ∃ x ∈ (prem a).pos, x ≠ .a (instG o σ a) ∧ holdsK I ind x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)), hxt⟩
  push Not at hex
  have hbody : ∀ a ∈ oc.body, holdsO I (ind o) e a := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha (fun b hb =>
      hneg b (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, hb⟩)))
    by_cases hxa : x = .a (instG o σ a)
    · subst hxa; exact (holdsG_inst I ind o σ a).1 hxt
    · exact absurd hxt (hex a ha x hx hxa)
  rcases hM.1 oc hoc (ind o) e hbody with ⟨b, hb, hbt⟩ | ⟨q, hq, hqt⟩ | ⟨q, hq, hqt⟩
  · exact ⟨.a (instG o σ b), Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩))), (holdsG_inst I ind o σ b).2 hbt⟩
  · refine ⟨oriK tr (instTG o σ q.1) (instTG o σ q.2), Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)), ?_⟩
    rw [holdsK_oriK, ← hev, ← hev]; exact hqt
  · exfalso
    apply hqt
    by_cases htq : instTG o σ q.1 = instTG o σ q.2
    · rw [hev, hev, htq]
    have := hneg (oriK tr (instTG o σ q.1) (instTG o σ q.2)) (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa using htq⟩, rfl⟩)))
    rw [holdsK_oriK, ← hev, ← hev] at this
    exact this

/-- **Pred from a successor of `(o, k)` is sound**: the successor's clause is
valid for its core in the sense of `EqGlobal.ValidG`, all its atoms and the
core are interface atoms, and the premises are valid. -/
theorem predK_satD (hM : ModelK I ind O A) (o : Ind) (k : F) {c : EqGlobal.GC F Con Rol} {K : Finset (GroundEqForest.LA F Con Rol)}
    (prem : GroundEqForest.LA F Con Rol → KC F Con Rol Ind) (hc : EqGlobal.ValidG O K c)
    (hI : ∀ a ∈ c.neg ∪ c.pos, IfaceA a) (hK : ∀ a ∈ K, IfaceA a)
    (hprem : ∀ a ∈ c.neg ∪ K, SatK I ind (prem a)) : SatK I ind (predK o k c K prem) := by
  classical
  intro hneg
  by_cases hex : ∃ a ∈ c.neg ∪ K, ∃ x ∈ (prem a).pos, x ≠ upE o k a ∧ holdsK I ind x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha,
      Finset.mem_erase.2 ⟨hxa, hx⟩⟩), hxt⟩
  push Not at hex
  have hup : ∀ a ∈ c.neg ∪ K, holdsK I ind (upE o k a) := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha (fun b hb =>
      hneg b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
    by_cases hxa : x = upE o k a
    · rw [← hxa]; exact hxt
    · exact absurd hxt (hex a ha x hx hxa)
  obtain ⟨y, hy, hyt⟩ := hc D I hM.1 (ind o) (I.fn k (ind o))
    (fun a ha => (holdsK_upE I ind o k (hK a ha)).1 (hup a (Finset.mem_union_right _ ha)))
    (fun a ha => (holdsK_upE I ind o k (hI a (Finset.mem_union_left _ ha))).1
      (hup a (Finset.mem_union_left _ ha)))
  exact ⟨upE o k y, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),
    (holdsK_upE I ind o k (hI y (Finset.mem_union_right _ hy))).2 hyt⟩


end SatD

/-! ## KM's run with the clauses `Dc` -/

section Run

variable {Ctx : Type} [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {K : KSetup F Con Rol Ind Ctx} {Dc : Finset (KC F Con Rol Ind)}

/-- `c` holds in every model of the ontology and the ABox in which the
clauses `Dc` hold. -/
def ValidKD (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind))
    (Dc : Finset (KC F Con Rol Ind)) (c : KC F Con Rol Ind) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelK I ind O A →
    (∀ d ∈ Dc, SatK I ind d) → SatK I ind c

/-- Consistency of the ontology, the ABox and the clauses `Dc`. -/
def ConsistentKD (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind))
    (Dc : Finset (KC F Con Rol Ind)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelK I ind O A ∧ ∀ d ∈ Dc, SatK I ind d

/-- The run's soundness invariant relative to `Dc`. -/
def VInvD (K : KSetup F Con Rol Ind Ctx) (Dc : Finset (KC F Con Rol Ind)) (X : XK F Con Rol Ind Ctx) :
    Prop :=
  (∀ c ∈ X.1, ValidKD K.P.O K.A Dc c) ∧ ∀ v, ∀ c ∈ X.2 v, EqGlobal.ValidG K.P.O (K.P.core v) c

theorem kvalid_stepD (hwf : K.WF) {X : XK F Con Rol Ind Ctx} (hS : EqProc.ShInv K.P X.2)
    (hV : VInvD K Dc X) {c : KC F Con Rol Ind} (h : StepK K X c) : ValidKD K.P.O K.A Dc c := by
  classical
  intro D I ind hMod hDc
  have hV1 : ∀ c ∈ X.1, SatK I ind c := fun c hc => hV.1 c hc D I ind hMod hDc
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · exact aboxK_valid ha D I ind hMod
  · exact supPK_satD _ (hV1 c₀ h₀) (hV1 c₁ h₁) (mem_pos_of_max hM₀) (mem_pos_of_max hM₁)
  · exact supNK_satD _ (hV1 c₀ h₀) (hV1 c₁ h₁) (mem_pos_of_max hM₀)
  · exact factK_satD _ (hV1 c₁ h₁) ht' hne
  · exact supRK_satD (hV1 c₀ h₀) (hV1 c₁ h₁) (mem_pos_of_max hM₁)
  · exact hypResK_satD _ hMod hoc o σ prem (fun a ha => hV1 _ (hprem a ha).1)
  · have hIf := iface_of_csh (hS v c' hc') hI
    exact predK_satD hMod o k prem (hV.2 v c' hc') hIf (fun a ha => hwf.P.coreI v a ha)
      (fun a ha => hV1 _ (hprem a ha).1)
  · have hv' := gsuccK_some hv
    subst hv'
    have := hwf.gstratCore o k _ _ ha
    obtain ⟨x, hO, rfl, hunit⟩ := (Finset.mem_filter.1 this).2
    rw [upE_downE_over hO]
    exact hV1 _ hunit
  · intro hneg
    exact ⟨_, Finset.mem_singleton_self _, hneg _ (Finset.mem_singleton_self _)⟩

theorem roundKD_sub (X : XK F Con Rol Ind Ctx) :
    X.1 ⊆ (roundKD K Dc X).1 ∧ ∀ v, X.2 v ⊆ (roundKD K Dc X).2 v :=
  ⟨(roundK_sub K X).1.trans Finset.subset_union_left, (roundK_sub K X).2⟩

/-- **Termination of the run with `Dc`.** -/
theorem ksatD_fixed : roundKD K Dc (ksatD K Dc) = ksatD K Dc :=
  iterate_fixed2 (roundKD K Dc) roundKD_sub

/-- A fixed point of the run with `Dc` is one of the run without. -/
theorem fixK_of_fixD {X : XK F Con Rol Ind Ctx} (h : roundKD K Dc X = X) : roundK K X = X := by
  have h1 := roundK_sub K X
  refine Prod.ext (Finset.Subset.antisymm (fun c hc => ?_) h1.1) ?_
  · have : c ∈ (roundKD K Dc X).1 := Finset.mem_union_left _ hc
    rwa [h] at this
  · have h2 := congrArg Prod.snd h
    exact h2

theorem dc_sub_of_fixD {X : XK F Con Rol Ind Ctx} (h : roundKD K Dc X = X) : Dc ⊆ X.1 := by
  intro c hc
  have : c ∈ (roundKD K Dc X).1 := Finset.mem_union_right _ hc
  rwa [h] at this

theorem shInv_runKD (hwf : K.WF) (n : ℕ) : EqProc.ShInv K.P (runKD K Dc n).2 := by
  classical
  induction n with
  | zero => intro v c hc; simp [runKD] at hc
  | succ n ih =>
    intro v c hc
    rw [runKD_succ] at hc
    change c ∈ (roundK K (runKD K Dc n)).2 v at hc
    rcases Finset.mem_union.1 hc with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ih v c h
      · exact EqProc.csh_step hwf.P ih (Finset.mem_filter.1 h).2
    · rcases (Finset.mem_filter.1 h).2 with ⟨c', -, o, k, x, -, hO, hv, rfl⟩ |
        ⟨c', -, o, B, -, k, hv, rfl⟩
      · rw [gsuccK_some hv]
        exact EqProc.atOK_hyp (P := K.P) (hwf.gstratNotRoot _ _ _ _) (overF_ok hO).1 (overF_ok hO).2
      · rw [gsuccK_some hv]
        exact EqProc.atOK_hyp (P := K.P) (hwf.gstratNotRoot _ _ _ _) trivial (fun q t he => by
          simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP])

theorem kinv_runKD (hwf : K.WF) (hD : ∀ d ∈ Dc, ClOK K.tr d) (n : ℕ) : KInv K.tr (runKD K Dc n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runKD] at hc
  | succ n ih =>
    intro c hc
    rw [runKD_succ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ih c h
      · exact kinv_step hwf ih (shInv_runKD hwf n) (Finset.mem_filter.1 h).2
    · exact hD c h

theorem jinv_runKD (hwf : K.WF) (hord : EqPred.OrdOK K.tr K.lr) (hDc : ∀ d ∈ Dc, ClOK K.tr d)
    (hD : ∀ d ∈ Dc, ∀ z ∈ d.pos, IL K.tr z) (n : ℕ) : JInv K.tr (runKD K Dc n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runKD] at hc
  | succ n ih =>
    have hsub := (roundKD_sub (K := K) (Dc := Dc) (runKD K Dc n)).1
    rw [runKD_succ]
    intro c hc z hz
    have hmono : ∀ a b, JM K.tr (runKD K Dc n).1 (rest c z) a b →
        JM K.tr (roundKD K Dc (runKD K Dc n)).1 (rest c z) a b :=
      fun _ _ h => jm_mono hsub (isub_refl _) h
    rcases Finset.mem_union.1 hc with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact locK3_mono hmono (ih c h z hz)
      · exact locK3_mono hmono (jinv_step hwf hord ih (kinv_runKD hwf hDc n) (shInv_runKD hwf n)
          (Finset.mem_filter.1 h).2 z hz)
    · exact locK3_of_IL (hD c h z hz)

theorem vinv_runKD (hwf : K.WF) (n : ℕ) : VInvD K Dc (runKD K Dc n) := by
  classical
  induction n with
  | zero => exact ⟨fun c hc => by simp [runKD] at hc, fun v c hc => by simp [runKD] at hc⟩
  | succ n ih =>
    refine ⟨fun c hc => ?_, fun v c hc => ?_⟩
    · rw [runKD_succ] at hc
      rcases Finset.mem_union.1 hc with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact ih.1 c h
        · exact kvalid_stepD hwf (shInv_runKD hwf n) ih (Finset.mem_filter.1 h).2
      · exact fun D I ind _ hDc => hDc c h
    · rw [runKD_succ] at hc
      change c ∈ (roundK K (runKD K Dc n)).2 v at hc
      rcases Finset.mem_union.1 hc with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact ih.2 v c h
        · exact EqProc.valid_step hwf.P (shInv_runKD hwf n) ih.2 (Finset.mem_filter.1 h).2
      · rcases (Finset.mem_filter.1 h).2 with ⟨-, -, -, -, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, -, rfl⟩
        · exact EqProc.hypC_valid _ _
        · exact EqProc.hypC_valid _ _

end Run

/-! ## The merged model keeps the pairs apart -/

section Model

open GroundEqNHyp GroundEqNLoc GroundEqForestN GroundEqMerge in
/-- **`GroundEqModelN.km_eq_modelN` with the clauses between individuals**:
the joined model on the merged ground model also satisfies every body-free
clause of the state without head literals whose body literals are equations
between individuals (KM's `a ≈ b → ⊥`). -/
theorem km_eq_modelND {Ctx : Type} [Fintype F] [Fintype Ind] {O : List (OClauseE F Con Rol)}
    {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    {KS : Finset (KC F Con Rol Ind)}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hinj : Function.Injective tr) (hom : GroundEqNOwner.OwnerMajor tr)
    (hK : KClosedC tr lr (noBody KS)) (hH : KHypClosed tr lr O (noBody KS)) (hsh : KShapeH tr KS)
    (hJ : JInv tr KS) (hF : KForestClosed tr lr st gsucc (noBody KS))
    (hshF : EqGlobal.ShapeF st fr lrC) (hcl : EqGlobal.ClosedE O st fr lrC)
    (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hineq : EqGlobal.IneqOK O) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelE I O ∧
      (∀ x, GroundEqModel.IndFact x → SubsumedK ⟨∅, {.a x}⟩ KS → holdsG I ind x) ∧
      ∀ c ∈ KS, (∀ y ∈ c.neg ∪ c.pos, ∃ a b, y = KA.e (.i a) (.i b)) → SatK I ind c := by
  obtain ⟨nf, J, hid, hdec, hsat, hsupp, hprod⟩ := km_model_nH hord hlow hsym hK hsh
  let g : GDN F Con Rol Ind Ctx := ⟨st, fr, lrC, gsucc, tr, lr, nf, J⟩
  have h : JOKN g O (noBody KS) :=
    { ord := hord
      shape := kshapeN_noBody hsh
      forest := hF
      shapeF := hshF
      closedE := hcl
      idem := hid
      rep := fun o => by
        obtain ⟨b, hb, -⟩ := gindN_rep hid hdec hlow o
        exact ⟨b, hb⟩
      sat := fun c hc => hsat c (noBody_sub KS hc) (mem_noBody.1 hc).2
      supp := hsupp
      jinv := jinv_noBody hJ
      owner := fun b hb k j o h' => owner_repH hJ hsat hlow hinj hom hdec hprod hb h' }
  refine ⟨DJ g, jI g, indJ g h.rep h.idem, jI_model h hH hg hineq,
    fun x hx hs => jI_fact h hx (subsumed_noBody hs (fun y hy => by simp at hy)), ?_⟩
  have hv : ∀ a b : Ind, holdsK (jI g) (indJ g h.rep h.idem) (KA.e (.i a) (.i b)) ↔
      valK nf J (KA.e (.i a) (.i b)) := by
    intro a b
    have ea := repOf_spec h.rep a
    have eb := repOf_spec h.rep b
    simp only [g] at ea eb
    show indJ g h.rep h.idem a = indJ g h.rep h.idem b ↔ nf (.i a) = nf (.i b)
    rw [ea, eb]
    constructor
    · intro h1
      have h2 := congrArg (fun p : DJ g => p.1.1) h1
      simp only [indJ] at h2
      rw [h2]
    · intro h1
      apply Subtype.ext
      show (repOf g h.rep a, none) = (repOf g h.rep b, none)
      rw [GT.i.inj h1]
  intro c hc he hneg
  have hnb : NoBody c := fun x hx => by
    obtain ⟨a, b, hab⟩ := he _ (Finset.mem_union_left _ hx)
    cases hab
  obtain ⟨y, hy, hyt⟩ := hsat c hc hnb (fun y hy => by
    obtain ⟨a, b, rfl⟩ := he y (Finset.mem_union_left _ hy)
    exact (hv a b).1 (hneg _ hy))
  obtain ⟨a, b, rfl⟩ := he y (Finset.mem_union_right _ hy)
  exact ⟨_, hy, (hv a b).2 hyt⟩

end Model

/-! ## The readout with `Dc` -/

section Readout

variable {Ctx : Type} [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {K : KSetup F Con Rol Ind Ctx} {Dc : Finset (KC F Con Rol Ind)}

theorem kshapeH_gen {KS : Finset (KC F Con Rol Ind)} (hX : KInv K.tr KS) (hb : PClause.bot ∉ KS) :
    KShapeH K.tr KS := by
  refine ⟨fun c hc x hx => ?_, fun c hc s t hx => ?_, hb⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hX c hc).1 _ h
    · exact (hX c hc).2 _ h
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hX c hc).1 _ h
    · exact (hX c hc).2 _ h

/-- **KM's run with the clauses `Dc` decides consistency, merged
individuals included.**  `Dc`: clauses without head literals whose body
literals are oriented equations between individuals (KM's
`DifferentIndividuals` clauses).  The ontology, the ABox and `Dc` are
consistent iff the saturated ground state of the run with `Dc` has no empty
clause.  No hypothesis on the run. -/
theorem km_eqD_run_consistent_iffN (hwf : K.WF) (hord : OrdOK K.tr K.lr)
    (hsym : SymMono K.tr K.lr) (hom : OwnerMajor K.tr) {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ}
    (hc : EqProc.Compat K.P lrC) (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v))
    (hineq : EqGlobal.IneqOK K.P.O) (hDok : ∀ d ∈ Dc, ClOK K.tr d)
    (hDe : ∀ d ∈ Dc, ∀ y ∈ d.neg ∪ d.pos, ∃ a b, y = KA.e (.i a) (.i b)) :
    ConsistentKD K.P.O K.A Dc ↔ PClause.bot ∉ (ksatD K Dc).1 := by
  have hfixD : roundKD K Dc (ksatD K Dc) = ksatD K Dc := ksatD_fixed
  have hfix := fixK_of_fixD hfixD
  have hS := shInv_runKD (K := K) (Dc := Dc) hwf (kbound (F := F) (Con := Con) (Rol := Rol)
    (Ind := Ind) (Ctx := Ctx))
  have hV := vinv_runKD (K := K) (Dc := Dc) hwf (kbound (F := F) (Con := Con) (Rol := Rol)
    (Ind := Ind) (Ctx := Ctx))
  have hX := kinv_runKD (K := K) (Dc := Dc) hwf hDok (kbound (F := F) (Con := Con) (Rol := Rol)
    (Ind := Ind) (Ctx := Ctx))
  have hDp : ∀ d ∈ Dc, ∀ z ∈ d.pos, IL K.tr z := fun d hd z hz => by
    obtain ⟨a, b, rfl⟩ := hDe d hd z (Finset.mem_union_right _ hz)
    trivial
  have hJ := jinv_runKD (K := K) (Dc := Dc) hwf hord hDok hDp (kbound (F := F) (Con := Con)
    (Rol := Rol) (Ind := Ind) (Ctx := Ctx))
  constructor
  · rintro ⟨D, I, ind, hM, hD⟩ hb
    exact PClause.not_sat_bot _ (hV.1 _ hb D I ind hM hD)
  · intro hb
    obtain ⟨D, I, ind, hM, hfact, hpair⟩ := km_eq_modelND (O := K.P.O)
      (st := EqProc.stateE K.P (ksatD K Dc).2) (fr := K.P.fr) (lrC := lrC)
      (gsucc := gsuccK K (ksatD K Dc).1) hord hwf.low hsym hwf.trInj hom
      (kclosedC_noBody (kclosed_of_fixed hfix)) (khyp_noBody (khyp_of_fixed hfix))
      (kshapeH_gen hX hb) hJ (kforest_noBody (kforest_of_fixed hfix)) (shapeF_of hwf hS hordC)
      (EqProc.closedE_of_fixed hwf.P hc (roundE_fix hfix)) hwf.P.guarded hineq
    exact ⟨D, I, ind, ⟨hM, fun a ha => hfact a (hwf.abox a ha)
      (subK_self (stepK_mem hfix (Or.inl ⟨a, ha, rfl⟩)))⟩,
      fun d hd => hpair d (dc_sub_of_fixD hfixD hd) (hDe d hd)⟩

end Readout

/-! ## KM's setup `kmK` -/

section KM

open EqProc EqRust GroundEqRoute AtLeastGround GroundEqDiffK EqGlobal

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]
  {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {t : TuneE F Con Rol Ind}

/-- Input clauses of the ground context whose literals are all oriented
equations between individuals. -/
def EqShape (tr : GT F Ind → ℕ) (Dc : Finset (KC F Con Rol Ind)) : Prop :=
  ∀ d ∈ Dc, ClOK tr d ∧ ∀ y ∈ d.neg ∪ d.pos, ∃ a b, y = KA.e (.i a) (.i b)

theorem eqShape_union {tr : GT F Ind → ℕ} {D₁ D₂ : Finset (KC F Con Rol Ind)} (h₁ : EqShape tr D₁)
    (h₂ : EqShape tr D₂) : EqShape tr (D₁ ∪ D₂) := fun d hd =>
  (Finset.mem_union.1 hd).elim (h₁ d) (h₂ d)

theorem ori_ind_lt (ht : TuneOK t) {a b : Ind} (hab : a ≠ b) (hlt : ¬ t.tr (.i b) < t.tr (.i a)) :
    t.tr (.i a) < t.tr (.i b) := by
  rcases lt_or_gt_of_ne (fun h => hab (GT.i.inj (ht.trInj h))) with h | h
  · exact h
  · exact absurd h hlt

/-- KM's `DifferentIndividuals` clauses have the shape the readout asks. -/
theorem diffC_ok (ht : TuneOK t) {ds : List (Ind × Ind)} (hd : ∀ p ∈ ds, p.1 ≠ p.2) :
    EqShape t.tr (diffC (Con := Con) (Rol := Rol) t ds) := by
  intro d hd'
  simp only [diffC, List.mem_toFinset, List.mem_map] at hd'
  obtain ⟨p, hp, rfl⟩ := hd'
  unfold diffCl
  split
  · rename_i hlt
    refine ⟨⟨fun y hy => ?_, fun y hy => by simp at hy⟩, fun y hy => ⟨p.1, p.2, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hy]; exact hlt
    · simpa using hy
  · rename_i hlt
    refine ⟨⟨fun y hy => ?_, fun y hy => by simp at hy⟩, fun y hy => ⟨p.2, p.1, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hy]; exact ori_ind_lt ht (hd p hp) hlt
    · simpa using hy

/-- The ground clause of one `SameIndividual` pair: the unit `a ≈ b`,
oriented by the term rank (KM's frontend, `s51/probes/s1.ofn`). -/
def sameCl (tr : GT F Ind → ℕ) (p : Ind × Ind) : KC F Con Rol Ind :=
  if tr (.i p.2) < tr (.i p.1) then ⟨∅, {KA.e (.i p.1) (.i p.2)}⟩ else ⟨∅, {KA.e (.i p.2) (.i p.1)}⟩

/-- KM's ground clauses of the `SameIndividual` pairs. -/
def sameC (t : TuneE F Con Rol Ind) (ss : List (Ind × Ind)) : Finset (KC F Con Rol Ind) :=
  (ss.map (sameCl t.tr)).toFinset

theorem sameC_ok (ht : TuneOK t) {ss : List (Ind × Ind)} (hs : ∀ p ∈ ss, p.1 ≠ p.2) :
    EqShape t.tr (sameC (Con := Con) (Rol := Rol) t ss) := by
  intro d hd'
  simp only [sameC, List.mem_toFinset, List.mem_map] at hd'
  obtain ⟨p, hp, rfl⟩ := hd'
  unfold sameCl
  split
  · rename_i hlt
    refine ⟨⟨fun y hy => by simp at hy, fun y hy => ?_⟩, fun y hy => ⟨p.1, p.2, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hy]; exact hlt
    · simpa using hy
  · rename_i hlt
    refine ⟨⟨fun y hy => by simp at hy, fun y hy => ?_⟩, fun y hy => ⟨p.2, p.1, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hy]; exact ori_ind_lt ht (hs p hp) hlt
    · simpa using hy

/-- The clauses of the pairs hold iff the pairs denote different elements. -/
theorem satK_diffC {D : Type} {I : Interp F Con Rol D} {ind : Ind → D} {ds : List (Ind × Ind)} :
    (∀ d ∈ diffC (Con := Con) (Rol := Rol) t ds, SatK I ind d) ↔ ∀ p ∈ ds, ind p.1 ≠ ind p.2 := by
  have key : ∀ p : Ind × Ind, SatK I ind (diffCl (Con := Con) (Rol := Rol) t.tr p) ↔ ind p.1 ≠ ind p.2 := by
    intro p
    unfold diffCl
    split
    · constructor
      · intro h he
        obtain ⟨y, hy, -⟩ := h (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact he)
        simp at hy
      · intro hne hneg
        exact absurd (hneg _ (Finset.mem_singleton_self _)) hne
    · constructor
      · intro h he
        obtain ⟨y, hy, -⟩ := h (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact he.symm)
        simp at hy
      · intro hne hneg
        exact absurd (hneg _ (Finset.mem_singleton_self _)).symm hne
  constructor
  · intro h p hp
    exact (key p).1 (h _ (by simp only [diffC, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩))
  · intro h d hd
    simp only [diffC, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact (key p).2 (h p hp)

/-- The units of the `SameIndividual` pairs hold iff the pairs denote one
element. -/
theorem satK_sameC {D : Type} {I : Interp F Con Rol D} {ind : Ind → D} {ss : List (Ind × Ind)} :
    (∀ d ∈ sameC (Con := Con) (Rol := Rol) t ss, SatK I ind d) ↔ ∀ p ∈ ss, ind p.1 = ind p.2 := by
  have key : ∀ p : Ind × Ind, SatK I ind (sameCl (Con := Con) (Rol := Rol) t.tr p) ↔ ind p.1 = ind p.2 := by
    intro p
    unfold sameCl
    split
    · constructor
      · intro h
        obtain ⟨y, hy, hyt⟩ := h (fun y hy => by simp at hy)
        rw [Finset.mem_singleton.1 hy] at hyt; exact hyt
      · intro he _
        exact ⟨_, Finset.mem_singleton_self _, he⟩
    · constructor
      · intro h
        obtain ⟨y, hy, hyt⟩ := h (fun y hy => by simp at hy)
        rw [Finset.mem_singleton.1 hy] at hyt; exact hyt.symm
      · intro he _
        exact ⟨_, Finset.mem_singleton_self _, he.symm⟩
  constructor
  · intro h p hp
    exact (key p).1 (h _ (by simp only [sameC, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩))
  · intro h d hd
    simp only [sameC, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact (key p).2 (h p hp)

/-- KM's ground clauses of the `DifferentIndividuals` pairs `ds` and the
`SameIndividual` pairs `ss`. -/
def dsC (t : TuneE F Con Rol Ind) (ds ss : List (Ind × Ind)) : Finset (KC F Con Rol Ind) :=
  diffC t ds ∪ sameC t ss

theorem dsC_ok (ht : TuneOK t) {ds ss : List (Ind × Ind)} (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    (hs : ∀ p ∈ ss, p.1 ≠ p.2) : EqShape t.tr (dsC (Con := Con) (Rol := Rol) t ds ss) :=
  eqShape_union (diffC_ok ht hd) (sameC_ok ht hs)

theorem mem_dsC {ds ss : List (Ind × Ind)} {d : KC F Con Rol Ind} :
    d ∈ dsC t ds ss ↔ d ∈ diffC t ds ∨ d ∈ sameC t ss := Finset.mem_union

/-- Clauses of equations between individuals hold along an injective map of
the naming, in any interpretation. -/
theorem satK_map {D D' : Type} {I : Interp F Con Rol D} {I' : Interp F Con Rol D'} {ind : Ind → D}
    {f : D → D'} (hf : Function.Injective f) {d : KC F Con Rol Ind}
    (hd : ∀ y ∈ d.neg ∪ d.pos, ∃ a b, y = KA.e (.i a) (.i b)) (h : SatK I ind d) :
    SatK I' (fun o => f (ind o)) d := by
  intro hneg
  obtain ⟨y, hy, hyt⟩ := h (fun y hy => by
    obtain ⟨a, b, rfl⟩ := hd y (Finset.mem_union_left _ hy)
    exact hf (hneg _ hy))
  obtain ⟨a, b, rfl⟩ := hd y (Finset.mem_union_right _ hy)
  exact ⟨_, hy, congrArg f hyt⟩

/-- **Consistency off KM's run with input clauses of equations between
individuals** (KM's `DifferentIndividuals` and `SameIndividual` clauses),
merged individuals included, no hypothesis on the run. -/
theorem kmKD_consistent_iffN (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOKN t) (hineq : IneqOK O) {Dc : Finset (KC F Con Rol Ind)} (hD : EqShape t.tr Dc) :
    ConsistentKD O A Dc ↔ PClause.bot ∉ (ksatD (kmK O A t) Dc).1 := by
  have hwf := kmK_wf hg hA ht.toTuneOK
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid none) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl none
  exact km_eqD_run_consistent_iffN hwf ht.ord ht.sym ht.owner hc
    (fun _ => rlr_ordOK ht.frInj ht.ridInj none) hineq (fun d h => (hD d h).1)
    (fun d h => (hD d h).2)

/-- **Subsumption between concept symbols off KM's run with the clauses
`Dc`**: the query context of `B` (the clauses `Dc` only enter the ground
context). -/
theorem kmKD_entails_iff (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOK t) (hineq : IneqOK O) (Dc : Finset (KC F Con Rol Ind)) (B C : Con) :
    EntailsE O B C ↔ PClause.bot ∈ (ksatD (kmK O A t) Dc).2 (.inl (some B)) ∨
      unitG (.p (.c C) none) ∈ (ksatD (kmK O A t) Dc).2 (.inl (some B)) := by
  have hwf := kmK_wf hg hA ht
  have hfix := fixK_of_fixD (ksatD_fixed (K := kmK O A t) (Dc := Dc))
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid (some C)) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl (some C)
  exact entailsE_of_fixed hwf.P (roundE_fix hfix) (shInv_runKD hwf _) hc
    (fun _ => rlr_ordOK ht.frInj ht.ridInj _) hineq (q := .inl (some B)) rfl
    ((vinv_runKD hwf _).2 _) rfl (fun C' hC' => rlr_least _ C' hC' true true)

end KM

/-! ## The source: `.eqD` and `.eqDC` without the run condition -/

section Source

open Front FrontQ FrontQG FrontSRIQ FrontRIA FrontSRIQG FrontABox AboxSep AtLeastGround GroundSRI
  AtLeastSRI AtLeastSRIC GroundEqRoute GroundEqSRI GroundEqSRIC GroundEqDiff GroundEqDiffK
  GroundEqDiffC EqGlobal

attribute [local irreducible] Ground.gsaturate Ground.grun GroundEqDiffRun.ksatD GroundEqDiffRun.runKD
  GroundEqRun.ksat GroundEqRun.runK

/-- Interning keeps a model and its naming. -/
theorem modelAE_eO {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    {L : List (OClauseE F Con Rol)} {Af : List (GA F Con Rol Ind)} {extra : Finset Con}
    (hi : ∀ a ∈ Af, IndAtom a) {D : Type} {J : Interp F Con Rol D} {ind : Ind → D}
    (hJ : ModelAE J ind L Af) : ∃ J', ModelAE J' ind (eO L Af extra) (eA L Af extra) :=
  ⟨_, modelE_pull (pull_injOn _) (pull_injOn _) (pull_injOn _) eO_symOK hJ.1, fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    have hs := eA_symOK (L := L) (extra := extra) hi a ha
    exact (holdsG_pull (pull_injOn _) (pull_injOn _) J ind hs.1 hs.2).2 (hJ.2 a ha)⟩

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

/-! ### Generic readouts -/

/-- **Consistency off KM's run of `.eqS` with input clauses `Dc` of
equations between individuals**, read through a property `P` of the naming
that the clauses express. -/
theorem km_eqSG_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) {Dc : Finset (KC (SEF intro rs encs O X) (SEC intro rs encs O X Ab)
      (SER intro rs encs O X Ab) Ind)} (hD : EqShape t.tr Dc) {P : (D : Type) → (Ind → D) → Prop}
    (hP : ∀ (D : Type) (J : Interp (SEF intro rs encs O X) (SEC intro rs encs O X Ab)
      (SER intro rs encs O X Ab) D) (ind : Ind → D), (∀ d ∈ Dc, SatK J ind d) ↔ P D ind) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ P D ind) ↔
      PClause.bot ∉ (ksatD (kmS intro rs encs O X Ab t) Dc).1 := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (GroundEqSRI.kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs))
  rw [← kmKD_consistent_iffN h1 h2 ht h3 hD]
  constructor
  · rintro ⟨D, I, ind, hI, hap⟩
    obtain ⟨J, hJ, -⟩ := kmGA_of_src intro (markSound_mkS (fun e he => (h.enc e he).1)) h.ab hI
    obtain ⟨J', hJ'⟩ := modelAE_eO (extra := namesEX CN RN) trAS_ind hJ
    exact ⟨D, J', ind, hJ', (hP D J' ind).2 hap⟩
  · rintro ⟨D, J, ind, hJ, hDc⟩
    obtain ⟨I, hI, -⟩ := src_of_kmGA intro h.cov h.neg h.cg h.ng
      (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir) (hsub_frB h.subT) h.simple h.inv h.ab (J := pushI _ _ _ J) (ind := ind) ⟨modelE_push _ _ _ hJ.1,
        fun a ha => (holdsG_push _ _ _ J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩
    exact ⟨D, I, ind, hI, (hP D J ind).1 hDc⟩

/-- **Subsumption off KM's run of `.eqS` with input clauses `Dc` of
equations between individuals.** -/
theorem km_eqSG_entails_iff (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) {Dc : Finset (KC (SEF intro rs encs O X) (SEC intro rs encs O X Ab)
      (SER intro rs encs O X Ab) Ind)} (hD : EqShape t.tr Dc) {P : (D : Type) → (Ind → D) → Prop}
    (hP : ∀ (D : Type) (J : Interp (SEF intro rs encs O X) (SEC intro rs encs O X Ab)
      (SER intro rs encs O X Ab) D) (ind : Ind → D), (∀ d ∈ Dc, SatK J ind d) ↔ P D ind) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ P D ind →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) Dc).1 ∨
        PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) Dc).2
          (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (GroundEqSRI.sname intro rs encs O X Ab B)) none) ∈
          (ksatD (kmS intro rs encs O X Ab t) Dc).2 (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A)))) := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (GroundEqSRI.kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs))
  have hC := km_eqSG_consistent_iff h ht hD hP
  have hE := kmKD_entails_iff h1 h2 ht.toTuneOK h3 Dc (GroundEqSRI.sname intro rs encs O X Ab A)
    (GroundEqSRI.sname intro rs encs O X Ab B)
  have hT : EntailsE (LE_ intro rs encs O X) (.inl (.inl A)) (.inl (.inl B)) ↔
      (PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) Dc).2
          (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (GroundEqSRI.sname intro rs encs O X Ab B)) none) ∈
          (ksatD (kmS intro rs encs O X Ab t) Dc).2 (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A)))) := by
    rw [← hE]; unfold GroundEqSRI.sname; rw [entails_eO_iff (mem_eSCX A) (mem_eSCX B)]
  by_cases hb : PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) Dc).1
  · refine ⟨fun _ => ?_, fun _ D I ind hI => ?_⟩
    · left; exact hb
    · exact absurd hb (hC.1 ⟨D, I, ind, hI⟩)
  · constructor
    · intro hEnt
      refine Or.inr (hT.1 ?_)
      obtain ⟨D₁, J₁, ind₁, hJ₁, hDc⟩ := (kmKD_consistent_iffN h1 h2 ht h3 hD).2 hb
      have hJ₁' : ModelAE (pushI _ _ _ J₁) ind₁ (LE_ intro rs encs O X) (trAS Ab) :=
        ⟨modelE_push _ _ _ hJ₁.1,
          fun a ha => (holdsG_push _ _ _ J₁ ind₁ a).2 (hJ₁.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩
      intro D₂ I₂ hM₂ d hA
      have hS : ModelAE (sumI (pushI _ _ _ J₁) I₂) (fun o => .inl (ind₁ o))
          (LE_ intro rs encs O X) (trAS Ab) :=
        ⟨sumI_modelE le_guarded hJ₁'.1 hM₂, fun a ha => (holdsG_sumI _ I₂ ind₁ a).2 (hJ₁'.2 a ha)⟩
      obtain ⟨I, hI, hcI⟩ := src_of_kmGA intro h.cov h.neg h.cg h.ng
        (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir) (hsub_frB h.subT) h.simple h.inv h.ab hS
      have hP' : P (D₁ ⊕ D₂) (fun o => .inl (ind₁ o)) :=
        (hP _ ⟨fun _ _ => False, fun _ _ _ => False, fun _ x => x⟩ _).1 (fun d hd =>
          satK_map Sum.inl_injective (hD d hd).2 (hDc d hd))
      have := hEnt _ I _ ⟨hI, hP'⟩ (.inr d) (by rw [hcI]; exact hA)
      rw [hcI] at this
      exact this
    · intro hR D I ind hI d hAd
      rcases hR with hR | hR
      · exact absurd hR hb
      · exact ((h.ent_iff A B).2 ((entailsAE_sep le_guarded _ _).2 (Or.inr (hT.2 hR)))) D I ind hI.1 d hAd

/-- **Consistency off KM's run of `.eqSC` with input clauses `Dc` of
equations between individuals**, read through a property `P` of the naming
that the clauses express. -/
theorem km_eqSCG_consistent_iff (h : SRIHypC intro rs encs O X Rb Ab)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) {Dc : Finset (KC (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab)
      (SCR intro rs encs O X Ab) Ind)} (hD : EqShape t.tr Dc) {P : (D : Type) → (Ind → D) → Prop}
    (hP : ∀ (D : Type) (J : Interp (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab)
      (SCR intro rs encs O X Ab) D) (ind : Ind → D), (∀ d ∈ Dc, SatK J ind d) ↔ P D ind) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ P D ind) ↔
      PClause.bot ∉ (ksatD (kmSC intro rs encs O X Ab t) Dc).1 := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab))
  have h2 := eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSGA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab) (Mk := mkS encs))
  rw [← kmKD_consistent_iffN h1 h2 ht h3 hD]
  constructor
  · rintro ⟨D, I, ind, hI, hap⟩
    obtain ⟨J, hJ, -⟩ := kmGAC_of_src intro (markSound_mkS (fun e he => (h.enc e he).1)) hI
    obtain ⟨J', hJ'⟩ := modelAE_eO (extra := namesEX CN RN) trAS_ind hJ
    exact ⟨D, J', ind, hJ', (hP D J' ind).2 hap⟩
  · rintro ⟨D, J, ind, hJ, hDc⟩
    obtain ⟨I, hI, -⟩ := srcC h (J := pushI _ _ _ J) (ind := ind) ⟨modelE_push _ _ _ hJ.1,
        fun a ha => (holdsG_push _ _ _ J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩
    exact ⟨D, I, ind, hI, (hP D J ind).1 hDc⟩

/-- **Subsumption off KM's run of `.eqSC` with input clauses `Dc` of
equations between individuals.** -/
theorem km_eqSCG_entails_iff (h : SRIHypC intro rs encs O X Rb Ab)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) {Dc : Finset (KC (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab)
      (SCR intro rs encs O X Ab) Ind)} (hD : EqShape t.tr Dc) {P : (D : Type) → (Ind → D) → Prop}
    (hP : ∀ (D : Type) (J : Interp (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab)
      (SCR intro rs encs O X Ab) D) (ind : Ind → D), (∀ d ∈ Dc, SatK J ind d) ↔ P D ind) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ P D ind →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) Dc).1 ∨
        PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) Dc).2
          (.inl (some (snameC intro rs encs O X Ab A))) ∨
        unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksatD (kmSC intro rs encs O X Ab t) Dc).2 (.inl (some (snameC intro rs encs O X Ab A)))) := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab))
  have h2 := eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSGA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab) (Mk := mkS encs))
  have hC := km_eqSCG_consistent_iff h ht hD hP
  have hE := kmKD_entails_iff h1 h2 ht.toTuneOK h3 Dc (snameC intro rs encs O X Ab A)
    (snameC intro rs encs O X Ab B)
  have hT : EntailsE (LC_ intro rs encs O X Ab) (.inl (.inl A)) (.inl (.inl B)) ↔
      (PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) Dc).2
          (.inl (some (snameC intro rs encs O X Ab A))) ∨
        unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksatD (kmSC intro rs encs O X Ab t) Dc).2 (.inl (some (snameC intro rs encs O X Ab A)))) := by
    rw [← hE]; unfold snameC; rw [entails_eO_iff (mem_eSCC A) (mem_eSCC B)]
  by_cases hb : PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) Dc).1
  · refine ⟨fun _ => ?_, fun _ D I ind hI => ?_⟩
    · left; exact hb
    · exact absurd hb (hC.1 ⟨D, I, ind, hI⟩)
  · constructor
    · intro hEnt
      refine Or.inr (hT.1 ?_)
      obtain ⟨D₁, J₁, ind₁, hJ₁, hDc⟩ := (kmKD_consistent_iffN h1 h2 ht h3 hD).2 hb
      have hJ₁' : ModelAE (pushI _ _ _ J₁) ind₁ (LC_ intro rs encs O X Ab) (trAS Ab) :=
        ⟨modelE_push _ _ _ hJ₁.1,
          fun a ha => (holdsG_push _ _ _ J₁ ind₁ a).2 (hJ₁.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩
      intro D₂ I₂ hM₂ d hA
      have hS : ModelAE (sumI (pushI _ _ _ J₁) I₂) (fun o => .inl (ind₁ o))
          (LC_ intro rs encs O X Ab) (trAS Ab) :=
        ⟨sumI_modelE lc_guarded hJ₁'.1 hM₂, fun a ha => (holdsG_sumI _ I₂ ind₁ a).2 (hJ₁'.2 a ha)⟩
      obtain ⟨I, hI, hcI⟩ := srcC h hS
      have hP' : P (D₁ ⊕ D₂) (fun o => .inl (ind₁ o)) :=
        (hP _ ⟨fun _ _ => False, fun _ _ _ => False, fun _ x => x⟩ _).1 (fun d hd =>
          satK_map Sum.inl_injective (hD d hd).2 (hDc d hd))
      have := hEnt _ I _ ⟨hI, hP'⟩ (.inr d) (by rw [hcI]; exact hA)
      rw [hcI] at this
      exact this
    · intro hR D I ind hI d hAd
      rcases hR with hR | hR
      · exact absurd hR hb
      · exact ((h.ent_iff A B).2 ((entailsAE_sep lc_guarded _ _).2 (Or.inr (hT.2 hR)))) D I ind hI.1 d hAd

/-! ### The `DifferentIndividuals` and `SameIndividual` readouts -/

/-- The naming property of the pairs: `ds` apart, `ss` together. -/
def DSP (ds ss : List (Ind × Ind)) (D : Type) (ind : Ind → D) : Prop :=
  (∀ p ∈ ds, ind p.1 ≠ ind p.2) ∧ ∀ p ∈ ss, ind p.1 = ind p.2

theorem satK_dsC {F' Con' Rol' : Type} [DecidableEq F'] [DecidableEq Con'] [DecidableEq Rol']
    [Fintype F'] [Fintype Con'] [Fintype Rol']
    {t : TuneE F' Con' Rol' Ind} {ds ss : List (Ind × Ind)} (D : Type) (J : Interp F' Con' Rol' D)
    (ind : Ind → D) : (∀ d ∈ dsC t ds ss, SatK J ind d) ↔ DSP ds ss D ind := by
  constructor
  · intro h
    exact ⟨satK_diffC.1 (fun d hd => h d (mem_dsC.2 (Or.inl hd))),
      satK_sameC.1 (fun d hd => h d (mem_dsC.2 (Or.inr hd)))⟩
  · rintro ⟨h1, h2⟩ d hd
    rcases mem_dsC.1 hd with hd | hd
    · exact satK_diffC.2 h1 d hd
    · exact satK_sameC.2 h2 d hd

theorem satK_dC {F' Con' Rol' : Type} [DecidableEq F'] [DecidableEq Con'] [DecidableEq Rol']
    [Fintype F'] [Fintype Con'] [Fintype Rol']
    {t : TuneE F' Con' Rol' Ind} {ds : List (Ind × Ind)} (D : Type) (J : Interp F' Con' Rol' D)
    (ind : Ind → D) : (∀ d ∈ diffC t ds, SatK J ind d) ↔ ∀ p ∈ ds, ind p.1 ≠ ind p.2 :=
  satK_diffC

/-- **H5 with an RBox and `DifferentIndividuals`, consistency, on KM's run
with the `a ≈ b → ⊥` clauses, merged individuals included**: no run
condition (tune `TuneOKN`). -/
theorem km_eqDN_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 :=
  km_eqSG_consistent_iff h ht (diffC_ok ht.toTuneOK hd) (P := fun D ind => ∀ p ∈ ds, ind p.1 ≠ ind p.2)
    satK_dC

/-- **H5 with an RBox and `DifferentIndividuals`, subsumption, on KM's run
with the `a ≈ b → ⊥` clauses, merged individuals included**: no run
condition. -/
theorem km_eqDN_entails_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 ∨
        PClause.bot ∈ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
          (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (GroundEqSRI.sname intro rs encs O X Ab B)) none) ∈
          (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
            (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A)))) :=
  km_eqSG_entails_iff h ht (diffC_ok ht.toTuneOK hd) (P := fun D ind => ∀ p ∈ ds, ind p.1 ≠ ind p.2)
    satK_dC A B

/-- **H5 with an RBox, complex class assertions and `DifferentIndividuals`,
consistency, on KM's run with the `a ≈ b → ⊥` clauses, merged individuals
included**: no run condition. -/
theorem km_eqDCN_consistent_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 :=
  km_eqSCG_consistent_iff h ht (diffC_ok ht.toTuneOK hd) (P := fun D ind => ∀ p ∈ ds, ind p.1 ≠ ind p.2)
    satK_dC

/-- **H5 with an RBox, complex class assertions and `DifferentIndividuals`,
subsumption, on KM's run with the `a ≈ b → ⊥` clauses, merged individuals
included**: no run condition. -/
theorem km_eqDCN_entails_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 ∨
        PClause.bot ∈ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
          (.inl (some (snameC intro rs encs O X Ab A))) ∨
        unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
            (.inl (some (snameC intro rs encs O X Ab A)))) :=
  km_eqSCG_entails_iff h ht (diffC_ok ht.toTuneOK hd) (P := fun D ind => ∀ p ∈ ds, ind p.1 ≠ ind p.2)
    satK_dC A B


/-- **H5 with an RBox, `SameIndividual` and `DifferentIndividuals`,
consistency, on KM's run with the units `a ≈ b` and the clauses
`a ≈ b → ⊥`**: no run condition. -/
theorem km_eqSmN_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds ss : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2) (hs : ∀ p ∈ ss, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ DSP ds ss D ind) ↔
      PClause.bot ∉ (ksatD (kmS intro rs encs O X Ab t) (dsC t ds ss)).1 :=
  km_eqSG_consistent_iff h ht (dsC_ok ht.toTuneOK hd hs)
    satK_dsC

/-- **H5 with an RBox, `SameIndividual` and `DifferentIndividuals`,
subsumption**: no run condition. -/
theorem km_eqSmN_entails_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds ss : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2) (hs : ∀ p ∈ ss, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ DSP ds ss D ind →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) (dsC t ds ss)).1 ∨
        PClause.bot ∈ (ksatD (kmS intro rs encs O X Ab t) (dsC t ds ss)).2
          (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (GroundEqSRI.sname intro rs encs O X Ab B)) none) ∈
          (ksatD (kmS intro rs encs O X Ab t) (dsC t ds ss)).2
            (.inl (some (GroundEqSRI.sname intro rs encs O X Ab A)))) :=
  km_eqSG_entails_iff h ht (dsC_ok ht.toTuneOK hd hs)
    satK_dsC A B

/-- **H5 with an RBox, complex class assertions, `SameIndividual` and
`DifferentIndividuals`, consistency**: no run condition. -/
theorem km_eqSmCN_consistent_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds ss : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2) (hs : ∀ p ∈ ss, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ DSP ds ss D ind) ↔
      PClause.bot ∉ (ksatD (kmSC intro rs encs O X Ab t) (dsC t ds ss)).1 :=
  km_eqSCG_consistent_iff h ht (dsC_ok ht.toTuneOK hd hs)
    satK_dsC

/-- **H5 with an RBox, complex class assertions, `SameIndividual` and
`DifferentIndividuals`, subsumption**: no run condition. -/
theorem km_eqSmCN_entails_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds ss : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2) (hs : ∀ p ∈ ss, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab [] ∧ DSP ds ss D ind →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) (dsC t ds ss)).1 ∨
        PClause.bot ∈ (ksatD (kmSC intro rs encs O X Ab t) (dsC t ds ss)).2
          (.inl (some (snameC intro rs encs O X Ab A))) ∨
        unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksatD (kmSC intro rs encs O X Ab t) (dsC t ds ss)).2
            (.inl (some (snameC intro rs encs O X Ab A)))) :=
  km_eqSCG_entails_iff h ht (dsC_ok ht.toTuneOK hd hs)
    satK_dsC A B

end Source

end ContextCalculus.CBAlg.GroundEqDiffN
