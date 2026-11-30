import ContextCalculus.CBAlg.GroundEqRoute

/-!
# The router declines number restrictions that no proved route takes

`routeXE` sends a source with number restrictions (`X ≠ []`) to one of the
four number-restriction routes (`.atl`, `.atlS`, `.atlSC`, `.eq`) only when
it has no nominals, negative role assertions, `DifferentIndividuals` or
`SameIndividual`, and, for a restriction other than an at-least one, no
RBox.  Every other source with number restrictions that `ComposedI` sends to
the ground run fell through to `.ground`, whose hypothesis `GroundHyp` has
the field `noX : X = []`: the composed theorems said nothing about those
sources, silently.

KM's Rust router (section 4.57 of `docs/CB-ALGORITHM-PROOF.md`) sends those
sources to its nominal portfolio (`certified_nominals`), where the
hypertableau bridge or the nominal CB engine answers; the CB engine's run on
them is not covered by a proof.  `routeXD` therefore declines them
explicitly.

* `GapRoute`, **`gapRoute_iff`**: the declined sources are exactly those
  with Self-free ground-run sources with number restrictions and nominals,
  negative role assertions, `DifferentIndividuals` or `SameIndividual`, or
  a restriction other than at-least together with an RBox.
* **`routeXD_ground_noX`**: every source `routeXD` sends to `.ground` has no
  number restrictions, so `GroundHyp.noX` holds there.
* **`km_composedXD_entails`**, **`km_composedXD_consistent`**: the composed
  theorems of `routeXE` for every source `routeXD` does not decline, with
  the ground route's hypothesis asked for only off the declined sources.
-/

namespace ContextCalculus.CBAlg.ComposedXD

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with number restrictions that the ground run would get although
no number-restriction route takes them. -/
def GapRoute (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ routeI s.src = .ground ∧ s.src.base.X ≠ [] ∧ ¬ AtlRoute s ∧ ¬ AtlSRoute s ∧
    ¬ AtlSCRoute s ∧ ¬ EqRoute s

/-- **The declined sources, in the source's terms.** -/
theorem gapRoute_iff (s : SrcX CN RN Ind) :
    GapRoute s ↔ s.selfs = [] ∧ routeI s.src = .ground ∧ s.src.base.X ≠ [] ∧
      (s.src.base.S ≠ [] ∨ s.src.base.negs ≠ [] ∨ s.src.base.diffs ≠ [] ∨ s.src.sames ≠ [] ∨
        (¬ AtLeastOnly s.src.base.X ∧ s.src.base.Rb ≠ ⟨[], []⟩)) := by
  constructor
  · rintro ⟨hs, hg, hx, ha, haS, haC, he⟩
    refine ⟨hs, hg, hx, ?_⟩
    by_contra hn
    simp only [not_or, not_and, not_not] at hn
    obtain ⟨hS, hn', hd, hsa, hR⟩ := hn
    by_cases hal : AtLeastOnly s.src.base.X
    · by_cases hrb : s.src.base.Rb = ⟨[], []⟩
      · exact ha ⟨hg, hs, hx, hal, hrb, hS, hn', hd, hsa⟩
      · exact haC ⟨hg, ⟨hs, hx, hal, hrb, hS, hn', hd, hsa⟩, haS⟩
    · exact he ⟨hg, hs, hx, hal, hR hal, hS, hn', hd, hsa⟩
  · rintro ⟨hs, hg, hx, h⟩
    refine ⟨hs, hg, hx, ?_, ?_, ?_, ?_⟩
    · rintro ⟨-, -, -, hal, hrb, hS, hn, hd, hsa⟩
      rcases h with h | h | h | h | ⟨h1, -⟩ <;> contradiction
    · rintro ⟨-, -, -, hal, hrb, hS, hn, hd, hsa, -⟩
      rcases h with h | h | h | h | ⟨h1, -⟩ <;> contradiction
    · rintro ⟨-, ⟨-, -, hal, hrb, hS, hn, hd, hsa⟩, -⟩
      rcases h with h | h | h | h | ⟨h1, -⟩ <;> contradiction
    · rintro ⟨-, -, -, hal, hrb, hS, hn, hd, hsa⟩
      rcases h with h | h | h | h | ⟨-, h2⟩ <;> contradiction

inductive RouteXD | xe : RouteXE → RouteXD | decline

open Classical in
/-- **The router with the gap declined**: the declined sources first, then
`routeXE`. -/
noncomputable def routeXD (s : SrcX CN RN Ind) : RouteXD :=
  if GapRoute s then .decline else .xe (routeXE s)

theorem routeXD_decline {s : SrcX CN RN Ind} (h : GapRoute s) : routeXD s = .decline := by
  unfold routeXD; rw [if_pos h]

theorem routeXD_xe {s : SrcX CN RN Ind} (h : ¬ GapRoute s) : routeXD s = .xe (routeXE s) := by
  unfold routeXD; rw [if_neg h]

theorem routeI_of_routeP {s : SrcI CN RN Ind} (h : routeP s = .ground) : routeI s = .ground := by
  unfold routeP at h
  cases hI : routeI s <;> rw [hI] at h <;> first | rfl | cases h

/-- **Every source the router sends to the ground run has no number
restrictions**: off the declined sources, the ground route's hypothesis
`GroundHyp.noX` is met. -/
theorem routeXD_ground_noX {s : SrcX CN RN Ind}
    (h : routeXD s = .xe (.xsc (.xs (.xn (.xr (.xa (.x .ground))))))) : s.src.base.X = [] := by
  have hg : ¬ GapRoute s := fun hg => by rw [routeXD_decline hg] at h; cases h
  rw [routeXD_xe hg] at h
  have he : ¬ EqRoute s := fun he => by unfold routeXE at h; rw [if_pos he] at h; cases h
  unfold routeXE at h; rw [if_neg he] at h
  have hc : ¬ AtlSCRoute s := fun hc => by
    unfold routeXSC at h; rw [if_pos hc] at h; cases h
  unfold routeXSC at h; rw [if_neg hc] at h
  have hS : ¬ AtlSRoute s := fun hS => by
    unfold routeXS at h; rw [if_pos hS] at h; cases h
  unfold routeXS at h; rw [if_neg hS] at h
  have ha : ¬ AtlRoute s := fun ha => by
    unfold routeXN at h; rw [if_pos ha] at h; cases h
  unfold routeXN at h; rw [if_neg ha] at h
  have hx : routeX s = .ground := by
    unfold routeXR at h
    split_ifs at h <;> simp at h
    exact h
  have hsf : s.selfs = [] := by
    by_contra hne; unfold routeX at hx; rw [if_neg hne] at hx; split_ifs at hx
  have hP : routeP s.src = .ground := by
    unfold routeX at hx; rw [if_pos hsf] at hx
    cases hp : routeP s.src <;> rw [hp] at hx <;> first | rfl | cases hx
  by_contra hX
  exact hg ⟨hsf, routeI_of_routeP hP, hX, ha, hS, hc, he⟩

section EndToEnd

variable [Fintype CN] [Fintype RN] [Fintype Ind] {nom : Ind → CN} {intro : Concept CN RN → Bool}
  {rs : List RN} {encs : List (Enc CN RN)}

/-- What is published for `A ⊑ B`: nothing on a declined source. -/
def kmEntailsXD (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (A B : CN) : Prop :=
  match routeXD s with
  | .decline => False
  | .xe _ => kmEntailsXE s ρ t P tq ta tr tn ts tc te A B

/-- What is published for consistency: nothing on a declined source. -/
def kmConsistentXD (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) : Prop :=
  match routeXD s with
  | .decline => False
  | .xe _ => kmConsistentXE s ρ t P tq ta tr tn ts tc te

/-- **All CB routes, the gap declined, subsumption.**  As
`km_composedXE_entails`, for every source `routeXD` does not decline; the
ground route's hypothesis is asked for only off the declined sources, where
`routeXD_ground_noX` shows that its `noX` holds. -/
theorem km_composedXD_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) {A B : CN}
    (hD0 : routeXD s ≠ .decline)
    (hD : routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hS : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te)
    (hA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A)
    (hB : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXD s ρ t P tq ta tr tn ts tc te A B := by
  have hg : ¬ GapRoute s := fun h => hD0 (routeXD_decline h)
  unfold kmEntailsXD
  rw [routeXD_xe hg]
  exact km_composedXE_entails s ρ hq t P tq ta tr tn ts tc te
    (fun h => hD (by rw [routeXD_xe hg, h])) hS hT (hG hg) hP hPQ hX hXA hXR hXN hXS hXC hXE hA hB

/-- **All CB routes, the gap declined, consistency.** -/
theorem km_composedXD_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (hD0 : routeXD s ≠ .decline)
    (hD : routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te) :
    FConsistentX nom s ↔ kmConsistentXD s ρ t P tq ta tr tn ts tc te := by
  have hg : ¬ GapRoute s := fun h => hD0 (routeXD_decline h)
  unfold kmConsistentXD
  rw [routeXD_xe hg]
  exact km_composedXE_consistent s ρ hq t P tq ta tr tn ts tc te
    (fun h => hD (by rw [routeXD_xe hg, h])) hT (hG hg) hP hPs hPc hX hXA hXR hXN hXS hXC hXE

end EndToEnd

end ContextCalculus.CBAlg.ComposedXD
