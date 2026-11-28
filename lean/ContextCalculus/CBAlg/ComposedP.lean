import ContextCalculus.CBAlg.ComposedI
import ContextCalculus.CBAlg.FrontPosS

/-!
# The router with the positive-nominal route

`ComposedI.routeI` dispatches a source to the TBox run, the positive-ABox
shortcut or the ground run.  KM's nominal route (section 4.38) writes every
assertion as a nominal axiom (`C(o)` as `{o} ⊑ C`, `R(o, p)` as
`{o} ⊑ ∃R.{p}`), so a source that reaches it is a TBox with an RBox in which
every individual is a nominal.  `routeP` sends such a source, when `routeI`
would send it to the ground run, to the positive route of `FrontPosS`
(`km_posnom_sroiq_entails`); the answer published there is the readout of a
run state (`PosTune`: a `PosRun` with the query element of each class name
and the ground context).

* **`fmodelI_posR`**, **`fentailsI_posR`**, **`fconsistentI_posR`**: on a
  positive-route source the union's semantics is the nominal semantics of
  `FrontPosS` (`SEntailsPS`, `SConsistentPS`).
* **`km_composedP_entails`**, **`km_composedP_consistent`**: one statement
  for all four routes (TBox, shortcut, ground, positive): the source answer
  iff KM's published answer of the route the router picks, under that route's
  hypotheses.
-/

namespace ContextCalculus.CBAlg.ComposedP

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- A source that KM's nominal route handles: no `SameIndividual`,
negative role assertions, `DifferentIndividuals`, number restrictions or
ABox left (assertions written as nominal axioms), every individual a
nominal, and at least one individual. -/
def PosRoute (s : SrcI CN RN Ind) : Prop :=
  s.sames = [] ∧ s.base.negs = [] ∧ s.base.diffs = [] ∧ s.base.X = [] ∧ s.base.Ab.cas = [] ∧
    s.base.Ab.ras = [] ∧ (∀ o, o ∈ s.base.S) ∧ s.base.S ≠ []

inductive Route4 | tbox | skip | ground | pos

open Classical in
/-- The router: `routeI`, with the ground run replaced by the positive route
on positive-route sources. -/
noncomputable def routeP (s : SrcI CN RN Ind) : Route4 :=
  match routeI s with
  | .tbox => .tbox
  | .skip => .skip
  | .ground => if PosRoute s then .pos else .ground

/-- **The router sends every positive-route source to the positive route.** -/
theorem routeP_pos {s : SrcI CN RN Ind} (hp : PosRoute s) : routeP s = .pos := by
  have hS := hp.2.2.2.2.2.2.2
  have h1 : ¬ (TBoxOnly s.base ∧ s.sames = []) := fun h => hS h.1.2.2.1
  have h2 : ¬ PosOK s := fun h => hS h.1
  unfold routeP routeI
  rw [if_neg h1, if_neg h2]
  simp [hp]

variable (nom : Ind → CN)

/-- **On a positive-route source the union's models are the nominal models
of `FrontPosS`.** -/
theorem fmodelI_posR {s : SrcI CN RN Ind} (hp : PosRoute s) {D : Type} {I : DInterp CN RN D}
    {ind : Ind → D} : FModelI nom I ind s ↔ SModelPS nom I ind s.base.O s.base.Rb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
  simp only [FModelI, FModel, SModelGA, SModelG, GModel, SModelPS, SModel, QModel]
  constructor
  · rintro ⟨⟨⟨⟨⟨hD, -⟩, hR⟩, -⟩, hN, -⟩, -⟩
    exact ⟨⟨⟨hD, fun ax h => by simp at h⟩, hR⟩, fun o d => hN o (h7 o) d⟩
  · rintro ⟨⟨⟨hD, -⟩, hR⟩, hN⟩
    refine ⟨⟨⟨⟨⟨hD, by rw [h4]; simp⟩, hR⟩, by rw [h5]; simp, by rw [h6]; simp,
      by simp [IdHolds]⟩, fun o _ d => hN o d, by rw [h2]; simp, by rw [h3]; simp⟩, by rw [h1]; simp⟩

theorem fentailsI_posR {s : SrcI CN RN Ind} (hp : PosRoute s) (A B : CN) :
    FEntailsI nom s A B ↔ SEntailsPS nom s.base.O s.base.Rb A B :=
  ⟨fun h D I ind hm => h D I ind ((fmodelI_posR nom hp).2 hm),
    fun h D I ind hm => h D I ind ((fmodelI_posR nom hp).1 hm)⟩

theorem fconsistentI_posR {s : SrcI CN RN Ind} (hp : PosRoute s) :
    FConsistentI nom s ↔ SConsistentPS nom s.base.O s.base.Rb := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩
    exact ⟨D, I, ind, (fmodelI_posR nom hp).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o, -⟩ := List.exists_mem_of_ne_nil _ hp.2.2.2.2.2.2.2
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelI_posR nom hp).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The run state the positive route reads: the elements, the bundle, the
query element of each class name, and the ground context. -/
structure PosTune (CN RN Ind : Type) where
  E : Type
  R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E
  q : CN → E
  SG : Finset (PClause (XB (FQ CN RN) (MCon CN RN) (RSym RN) Ind))

/-- The query atom `A(x)` in the marker language. -/
abbrev qa (A : CN) : XB (FQ CN RN) (MCon CN RN) (RSym RN) Ind := .a (.l (.cx (.inl (.inl A))))

variable {nom}

/-- What KM publishes for consistency. -/
def kmConsistentP (s : SrcI CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.base))
    (P : PosTune CN RN Ind) : Prop :=
  match routeP s with
  | .pos => PClause.bot ∉ P.SG
  | _ => kmConsistentI s ρ t

/-- What KM publishes for `A ⊑ B`: on the positive route, the query context
of `A` holds `A(x) → B(x)` or `→ B(x)`. -/
def kmEntailsP (s : SrcI CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.base))
    (P : PosTune CN RN Ind) (A B : CN) : Prop :=
  match routeP s with
  | .pos => ∃ c ∈ P.R.SE (P.q A), c.neg ⊆ {qa A} ∧ c.pos ⊆ {qa B}
  | _ => kmEntailsI s ρ t A B

/-- The hypotheses of the positive route that do not depend on the query
(those of `km_posnom_sroiq_entails`). -/
structure PosHyp (s : SrcI CN RN Ind) (P : PosTune CN RN Ind) : Prop where
  cov : Covers s.base.O rs
  neg : NegCover intro s.base.O
  tr : ∀ oc ∈ Front.tr intro s.base.O rs, TrAdm encs s.base.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (Front.tr intro s.base.O rs) s.base.Rb e ∧ EncAdm s.base.Rb e
  mir : Mirror ivS s.base.Rb
  subT : ∀ p ∈ s.base.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.base.O rs
  inv : InvBridged s.base.Rb rs
  ok : PosRunOK (frS intro s.base.O rs (mkS encs)) (nomS nom) P.R

/-- The query-dependent hypotheses of the positive route: the query element
is a root with the query atom, holds only valid clauses and follows the
readout convention. -/
structure PosQHyp (s : SrcI CN RN Ind) (P : PosTune CN RN Ind) (A B : CN) : Prop where
  root : P.R.par (P.q A) = none
  hQ : P.R.VB (P.q A) (qa A)
  sound : ∀ c ∈ P.R.SE (P.q A), ValidB (frS intro s.base.O rs (mkS encs)) (nomS nom) {qa A} c
  hB : ∀ c ∈ P.R.SE (P.q A), MaxA (P.R.lt (P.q A)) c (qa B) → c.pos ⊆ {qa B} ∧ c.neg ⊆ {qa A}

theorem routeI_of_routeP {s : SrcI CN RN Ind} :
    (routeP s = .tbox → routeI s = .tbox) ∧ (routeP s = .skip → routeI s = .skip) ∧
      (routeP s = .ground → routeI s = .ground) ∧ (routeP s = .pos → routeI s = .ground ∧ PosRoute s) := by
  unfold routeP
  cases routeI s <;> simp
  split_ifs <;> simp_all

/-- **All CB routes, subsumption**: for every source of the union (with
`SameIndividual`, the shortcut and the positive route), `A ⊑ B` between
class names that are not nominals holds iff KM's published answer of the
route the router picks says so, under that route's hypotheses. -/
theorem km_composedP_entails (s : SrcI CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s)
    (t : Tune nom intro rs encs (renS ρ s.base)) (P : PosTune CN RN Ind) {A B : CN}
    (hS : routeI s = .skip → TBoxHyp (renS ρ s.base) t)
    (hT : routeI s ≠ .skip → TBoxOnly (renS ρ s.base) → TBoxHyp (renS ρ s.base) t)
    (hG : routeP s = .ground → ¬ TBoxOnly (renS ρ s.base) → GroundHyp (renS ρ s.base) t)
    (hP : routeP s = .pos → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s P)
    (hPQ : routeP s = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s P A B)
    (hA : ¬ NomName nom s.base.S A) (hB : ¬ NomName nom s.base.S B) :
    FEntailsI nom s A B ↔ kmEntailsP s ρ t P A B := by
  obtain ⟨rT, rS, rG, rP⟩ := routeI_of_routeP (s := s)
  unfold kmEntailsP
  cases hr : routeP s with
  | pos =>
    obtain ⟨-, hp⟩ := rP hr
    have H := hP hr
    have HQ := hPQ hr
    rw [fentailsI_posR nom hp]
    exact (km_posnom_sroiq_entails intro H.cov H.neg H.tr H.enc H.mir H.subT H.inv H.ok HQ.root
      HQ.hQ HQ.sound HQ.hB).symm
  | tbox =>
    exact km_composedI_entails s ρ hq t (fun h => absurd h (by rw [rT hr]; simp)) hT
      (fun _ h => absurd h (by
        have := rT hr; unfold routeI at this; split_ifs at this with h1
        exact fun h' => h' (tboxOnly_ren h1.1))) hA hB
  | skip =>
    exact km_composedI_entails s ρ hq t hS hT (fun h => absurd (rS hr) h) hA hB
  | ground =>
    exact km_composedI_entails s ρ hq t (fun h => absurd h (by rw [rG hr]; simp)) hT
      (fun _ => hG hr) hA hB

/-- **All CB routes, consistency.** -/
theorem km_composedP_consistent (s : SrcI CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s)
    (t : Tune nom intro rs encs (renS ρ s.base)) (P : PosTune CN RN Ind)
    (hT : routeI s ≠ .skip → TBoxOnly (renS ρ s.base) → TBoxHyp (renS ρ s.base) t)
    (hG : routeP s = .ground → ¬ TBoxOnly (renS ρ s.base) → GroundHyp (renS ρ s.base) t)
    (hP : routeP s = .pos → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s P)
    (hPs : routeP s = .pos → ∀ c ∈ P.SG, ValidB (frS intro s.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : routeP s = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    FConsistentI nom s ↔ kmConsistentP s ρ t P := by
  obtain ⟨rT, rS, rG, rP⟩ := routeI_of_routeP (s := s)
  unfold kmConsistentP
  cases hr : routeP s with
  | pos =>
    obtain ⟨-, hp⟩ := rP hr
    have H := hP hr
    obtain ⟨o, -⟩ := List.exists_mem_of_ne_nil _ hp.2.2.2.2.2.2.2
    rw [fconsistentI_posR nom hp]
    exact (km_posnom_sroiq_consistent intro H.cov H.neg H.tr H.enc H.mir H.subT H.inv o
      (hPs hr) (hPc hr)).symm
  | tbox =>
    exact km_composedI_consistent s ρ hq t hT (fun _ h => absurd h (by
        have := rT hr; unfold routeI at this; split_ifs at this with h1
        exact fun h' => h' (tboxOnly_ren h1.1)))
  | skip =>
    exact km_composedI_consistent s ρ hq t hT (fun h => absurd (rS hr) h)
  | ground =>
    exact km_composedI_consistent s ρ hq t hT (fun _ => hG hr)

end EndToEnd

end ContextCalculus.CBAlg.ComposedP
