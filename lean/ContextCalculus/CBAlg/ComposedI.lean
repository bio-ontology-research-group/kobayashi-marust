import ContextCalculus.CBAlg.Composed
import ContextCalculus.CBAlg.SameInd

/-!
# The union with `SameIndividual` and the positive-ABox shortcut

`Composed` states the TBox route and the `nominals` ground route against
one source semantics.  This module adds two things KM does before or
instead of those runs:

* `SameIndividual` pairs (`SrcI.sames`).  engine.rs
  `merge_asserted_ground_equalities` renames every individual to its
  union-find representative before saturation.  With a representative map
  `ρ` (`RepOK`: pairs share a representative, every individual is linked to
  its representative by pairs, and the individuals used as nominals are
  their own representatives), the source has exactly the answers of the
  renamed source without the pairs (`fconsistentI_iff`, `fentailsI_iff`).
* The positive-ABox shortcut of section 4.21 (`positive_abox_tbox_separable`):
  a source with no nominal individuals, no negative role assertions and no
  `DifferentIndividuals`, whose TBox, number restrictions and ABox are
  positive, is consistent, and its subsumptions are those of the TBox run.

`routeI` is the router: the TBox run when no individual occurs anywhere,
the shortcut when its condition holds, the ground run of the renamed source
otherwise.  **`km_composedI_consistent`**, **`km_composedI_entails`**: the
published readout of the chosen route is exact whenever that route's
hypotheses hold (for the TBox and ground routes those of `Composed`, on the
renamed source).

Model detail: when the only individuals are in `SameIndividual` pairs, the
renamed source has none, and the Lean pipeline reads the TBox run where KM
runs the ground context on an empty ABox; both readouts are exact.  A
`DifferentIndividuals` pair that the renaming collapses (`ρ a = ρ b`) makes
the renamed source inconsistent; the ground route's hypothesis
`GroundHyp.diff` excludes it, and KM's empty clause for it is not modelled.
-/

namespace ContextCalculus.CBAlg.ComposedI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- A source with `SameIndividual` pairs. -/
structure SrcI (CN RN Ind : Type) where
  base : Src CN RN Ind
  sames : List (Ind × Ind)

variable (nom : Ind → CN)

def FModelI {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (s : SrcI CN RN Ind) : Prop :=
  FModel nom I ind s.base ∧ ∀ p ∈ s.sames, ind p.1 = ind p.2

def FConsistentI (s : SrcI CN RN Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Nonempty D ∧ FModelI nom I ind s

def FEntailsI (s : SrcI CN RN Ind) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), FModelI nom I ind s →
    ∀ d, I.conc A d → I.conc B d

/-! ## The quotient -/

/-- The source with every individual renamed (ABox, negative assertions,
`DifferentIndividuals`). -/
def renS (ρ : Ind → Ind) (s : Src CN RN Ind) : Src CN RN Ind :=
  ⟨s.O, s.X, s.Rb, SameInd.ren ρ s.Ab, s.S, s.negs.map (fun p => (p.1, ρ p.2.1, ρ p.2.2)),
    s.diffs.map (fun p => (ρ p.1, ρ p.2))⟩

def SameP (sames : List (Ind × Ind)) (a b : Ind) : Prop := (a, b) ∈ sames ∨ (b, a) ∈ sames

/-- `ρ` is a representative map of the pairs (the engine's union-find). -/
structure RepOK (ρ : Ind → Ind) (s : SrcI CN RN Ind) : Prop where
  same : ∀ p ∈ s.sames, ρ p.1 = ρ p.2
  cls : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)
  fixS : ∀ o ∈ s.base.S, ρ o = o

variable {nom}

theorem ind_rep {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepOK ρ s) {D : Type} {ind : Ind → D}
    (h : ∀ p ∈ s.sames, ind p.1 = ind p.2) (x : Ind) : ind (ρ x) = ind x := by
  have : ∀ y, Relation.ReflTransGen (SameP s.sames) x y → ind x = ind y := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hb ih =>
      rw [ih]
      rcases hb with hb | hb
      · exact h _ hb
      · exact (h _ hb).symm
  exact (this _ (hq.cls x)).symm

theorem fmodel_ren_fwd {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepOK ρ s) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (h : FModelI nom I ind s) :
    FModel nom I ind (renS ρ s.base) := by
  have hc := ind_rep hq h.2
  obtain ⟨⟨hm, hcas, hras, hid⟩, hN, hneg, hdiff⟩ := h.1
  refine ⟨⟨hm, fun p hp => ?_, fun p hp => ?_, hid⟩, hN, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hcas q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hras q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hneg q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hdiff q hq'

theorem fmodel_ren_bwd {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepOK ρ s) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (h : FModel nom I ind (renS ρ s.base)) :
    FModelI nom I (ind ∘ ρ) s := by
  obtain ⟨⟨hm, hcas, hras, hid⟩, hN, hneg, hdiff⟩ := h
  refine ⟨⟨⟨hm, fun p hp => hcas _ (List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => hras _ (List.mem_map.2 ⟨p, hp, rfl⟩), fun _ h => by cases h⟩, fun o ho d => ?_,
    fun p hp => hneg _ (List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => hdiff _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩, fun p hp => ?_⟩
  · simp only [Function.comp, hq.fixS o ho]; exact hN o ho d
  · simp only [Function.comp, hq.same p hp]

theorem fconsistentI_iff {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepOK ρ s) :
    FConsistentI nom s ↔ FConsistent nom (renS ρ s.base) :=
  ⟨fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind, hne, fmodel_ren_fwd hq h⟩,
    fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind ∘ ρ, hne, fmodel_ren_bwd hq h⟩⟩

theorem fentailsI_iff {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepOK ρ s) (A B : CN) :
    FEntailsI nom s A B ↔ FEntails nom (renS ρ s.base) A B :=
  ⟨fun h D I ind hm => h D I (ind ∘ ρ) (fmodel_ren_bwd hq hm),
    fun h D I ind hm => h D I ind (fmodel_ren_fwd hq hm)⟩

/-! ## The positive-ABox shortcut -/

/-- The shortcut's condition: no nominal individuals, negative assertions or
`DifferentIndividuals`; positive TBox, number restrictions and ABox. -/
def PosOK (s : SrcI CN RN Ind) : Prop :=
  s.base.S = [] ∧ s.base.negs = [] ∧ s.base.diffs = [] ∧ (∀ ax ∈ s.base.O, PosAx ax) ∧
    (∀ ax ∈ s.base.X, PosX False ax) ∧ ∀ p ∈ s.base.Ab.cas, PosC (nnf true p.1)

def idnOf (sames : List (Ind × Ind)) : List (Ind × Ind × Bool) :=
  sames.map (fun p => (p.1, p.2, true))

theorem fmodelI_pos {s : SrcI CN RN Ind} (hp : PosOK s) {D : Type} {I : DInterp CN RN D}
    {ind : Ind → D} :
    FModelI nom I ind s ↔ SModelGA I ind s.base.O s.base.X s.base.Rb s.base.Ab (idnOf s.sames) := by
  obtain ⟨hS, hn, hd, -⟩ := hp
  constructor
  · rintro ⟨⟨⟨hm, h1, h2, -⟩, -, -, -⟩, hs⟩
    refine ⟨hm, h1, h2, fun t ht => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact ⟨fun _ => hs p hp, fun h => by cases h⟩
  · rintro ⟨hm, h1, h2, hid⟩
    refine ⟨⟨⟨hm, h1, h2, fun _ h => by cases h⟩, ?_, ?_, ?_⟩, fun p hp => ?_⟩
    · rw [NomOK, hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · exact (hid _ (List.mem_map.2 ⟨p, hp, rfl⟩)).1 rfl

theorem pos_fconsistentI {s : SrcI CN RN Ind} (hp : PosOK s) : FConsistentI nom s := by
  refine ⟨Unit, fullI Unit, fun _ => (), ⟨()⟩, (fmodelI_pos hp).2 ?_⟩
  refine pos_modelA (fun _ => ()) (fn := False) (fun h => h.elim) hp.2.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2 ?_
  intro t ht
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨fun _ => rfl, fun h => by cases h⟩

theorem pos_fentailsI {s : SrcI CN RN Ind} (hp : PosOK s) (A B : CN) :
    FEntailsI nom s A B ↔ SGEntails s.base.O s.base.X s.base.Rb A B := by
  have hid : IdHolds (fun _ : Ind => ()) (idnOf s.sames) := by
    intro t ht
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  rw [← pos_entails_iff (fun _ => ()) (fn := False) (fun h => h.elim) hp.2.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2 hid A B]
  exact ⟨fun h D I ind hm => h D I ind ((fmodelI_pos hp).2 hm),
    fun h D I ind hm => h D I ind ((fmodelI_pos hp).1 hm)⟩

/-! ## The router and the composed theorems -/

inductive Route3 | tbox | skip | ground

open Classical in
/-- The router: no individual anywhere (and no pair) means the TBox run;
the positive-ABox shortcut when its condition holds; the ground run of the
renamed source otherwise. -/
noncomputable def routeI (s : SrcI CN RN Ind) : Route3 :=
  if TBoxOnly s.base ∧ s.sames = [] then .tbox else if PosOK s then .skip else .ground

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- What KM publishes for consistency. -/
def kmConsistentI (s : SrcI CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.base)) :
    Prop :=
  match routeI s with
  | .skip => True
  | _ => kmConsistent (renS ρ s.base) t

/-- What KM publishes for `A ⊑ B`: the shortcut reads the TBox run. -/
def kmEntailsI (s : SrcI CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.base))
    (A B : CN) : Prop :=
  match routeI s with
  | .skip =>
    PClause.bot ∈ saturateE (rustSetupE (finLE (kmSG intro s.base.O rs s.base.X (mkS encs))
      (symsSG intro s.base.O rs s.base.X encs)) t.fr t.rid)
        (.inl (some (sgname intro s.base.O rs s.base.X encs A))) ∨
    EqGlobal.unitG (.p (.c (sgname intro s.base.O rs s.base.X encs B)) none) ∈
      saturateE (rustSetupE (finLE (kmSG intro s.base.O rs s.base.X (mkS encs))
        (symsSG intro s.base.O rs s.base.X encs)) t.fr t.rid)
          (.inl (some (sgname intro s.base.O rs s.base.X encs A)))
  | _ => kmEntails (renS ρ s.base) t A B

theorem tboxOnly_ren {ρ : Ind → Ind} {s : SrcI CN RN Ind} (h : TBoxOnly s.base) :
    TBoxOnly (renS ρ s.base) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · show List.map _ s.base.Ab.cas = []; rw [h1]; rfl
  · show List.map _ s.base.Ab.ras = []; rw [h2]; rfl
  · show List.map _ s.base.negs = []; rw [h4]; rfl
  · show List.map _ s.base.diffs = []; rw [h5]; rfl

/-- **The union with `SameIndividual` and the shortcut, consistency.** -/
theorem km_composedI_consistent (s : SrcI CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s)
    (t : Tune nom intro rs encs (renS ρ s.base))
    (hT : routeI s ≠ .skip → TBoxOnly (renS ρ s.base) → TBoxHyp (renS ρ s.base) t)
    (hG : routeI s ≠ .skip → ¬ TBoxOnly (renS ρ s.base) → GroundHyp (renS ρ s.base) t) :
    FConsistentI nom s ↔ kmConsistentI s ρ t := by
  unfold kmConsistentI
  cases hr : routeI s with
  | skip =>
    have hp : PosOK s := by
      unfold routeI at hr; split_ifs at hr with h1 h2; exact h2
    exact ⟨fun _ => trivial, fun _ => pos_fconsistentI hp⟩
  | tbox =>
    rw [fconsistentI_iff hq]
    exact km_composed_consistent _ t (hT (by rw [hr]; simp)) (hG (by rw [hr]; simp))
  | ground =>
    rw [fconsistentI_iff hq]
    exact km_composed_consistent _ t (hT (by rw [hr]; simp)) (hG (by rw [hr]; simp))

/-- **The union with `SameIndividual` and the shortcut, subsumption**
between class names that are not nominals. -/
theorem km_composedI_entails (s : SrcI CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s)
    (t : Tune nom intro rs encs (renS ρ s.base))
    (hS : routeI s = .skip → TBoxHyp (renS ρ s.base) t)
    (hT : routeI s ≠ .skip → TBoxOnly (renS ρ s.base) → TBoxHyp (renS ρ s.base) t)
    (hG : routeI s ≠ .skip → ¬ TBoxOnly (renS ρ s.base) → GroundHyp (renS ρ s.base) t) {A B : CN}
    (hA : ¬ NomName nom s.base.S A) (hB : ¬ NomName nom s.base.S B) :
    FEntailsI nom s A B ↔ kmEntailsI s ρ t A B := by
  unfold kmEntailsI
  cases hr : routeI s with
  | skip =>
    have hp : PosOK s := by
      unfold routeI at hr; split_ifs at hr with h1 h2; exact h2
    have H := hS hr
    rw [pos_fentailsI hp]
    exact (km_sriqg_enc_entails_iff H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
      H.card H.inv A B).symm
  | tbox =>
    rw [fentailsI_iff hq]
    exact km_composed_entails _ t (hT (by rw [hr]; simp)) (hG (by rw [hr]; simp)) hA hB
  | ground =>
    rw [fentailsI_iff hq]
    exact km_composed_entails _ t (hT (by rw [hr]; simp)) (hG (by rw [hr]; simp)) hA hB

end EndToEnd

end ContextCalculus.CBAlg.ComposedI
