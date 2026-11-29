import ContextCalculus.CBAlg.FrontSRIQX

/-!
# The loop-role condition from the source

`FrontSRIQX.km_sriqgx_entails_iff` needs the clause-level condition
`LoopOK Lr` for every clause of KM's clause set with loop atoms.  This file
derives it from a condition on the source ontology (`LoopSrc`):

* every role of a positive Self axiom (`A ⊑ ∃R.Self`, `Reflexive(R)`) is in
  `Lr`;
* `Lr` is closed upward under the told role inclusions `R ⊑ S` of the
  ontology and under the inverse bridges of the roles in `rs`;
* no counted role (`≤ n R.C`, `≥ n R.C ⊑ A`, `Functional(R)`) is in `Lr`.

The least such `Lr` is the upward closure of the positive Self roles; so in
OWL terms: **no counted role is a told super-role (or the inverse of one) of
a role with a positive Self axiom**.

The case analysis: in `Front.tr`, the definers, the cardinality definers and
KM's marker clauses, a head role atom over a neighbour variable occurs only
in a role inclusion clause `R(x,z) → S(x,z)` and in a bridge
`R(x,z) → R⁻(z,x)` (`headUp_trG`, `noVar_mkS`); the equations of the
cardinality clauses are over neighbour variables guarded by the counted role
(`loopOK_cardG`); the loop clauses have loop heads only for positive Self
axioms.

* **`loopOK_src`**: `LoopSrc Lr` gives `LoopOK Lr` for every clause.
* **`km_sriqgx_src_entails_iff`**, `km_sriqgx_src_unsat_iff`,
  `km_sriqgx_src_consistent_iff`: SRIQ with Self end to end with the
  source-level condition in place of `LoopOK`.
-/

namespace ContextCalculus.CBAlg.FrontSRIQXL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard
  EqGlobal FrontSRIQ FrontQG FrontSRIQG FrontSelf FrontSelfE FrontSRIQX

/-! ## Clause-level lemmas -/

section Clause

variable {F Con Rol : Type}

/-- No head atom is a role atom over a neighbour variable. -/
def NoVarHead (c : OClause F Con Rol) : Prop :=
  ∀ a ∈ c.head, ∀ j, (SAt.o a : SAt F Con Rol).roleAt j = none

/-- Every head role atom over a variable outside `Lr` has a body guard
outside `Lr`. -/
def HeadUp (Lr : Rol → Prop) (c : OClause F Con Rol) : Prop :=
  ∀ a ∈ c.head, ∀ j R, (SAt.o a : SAt F Con Rol).roleAt j = some R → ¬ Lr R →
    ∃ g ∈ c.body, ∃ R', (SAt.o g : SAt F Con Rol).roleAt j = some R' ∧ ¬ Lr R'

theorem headUp_of_noVar {Lr : Rol → Prop} {c : OClause F Con Rol} (h : NoVarHead c) : HeadUp Lr c :=
  fun a ha j R hR _ => by rw [h a ha j] at hR; cases hR

/-- An equality-free clause meets the loop-role condition when its heads do. -/
theorem loopOK_lift {Lr : Rol → Prop} {c : OClause F Con Rol} (h : HeadUp Lr c) :
    LoopOK Lr (liftE (embE c)) := by
  refine ⟨fun j hj => by simp [eqVars, liftE, embE] at hj, fun a ha j R hR hL => ?_, fun R hR => ?_⟩
  · simp only [liftE, embE, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨.o g, by simp [liftE, embE, hg], R, hR, hL⟩
    · obtain ⟨g', hg', R', h1, h2⟩ := h g hg j R hR hL
      exact ⟨.o g', by simp [liftE, embE, hg'], R', h1, h2⟩
  · simp [liftE, embE] at hR

variable {F' Con' : Type}

theorem roleAt_map (φF : F → F') (φC : Con → Con') (a : OA F Con Rol) (j : ℕ) :
    (SAt.o (mapOA φF φC id a) : SAt F' Con' Rol).roleAt j = (SAt.o a : SAt F Con Rol).roleAt j := by
  rcases a with B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩ <;> rfl

theorem headUp_map {Lr : Rol → Prop} (φF : F → F') (φC : Con → Con') {c : OClause F Con Rol}
    (h : HeadUp Lr c) : HeadUp Lr (mapOC φF φC id c) := by
  intro a ha j R hR hL
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  rw [roleAt_map] at hR
  obtain ⟨g, hg, R', h1, h2⟩ := h a0 ha0 j R hR hL
  exact ⟨mapOA φF φC id g, List.mem_map.2 ⟨g, hg, rfl⟩, R', by rw [roleAt_map]; exact h1, h2⟩

/-- A clause with equality: heads without variable role atoms and every
equation variable guarded by a role outside `Lr`. -/
theorem loopOK_liftE {Lr : Rol → Prop} {oc : OClauseE F Con Rol}
    (hh : ∀ a ∈ oc.head, ∀ j, (SAt.o a : SAt F Con Rol).roleAt j = none)
    (he : ∀ j ∈ eqVars (liftE oc), ∃ g ∈ oc.body, ∃ R, (SAt.o g : SAt F Con Rol).roleAt j = some R ∧ ¬ Lr R) :
    LoopOK Lr (liftE oc) := by
  refine ⟨fun j hj => ?_, fun a ha j R hR hL => ?_, fun R hR => ?_⟩
  · obtain ⟨g, hg, R, h1, h2⟩ := he j hj
    exact ⟨.o g, List.mem_map.2 ⟨g, hg, rfl⟩, R, h1, h2⟩
  · simp only [liftE, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨.o g, List.mem_map.2 ⟨g, hg, rfl⟩, R, hR, hL⟩
    · rw [hh g hg j] at hR; cases hR
  · simp [liftE] at hR

end Clause

/-! ## The clauses of KM's encoding -/

section Shapes

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)

theorem ratom_f (R : Role RN) (i : FSym CN RN) (j : ℕ) :
    (SAt.o (ratom R (.f i) : OA (FSym CN RN) (CSym CN RN) (RSym RN))).roleAt j = none := by
  cases R <;> rfl

theorem ratom_z (R : Role RN) (k j : ℕ) :
    (SAt.o (ratom R (.z k) : OA (FSym CN RN) (CSym CN RN) (RSym RN))).roleAt j =
      if k = j then some (rsym R) else none := by
  cases R <;> rfl

variable (intro : Concept CN RN → Bool)

theorem noVar_one {c : OC} {h : List (OA (FSym CN RN) (CSym CN RN) (RSym RN))}
    (hc : c.head = h) (hh : ∀ a ∈ h, ∀ j, (SAt.o a : SAt (FSym CN RN) (CSym CN RN) (RSym RN)).roleAt j = none) :
    NoVarHead c := fun a ha => hh a (hc ▸ ha)

/-- The definer clauses have no head role atom over a variable. -/
theorem noVar_defs (C : Concept CN RN) : ∀ c ∈ defs intro C, NoVarHead c := by
  induction C with
  | top => intro c hc; simp only [defs, List.mem_singleton] at hc; subst hc
           intro a ha j; simp [cx'] at ha; subst ha; rfl
  | bot => intro c hc; simp only [defs, List.mem_singleton] at hc; subst hc
           intro a ha; simp at ha
  | atom => intro c hc; simp [defs] at hc
  | natom A =>
    intro c hc; simp only [defs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro a ha j <;> simp [cx'] at ha
    rcases ha with rfl | rfl <;> rfl
  | and C E ihC ihE =>
    intro c hc
    simp only [defs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> (intro a ha j; simp [cx'] at ha; subst ha; rfl)
      · exact ihC c hc
    · exact ihE c hc
  | or C E ihC ihE =>
    intro c hc
    simp only [defs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · intro a ha j; simp [cx'] at ha; rcases ha with rfl | rfl <;> rfl
        all_goals (intro a ha j; simp [cx'] at ha; subst ha; rfl)
      · exact ihC c hc
    · exact ihE c hc
  | ex R C ih =>
    intro c hc
    simp only [defs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · intro a ha j; simp at ha; subst ha; exact ratom_f R _ j
      · intro a ha j; simp at ha; subst ha; rfl
      · intro a ha j; simp [cx'] at ha; subst ha; rfl
    · exact ih c hc
  | all R C ih =>
    intro c hc
    simp only [defs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · simp only [List.mem_singleton] at hc; subst hc
        intro a ha j; simp at ha; subst ha; rfl
      · split_ifs at hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl
          · intro a ha j; simp [cx'] at ha; rcases ha with rfl | rfl <;> rfl
          · intro a ha; simp at ha
          · intro a ha j; simp at ha; subst ha; exact ratom_f R _ j
          · intro a ha j; simp at ha; subst ha; rfl
          · intro a ha; simp at ha
        · simp at hc
    · exact ih c hc

/-- The source-level loop-role condition. -/
structure LoopSrc (Lr : RSym RN → Prop) (O : List (Axiom CN RN)) (rs : List RN)
    (X : List (CAxG CN RN)) (Xs : List (SelfAx CN RN)) : Prop where
  up : ∀ R S, Axiom.rsub R S ∈ O → Lr (rsym R) → Lr (rsym S)
  inv : ∀ r ∈ rs, (Lr (.inl r) ↔ Lr (.inr r))
  self : ∀ x ∈ Xs, ¬ x.Neg → Lr (rsym x.role)
  card : ∀ ax ∈ X, match ax with
    | .atLeast .. => True
    | .atMost _ _ r _ => ¬ Lr (rsym r)
    | .atLeastRec _ r _ _ => ¬ Lr (rsym r)
    | .func r => ¬ Lr (rsym r)

variable {intro} {Lr : RSym RN → Prop} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Xs : List (SelfAx CN RN)}

/-- **The clauses of `trG`**: head role atoms over variables only in role
inclusions and bridges, guarded by the body role. -/
theorem headUp_trG (hL : LoopSrc Lr O rs X Xs) : ∀ c ∈ trG intro O rs X, HeadUp Lr c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨ax, hax, hc⟩ := List.mem_flatMap.1 hc
      cases ax with
      | sub C E =>
        simp only [axClauses] at hc
        rcases List.mem_append.1 hc with hc | hc
        · rcases List.mem_append.1 hc with hc | hc
          · simp only [List.mem_singleton] at hc; subst hc
            exact headUp_of_noVar (fun a ha j => by simp [cx'] at ha; subst ha; rfl)
          · exact headUp_of_noVar (noVar_defs intro _ c hc)
        · exact headUp_of_noVar (noVar_defs intro _ c hc)
      | rsub R S =>
        simp only [axClauses, List.mem_singleton] at hc; subst hc
        intro a ha j T hT hT'
        simp only [List.mem_singleton] at ha; subst ha
        rw [ratom_z] at hT
        split_ifs at hT with hj
        · cases hT; subst hj
          refine ⟨ratom R (.z 0), List.mem_singleton_self _, rsym R, by rw [ratom_z]; simp, ?_⟩
          exact fun h => hT' (hL.up R S hax h)
    · obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
      simp only [bridges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · intro a ha j T hT hT'
        simp only [List.mem_singleton] at ha; subst ha
        simp only [SAt.roleAt] at hT; split_ifs at hT with hj; cases hT; subst hj
        exact ⟨.out (.inl r) (.z 0), List.mem_singleton_self _, .inl r, by simp [SAt.roleAt],
          fun h => hT' ((hL.inv r hr).1 h)⟩
      · intro a ha j T hT hT'
        simp only [List.mem_singleton] at ha; subst ha
        simp only [SAt.roleAt] at hT; split_ifs at hT with hj; cases hT; subst hj
        exact ⟨.out (.inr r) (.z 0), List.mem_singleton_self _, .inr r, by simp [SAt.roleAt],
          fun h => hT' ((hL.inv r hr).2 h)⟩
  · obtain ⟨ax, -, hc⟩ := List.mem_flatMap.1 hc
    cases ax with
    | atLeast n A r C | atMost n A r C =>
      rcases List.mem_append.1 hc with hc | hc
      · exact headUp_of_noVar (noVar_defs intro _ c hc)
      · exact headUp_of_noVar (noVar_defs intro _ c hc)
    | atLeastRec n r C A =>
      rcases List.mem_append.1 hc with hc | hc
      · exact headUp_of_noVar (noVar_defs intro _ c hc)
      · exact headUp_of_noVar (noVar_defs intro _ c hc)
    | func r => simp [axDefs] at hc

/-- **KM's marker clauses** have concept atoms in their heads. -/
theorem noVar_mkS (encs : List (Enc CN RN)) : ∀ c ∈ mkS encs, NoVarHead c := by
  intro c hc
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hc
  generalize encs.get k = e at hk
  have hX : ∀ (L : List (MCon CN RN)), ∀ a ∈ (onX L : List (OA (FQ CN RN) (MCon CN RN) (RSym RN))), ∀ j,
      (SAt.o a : SAt (FQ CN RN) (MCon CN RN) (RSym RN)).roleAt j = none := by
    intro L a ha j; obtain ⟨B, -, rfl⟩ := List.mem_map.1 ha; rfl
  have hZ : ∀ (L : List (MCon CN RN)), ∀ a ∈ (onZ L : List (OA (FQ CN RN) (MCon CN RN) (RSym RN))), ∀ j,
      (SAt.o a : SAt (FQ CN RN) (MCon CN RN) (RSym RN)).roleAt j = none := by
    intro L a ha j; obtain ⟨B, -, rfl⟩ := List.mem_map.1 ha; rfl
  cases e with
  | ria Gs Cs Ds R A =>
    simp only [encCl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | (hk | rfl)
    · intro a ha j; simp at ha; subst ha; rfl
    · simp only [markerMv, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨m, -, rfl⟩ | ⟨p, -, rfl⟩ <;> (intro a ha j; simp at ha; subst ha; rfl)
    · exact fun a ha => hX _ a ha
  | trans Gs Cs Ds T =>
    simp only [encCl, transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl
    · intro a ha j; simp at ha; subst ha; rfl
    · intro a ha j; simp at ha; subst ha; rfl
    · exact fun a ha => hX _ a ha
  | fall Gs Ds Cs R A Ls =>
    simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap] at hk
    rcases hk with rfl | ⟨L, -, hk⟩
    · intro a ha j; simp at ha; subst ha; rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact fun a ha => hZ _ a ha
      · intro a ha j; simp at ha; subst ha; rfl

theorem tvar_some {t : OT (FQ CN RN)} {j : ℕ} (h : tvar t = some j) : t = .z j := by
  cases t <;> simp_all [tvar]

theorem mapOT_id (t : OT (FQ CN RN)) : mapOT id t = t := by cases t <;> rfl

/-- The equations of a `zEqs` list are over variables below `n`. -/
theorem zEqs_var {n j : ℕ} (hj : j ∈ (zEqs n : List (OT (FQ CN RN) × OT (FQ CN RN))).flatMap
    (fun q => [q.1, q.2].filterMap tvar)) : j < n := by
  obtain ⟨q, hq, hjq⟩ := List.mem_flatMap.1 hj
  obtain ⟨⟨i, i'⟩, -, rfl⟩ := List.mem_map.1 hq
  simp only [List.filterMap_cons, List.filterMap_nil, tvar, List.mem_cons, List.not_mem_nil,
    or_false] at hjq
  omega

theorem succBody_guard {Con : Type} [DecidableEq Con] {C : Con} {R : RSym RN} {n j : ℕ} (hj : j < n) :
    (OA.out R (.z j) : OA (FQ CN RN) Con (RSym RN)) ∈ succBody C R n :=
  mem_succBody.2 ⟨⟨j, hj⟩, Or.inl rfl⟩

/-- **The cardinality clauses**: their equations are over variables guarded
by the counted role. -/
theorem loopOK_cardG (hL : LoopSrc Lr O rs X Xs) :
    ∀ oc ∈ (cardG X).map (mapOCE id (Sum.inl : CSym CN RN → MCon CN RN) id),
      LoopOK Lr (liftE oc) := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h0
  have hax := hL.card _ (List.get_mem X k)
  generalize X.get k = ax at hk hax
  have hmapH : ∀ (L : List (OA (FQ CN RN) (CSym CN RN) (RSym RN))),
      (∀ a ∈ L, ∀ j, (SAt.o a : SAt (FQ CN RN) (CSym CN RN) (RSym RN)).roleAt j = none) →
      ∀ a ∈ L.map (mapOA id (Sum.inl : CSym CN RN → MCon CN RN) id), ∀ j,
        (SAt.o a : SAt (FQ CN RN) (MCon CN RN) (RSym RN)).roleAt j = none := by
    intro L h a ha j
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    rw [roleAt_map]; exact h a0 ha0 j
  have hq : ∀ (L : List (OT (FQ CN RN) × OT (FQ CN RN))), L.map (mapOQ id) = L := by
    intro L; induction L with
    | nil => rfl
    | cons q L ih => simp only [List.map_cons, ih, mapOQ, mapOT_id]
  cases ax with
  | atLeast n A r C =>
    simp only [cardClG] at hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨i, -, hk⟩ := List.mem_flatMap.1 hk
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact loopOK_liftE (hmapH _ (fun a ha j => by simp at ha; subst ha; rfl))
          (fun j hj => by simp [eqVars, liftE, mapOCE] at hj)
      · exact loopOK_liftE (hmapH _ (fun a ha j => by simp at ha; subst ha; rfl))
          (fun j hj => by simp [eqVars, liftE, mapOCE] at hj)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact loopOK_liftE (hmapH _ (fun a ha => by simp at ha))
        (fun j hj => by simp [eqVars, liftE, mapOCE, mapOQ, mapOT, tvar] at hj)
  | atMost n A r C =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    refine loopOK_liftE (hmapH _ (fun a ha => by simp [atMostCl] at ha)) (fun j hj => ?_)
    simp only [eqVars, liftE, mapOCE, atMostCl, hq, List.map_nil, List.append_nil] at hj
    have hjn := zEqs_var hj
    refine ⟨mapOA id Sum.inl id (.out (rsym r) (.z j)), ?_, rsym r, by simp [SAt.roleAt, mapOA, mapOT], hax⟩
    simp only [mapOCE, atMostCl, List.map_cons, List.mem_cons]
    exact Or.inr (List.mem_map.2 ⟨_, succBody_guard hjn, rfl⟩)
  | atLeastRec n r C A =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    refine loopOK_liftE (hmapH _ (fun a ha j => by simp [atLeastRec] at ha; subst ha; rfl))
      (fun j hj => ?_)
    simp only [eqVars, liftE, mapOCE, atLeastRec, hq, List.map_nil, List.append_nil] at hj
    have hjn := zEqs_var hj
    exact ⟨mapOA id Sum.inl id (.out (rsym r) (.z j)),
      List.mem_map.2 ⟨_, succBody_guard hjn, rfl⟩, rsym r, by simp [SAt.roleAt, mapOA, mapOT], hax⟩
  | func r =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    refine loopOK_liftE (hmapH _ (fun a ha => by simp [functionalCl] at ha)) (fun j hj => ?_)
    simp [eqVars, liftE, mapOCE, functionalCl, mapOQ, mapOT, tvar] at hj
    rcases hj with rfl | rfl
    · exact ⟨mapOA id Sum.inl id (.out (rsym r) (.z 0)), by simp [mapOCE, functionalCl], rsym r,
        by simp [SAt.roleAt, mapOA, mapOT], hax⟩
    · exact ⟨mapOA id Sum.inl id (.out (rsym r) (.z 1)), by simp [mapOCE, functionalCl], rsym r,
        by simp [SAt.roleAt, mapOA, mapOT], hax⟩

/-- **The loop-role condition from the source.** -/
theorem loopOK_src (hL : LoopSrc Lr O rs X Xs) (encs : List (Enc CN RN)) :
    ∀ oc ∈ kmSGX intro O rs X (mkS encs) Xs, LoopOK Lr oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 h0 with h1 | h1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
      refine loopOK_lift ?_
      rcases List.mem_append.1 hc with h2 | h2
      · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 h2
        exact headUp_map _ _ (headUp_trG hL c0 hc0)
      · exact headUp_of_noVar (noVar_mkS encs c h2)
    · exact loopOK_cardG hL oc0 h1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    refine ⟨fun j hj => by cases x <;> simp [eqVars, selfClG] at hj, fun a ha j R hR _ => ?_,
      fun R hR => ?_⟩
    · cases x <;> simp [selfClG] at ha <;> (try rcases ha with rfl | rfl) <;>
        simp [SAt.roleAt] at hR
    · cases x with
      | sub A S => simp [selfClG] at hR; subst hR; exact hL.self _ hx (by simp [SelfAx.Neg])
      | refl S => simp [selfClG] at hR; subst hR; exact hL.self _ hx (by simp [SelfAx.Neg])
      | sup _ _ => simp [selfClG] at hR
      | neg _ _ => simp [selfClG] at hR
      | irr _ => simp [selfClG] at hR

end Shapes

/-! ## End to end -/

section EndToEnd

open EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)} {Xs : List (SelfAx CN RN)}

attribute [local irreducible] saturateE runE

variable {fr : GF (elimGX intro O rs X encs Xs) → ℕ} {rid : GR (elimGX intro O rs X encs Xs) → ℕ}

local notation "RGX" => rustSetupE (finLE (elimGX intro O rs X encs Xs) (symsGX intro O rs X encs Xs)) fr rid

/-- **SRIQ with Self, end to end, with the source-level loop-role
condition**: if some set of roles contains the positive Self roles, is
closed upward under the told inclusions and the bridges, and contains no
counted role, one run of the engine instance with equality reads off exactly
the source's subsumptions. -/
theorem km_sriqgx_src_entails_iff {Lr : RSym RN → Prop} (hL : LoopSrc Lr O rs X Xs)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A B : CN) :
    (PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ∨
      unitG (.p (.c (gxname intro O rs X encs Xs B)) none) ∈
        saturateE RGX (.inl (some (gxname intro O rs X encs Xs A)))) ↔ SGXEntails O X Rb Xs A B :=
  km_sriqgx_entails_iff (loopOK_src hL encs) hfr hrid hcov hneg hcg hng htr henc hmir hsubT hX hinv
    hXs A B

theorem km_sriqgx_src_unsat_iff {Lr : RSym RN → Prop} (hL : LoopSrc Lr O rs X Xs)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A : CN) :
    PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ↔ SGXUnsat O X Rb Xs A :=
  km_sriqgx_unsat_iff (loopOK_src hL encs) hfr hrid hcov hneg hcg hng htr henc hmir hsubT hX hinv hXs A

theorem km_sriqgx_src_consistent_iff {Lr : RSym RN → Prop} (hL : LoopSrc Lr O rs X Xs)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) :
    PClause.bot ∉ saturateE RGX (.inl none) ↔ SGXConsistent O X Rb Xs :=
  km_sriqgx_consistent_iff (loopOK_src hL encs) hfr hrid hcov hneg hcg hng htr henc hmir hsubT hX hinv hXs

end EndToEnd

end ContextCalculus.CBAlg.FrontSRIQXL
