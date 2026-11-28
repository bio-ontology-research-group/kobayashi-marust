import ContextCalculus.CBAlg.ComposedI

/-!
# Identity assertions that the earlier statements excluded, and `⊤ ⊑ {o}`

`ComposedI` renames every individual to its `SameIndividual`
representative and excludes two cases: a `DifferentIndividuals` pair that
the renaming collapses, and a class of `SameIndividual` with several
nominal individuals (`RepOK.fixS`).  This module covers both, and the
engine's one-element-domain step (engine.rs `forced_domain_singleton`,
`add_domain_singleton_equalities`).

* `collapsed_diff_inconsistent`, `collapsed_diff_entails`: when the
  representatives of a `DifferentIndividuals` pair coincide, the source is
  inconsistent and entails every subsumption.  KM emits the empty clause
  for such a pair, so its answer (inconsistent) is exact.
* `RepN`, `renN`: representatives that may merge several nominal
  individuals; the renamed source keeps the representatives as nominals and
  adds `nom p ≡ nom (ρ p)` for every other nominal individual `p` (what the
  engine's renaming does to DL7 `→ nom p(p)` and DL8 `nom p(x) → x ≈ p`:
  they become `→ nom p(o)` and `nom p(x) → x ≈ o`).
  `fconsistentN_iff`, `fentailsN_iff`: the source has exactly the answers of
  the renamed one.
* `Forced`, `forced_singleton`: if Horn clauses over unary atoms of `x`, all
  valid for the source, force from `⊤` the body of a valid merge clause
  `B₁(x) ∧ … ∧ Bₙ(x) → x ≈ o`, then every model has the one element
  `ind o`; so the units `→ a ≈ o` that the engine adds are entailed, and
  adding them as `SameIndividual` pairs changes no answer
  (`singleton_consistent_iff`, `singleton_entails_iff`).
-/

namespace ContextCalculus.CBAlg.SameNom

open ContextCalculus.CBAlg Front FrontABox FrontQG FrontSRIQG AboxSep NomNeg Composed ComposedI

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] {nom : Ind → CN}

theorem ind_cls {ρ : Ind → Ind} {s : SrcI CN RN Ind}
    (hc : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)) {D : Type} {ind : Ind → D}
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
  exact (this _ (hc x)).symm

/-! ## A collapsed `DifferentIndividuals` pair -/

theorem collapsed_diff_model {ρ : Ind → Ind} {s : SrcI CN RN Ind}
    (hc : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)) {a b : Ind}
    (hab : (a, b) ∈ s.base.diffs) (hρ : ρ a = ρ b) {D : Type} {I : DInterp CN RN D}
    {ind : Ind → D} (hm : FModelI nom I ind s) : False := by
  have h1 := ind_cls hc hm.2 a
  have h2 := ind_cls hc hm.2 b
  exact hm.1.2.2.2 _ hab (by rw [← h1, ← h2, hρ])

/-- **A collapsed `DifferentIndividuals` pair makes the source
inconsistent.** -/
theorem collapsed_diff_inconsistent {ρ : Ind → Ind} {s : SrcI CN RN Ind}
    (hc : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)) {a b : Ind}
    (hab : (a, b) ∈ s.base.diffs) (hρ : ρ a = ρ b) : ¬ FConsistentI nom s :=
  fun ⟨_, _, _, _, hm⟩ => collapsed_diff_model hc hab hρ hm

theorem collapsed_diff_entails {ρ : Ind → Ind} {s : SrcI CN RN Ind}
    (hc : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)) {a b : Ind}
    (hab : (a, b) ∈ s.base.diffs) (hρ : ρ a = ρ b) (A B : CN) : FEntailsI nom s A B :=
  fun _ _ _ hm => (collapsed_diff_model hc hab hρ hm).elim

/-! ## Several nominal individuals in one class -/

/-- Representatives that may merge nominal individuals: a nominal's
representative is a nominal, and representatives are fixed. -/
structure RepN (ρ : Ind → Ind) (s : SrcI CN RN Ind) : Prop where
  same : ∀ p ∈ s.sames, ρ p.1 = ρ p.2
  cls : ∀ x, Relation.ReflTransGen (SameP s.sames) x (ρ x)
  idem : ∀ x, ρ (ρ x) = ρ x
  nomRep : ∀ o ∈ s.base.S, ρ o ∈ s.base.S

variable (nom) in
/-- `nom p ≡ nom (ρ p)` for the nominal individuals that are not
representatives. -/
def eqAx (ρ : Ind → Ind) (S : List Ind) : List (Axiom CN RN) :=
  (S.filter (fun o => ρ o ≠ o)).flatMap
    (fun p => [.sub (.atom (nom p)) (.atom (nom (ρ p))), .sub (.atom (nom (ρ p))) (.atom (nom p))])

variable (nom) in
/-- The renamed source: individuals renamed, the representatives as the
nominals, the merged nominal names equated with their representative's. -/
def renN (ρ : Ind → Ind) (s : Src CN RN Ind) : Src CN RN Ind :=
  ⟨s.O ++ eqAx nom ρ s.S, s.X, s.Rb, SameInd.ren ρ s.Ab, s.S.filter (fun o => ρ o = o),
    s.negs.map (fun p => (p.1, ρ p.2.1, ρ p.2.2)), s.diffs.map (fun p => (ρ p.1, ρ p.2))⟩

theorem dmodel_append {D : Type} {I : DInterp CN RN D} {O E : List (Axiom CN RN)} :
    DModel I (O ++ E) ↔ DModel I O ∧ DModel I E := by
  constructor
  · intro h
    exact ⟨fun ax hax => h ax (List.mem_append_left _ hax),
      fun ax hax => h ax (List.mem_append_right _ hax)⟩
  · rintro ⟨h1, h2⟩ ax hax
    rcases List.mem_append.1 hax with h | h
    · exact h1 ax h
    · exact h2 ax h

theorem mem_eqAx {ρ : Ind → Ind} {S : List Ind} {ax : Axiom CN RN} (h : ax ∈ eqAx nom ρ S) :
    ∃ p ∈ S, ρ p ≠ p ∧ (ax = .sub (.atom (nom p)) (.atom (nom (ρ p))) ∨
      ax = .sub (.atom (nom (ρ p))) (.atom (nom p))) := by
  obtain ⟨p, hp, hax⟩ := List.mem_flatMap.1 h
  rw [List.mem_filter] at hp
  refine ⟨p, hp.1, by simpa using hp.2, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  exact hax

theorem fmodelN_fwd {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepN ρ s) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (h : FModelI nom I ind s) :
    FModel nom I ind (renN nom ρ s.base) := by
  have hc := ind_cls hq.cls h.2
  obtain ⟨⟨⟨⟨hm, hX⟩, hR⟩, hcas, hras, hid⟩, hN, hneg, hdiff⟩ := h.1
  refine ⟨⟨⟨⟨dmodel_append.2 ⟨hm, fun ax hax => ?_⟩, hX⟩, hR⟩, fun p hp => ?_, fun p hp => ?_, hid⟩,
    fun o ho => hN o (List.mem_filter.1 ho).1, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, -, rfl | rfl⟩ := mem_eqAx hax
    · intro d hd
      have hd' : d = ind p := (hN p hp d).1 hd
      show I.conc (nom (ρ p)) d
      rw [hN _ (hq.nomRep p hp), hd', hc]
    · intro d hd
      have hd' : d = ind (ρ p) := (hN _ (hq.nomRep p hp) d).1 hd
      show I.conc (nom p) d
      rw [hN p hp, hd', hc]
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hcas q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hras q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hneg q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hdiff q hq'

theorem fmodelN_bwd {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepN ρ s) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (h : FModel nom I ind (renN nom ρ s.base)) :
    FModelI nom I (ind ∘ ρ) s := by
  classical
  obtain ⟨⟨⟨⟨hm, hX⟩, hR⟩, hcas, hras, hid⟩, hN, hneg, hdiff⟩ := h
  obtain ⟨hm1, hm2⟩ := dmodel_append.1 hm
  have hfix : ∀ o ∈ s.base.S, ∀ d, I.conc (nom (ρ o)) d ↔ d = ind (ρ o) := by
    intro o ho d
    exact hN _ (List.mem_filter.2 ⟨hq.nomRep o ho, by simpa using hq.idem o⟩) d
  refine ⟨⟨⟨⟨⟨hm1, hX⟩, hR⟩, fun p hp => hcas _ (List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => hras _ (List.mem_map.2 ⟨p, hp, rfl⟩), fun _ h => by cases h⟩, fun o ho d => ?_,
    fun p hp => hneg _ (List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => hdiff _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩, fun p hp => ?_⟩
  · simp only [Function.comp]
    by_cases hro : ρ o = o
    · rw [hro]; exact hN o (List.mem_filter.2 ⟨ho, by simpa using hro⟩) d
    · have hmem : ∀ ax : Axiom CN RN, (ax = .sub (.atom (nom o)) (.atom (nom (ρ o))) ∨
          ax = .sub (.atom (nom (ρ o))) (.atom (nom o))) → ax ∈ eqAx nom ρ s.base.S := by
        intro ax hax
        exact List.mem_flatMap.2 ⟨o, List.mem_filter.2 ⟨ho, by simpa using hro⟩, by
          rcases hax with rfl | rfl <;> simp⟩
      have h1 := hm2 _ (hmem _ (.inl rfl))
      have h2 := hm2 _ (hmem _ (.inr rfl))
      rw [← hfix o ho d]
      exact ⟨h1 d, h2 d⟩
  · simp only [Function.comp, hq.same p hp]

theorem fconsistentN_iff {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepN ρ s) :
    FConsistentI nom s ↔ FConsistent nom (renN nom ρ s.base) :=
  ⟨fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind, hne, fmodelN_fwd hq h⟩,
    fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind ∘ ρ, hne, fmodelN_bwd hq h⟩⟩

theorem fentailsN_iff {ρ : Ind → Ind} {s : SrcI CN RN Ind} (hq : RepN ρ s) (A B : CN) :
    FEntailsI nom s A B ↔ FEntails nom (renN nom ρ s.base) A B :=
  ⟨fun h D I ind hm => h D I (ind ∘ ρ) (fmodelN_bwd hq hm),
    fun h D I ind hm => h D I ind (fmodelN_fwd hq hm)⟩

/-! ## A forced one-element domain -/

/-- The Horn closure from `⊤` (engine.rs `forced_domain_singleton`). -/
inductive Forced (horn : List (List CN × CN)) : CN → Prop
  | step (b : List CN) (h : CN) : (b, h) ∈ horn → (∀ c ∈ b, Forced horn c) → Forced horn h

variable (nom) in
/-- The Horn clauses hold in every model of the source. -/
def HornValid (s : SrcI CN RN Ind) (horn : List (List CN × CN)) : Prop :=
  ∀ p ∈ horn, ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), FModelI nom I ind s →
    ∀ d, (∀ c ∈ p.1, I.conc c d) → I.conc p.2 d

variable (nom) in
/-- The merge clause `B₁(x) ∧ … ∧ Bₙ(x) → x ≈ o` holds in every model. -/
def MergeValid (s : SrcI CN RN Ind) (b : List CN) (o : Ind) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), FModelI nom I ind s →
    ∀ d, (∀ c ∈ b, I.conc c d) → d = ind o

theorem forced_true {s : SrcI CN RN Ind} {horn : List (List CN × CN)} (hh : HornValid nom s horn)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hm : FModelI nom I ind s) :
    ∀ {c}, Forced horn c → ∀ d, I.conc c d := by
  intro c hc
  induction hc with
  | step b h hmem _ ih => exact fun d => hh _ hmem D I ind hm d (fun c hc => ih c hc d)

/-- **A forced one-element domain**: every element is `ind o`. -/
theorem forced_singleton {s : SrcI CN RN Ind} {horn : List (List CN × CN)} {b : List CN} {o : Ind}
    (hh : HornValid nom s horn) (hmv : MergeValid nom s b o) (hf : ∀ c ∈ b, Forced horn c)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hm : FModelI nom I ind s) (d : D) :
    d = ind o :=
  hmv D I ind hm d (fun c hc => forced_true hh hm (hf c hc) d)

/-- The source with the engine's units `a ≈ o` added as `SameIndividual`
pairs. -/
def addSames (s : SrcI CN RN Ind) (L : List Ind) (o : Ind) : SrcI CN RN Ind :=
  ⟨s.base, s.sames ++ L.map (fun a => (a, o))⟩

theorem fmodel_addSames {s : SrcI CN RN Ind} {horn : List (List CN × CN)} {b : List CN} {o : Ind}
    (hh : HornValid nom s horn) (hmv : MergeValid nom s b o) (hf : ∀ c ∈ b, Forced horn c)
    (L : List Ind) {D : Type} {I : DInterp CN RN D} {ind : Ind → D} :
    FModelI nom I ind (addSames s L o) ↔ FModelI nom I ind s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (List.mem_append_left _ hp)⟩
  · intro hm
    refine ⟨hm.1, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact hm.2 p hp
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
      rw [forced_singleton hh hmv hf hm (ind a)]

theorem singleton_consistent_iff {s : SrcI CN RN Ind} {horn : List (List CN × CN)} {b : List CN}
    {o : Ind} (hh : HornValid nom s horn) (hmv : MergeValid nom s b o)
    (hf : ∀ c ∈ b, Forced horn c) (L : List Ind) :
    FConsistentI nom (addSames s L o) ↔ FConsistentI nom s :=
  ⟨fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind, hne, (fmodel_addSames hh hmv hf L).1 h⟩,
    fun ⟨D, I, ind, hne, h⟩ => ⟨D, I, ind, hne, (fmodel_addSames hh hmv hf L).2 h⟩⟩

theorem singleton_entails_iff {s : SrcI CN RN Ind} {horn : List (List CN × CN)} {b : List CN}
    {o : Ind} (hh : HornValid nom s horn) (hmv : MergeValid nom s b o)
    (hf : ∀ c ∈ b, Forced horn c) (L : List Ind) (A B : CN) :
    FEntailsI nom (addSames s L o) A B ↔ FEntailsI nom s A B :=
  ⟨fun h D I ind hm => h D I ind ((fmodel_addSames hh hmv hf L).2 hm),
    fun h D I ind hm => h D I ind ((fmodel_addSames hh hmv hf L).1 hm)⟩

end ContextCalculus.CBAlg.SameNom
