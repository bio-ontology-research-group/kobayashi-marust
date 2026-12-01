import ContextCalculus.CBAlg.FrontSRIQ

/-!
# Number restrictions with inverse roles and complex fillers

`FrontQ` takes cardinality axioms over class names and named roles.  KM's
normaliser (`Clausifier::define`) names a complex filler or left-hand side
by its definer and resolves an inverse role to its `__inv__` copy with the
two bridges.  Here a cardinality axiom (`CAxG`) has arbitrary concepts in
negation normal form as left-hand side and filler and an arbitrary role
(named or inverse): `A ⊑ ≥ n r.C`, `A ⊑ ≤ n r.C`, `≥ n r.C ⊑ A`,
`Functional(r)` (and so `InverseFunctional(s)` as `Functional(s⁻)`).
`trQG` emits `Front.tr`'s clauses, the definer clauses of every left-hand
side and filler (`axDefs`), and FrontCard's clauses over the definers `qn A`,
`qn C` and the role symbol `rsym r`.

Proved: `trQG_entails_iff`, `trQG_unsat_iff`, `trQG_consistent_iff` (the
clause set has exactly the source's answers, given bridges for the inverted
roles and the `∀` introduction for the concepts of the cardinality axioms),
the side conditions `trQG_guarded`, `trQG_ineq`, and the end-to-end
theorems for one engine run `km_qg_rust_entails_iff` (and `unsat`,
`consistent`).  KM introduces one more definer for the restriction itself
(`Q_A → Q_{≥ n r.C}`, `Q_{≥ n r.C} → …`); the clause set here skips that
renaming step, which does not change any answer over class names.
-/

namespace ContextCalculus.CBAlg.FrontQG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontCard EqGlobal FrontSRIQ

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

/-- Cardinality axioms with concepts and roles. -/
inductive CAxG (CN RN : Type) where
  /-- `A ⊑ ≥ n r.C` -/
  | atLeast : ℕ → Concept CN RN → Role RN → Concept CN RN → CAxG CN RN
  /-- `A ⊑ ≤ n r.C` -/
  | atMost : ℕ → Concept CN RN → Role RN → Concept CN RN → CAxG CN RN
  /-- `≥ n r.C ⊑ A` -/
  | atLeastRec : ℕ → Role RN → Concept CN RN → Concept CN RN → CAxG CN RN
  /-- `Functional(r)` -/
  | func : Role RN → CAxG CN RN

section DSem

variable {D : Type} (I : DInterp CN RN D)

/-- `d ∈ ≥ n r.C`. -/
def ALS (n : ℕ) (r : Role RN) (C : Concept CN RN) (d : D) : Prop :=
  ∃ s : Fin n → D, Function.Injective s ∧ ∀ i, evalR I r d (s i) ∧ ext I C (s i)

def GHolds : CAxG CN RN → Prop
  | .atLeast n A r C => ∀ d, ext I A d → ALS I n r C d
  | .atMost n A r C => ∀ d, ext I A d → ¬ ALS I (n + 1) r C d
  | .atLeastRec n r C A => ∀ d, ALS I n r C d → ext I A d
  | .func r => ∀ d e₁ e₂, evalR I r d e₁ → evalR I r d e₂ → e₁ = e₂

def GModel (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) : Prop :=
  DModel I O ∧ ∀ ax ∈ X, GHolds I ax

end DSem

def GEntails (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), GModel I O X → ∀ d, I.conc A d → I.conc B d

def GUnsat (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), GModel I O X → ∀ d, ¬ I.conc A d

def GConsistent (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ GModel I O X

/-! ## The clauses -/

local notation "OCE" => OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)
local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)

/-- The clauses of the `k`-th cardinality axiom over the definers. -/
def cardClG (k : ℕ) : CAxG CN RN → List OCE
  | .atLeast n A r C => atLeastCl (qn A) (qn C) (rsym r) n (fun i => .inr (k, i.val))
  | .atMost n A r C => [atMostCl (qn A) (qn C) (rsym r) n]
  | .atLeastRec n r C A => [atLeastRec (qn A) (qn C) (rsym r) n]
  | .func r => [functionalCl (rsym r)]

def cardG (X : List (CAxG CN RN)) : List OCE :=
  (List.finRange X.length).flatMap (fun k => cardClG k.val (X.get k))

variable (intro : Concept CN RN → Bool)

/-- The definer clauses of the concepts of a cardinality axiom. -/
def axDefs : CAxG CN RN → List OC
  | .atLeast _ A _ C => defs intro A ++ defs intro C
  | .atMost _ A _ C => defs intro A ++ defs intro C
  | .atLeastRec _ _ C A => defs intro A ++ defs intro C
  | .func _ => []

def trG (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) : List OC :=
  Front.tr intro O rs ++ X.flatMap (axDefs intro)

/-- KM's clausification with general number restrictions. -/
def trQG (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) : List OCE :=
  (trG intro O rs X).map embedC ++ cardG X

/-- Bridges for the inverted roles of the cardinality axioms. -/
def CovG (rs : List RN) : CAxG CN RN → Prop
  | .atLeast _ A r C => ConOK rs A ∧ ConOK rs C ∧ RoleOK rs r
  | .atMost _ A r C => ConOK rs A ∧ ConOK rs C ∧ RoleOK rs r
  | .atLeastRec _ r C A => ConOK rs A ∧ ConOK rs C ∧ RoleOK rs r
  | .func r => RoleOK rs r

/-- The `∀` introduction for the concepts of the cardinality axioms. -/
def NegG : CAxG CN RN → Prop
  | .atLeast _ A _ C => NegOK intro A ∧ NegOK intro C
  | .atMost _ A _ C => NegOK intro A ∧ NegOK intro C
  | .atLeastRec _ _ C A => NegOK intro A ∧ NegOK intro C
  | .func _ => True

/-! ## From a model of the clauses to a model of the axioms -/

section Reduct

variable {intro}
variable {D : Type} {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}

theorem gholds_red (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D)
    (hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI J) oc) (k : ℕ) {ax : CAxG CN RN}
    (hc : CovG rs ax) (hn : NegG intro ax) (hd : ∀ oc ∈ axDefs intro ax, HoldsC (resI J) oc)
    (h : ModelE J (cardClG k ax)) : GHolds (red (resI J)) ax := by
  have hR : ∀ {r : Role RN}, RoleOK rs r → ∀ d e, evalR (red (resI J)) r d e ↔ J.role (rsym r) d e :=
    fun hr d e => evalR_red hb hr d e
  cases ax with
  | atLeast n A r C =>
    obtain ⟨hA, hC, hr⟩ := hc
    have eA := red_ext intro hb A hA (fun oc h => hd oc (List.mem_append_left _ h))
    have eC := red_ext intro hb C hC (fun oc h => hd oc (List.mem_append_right _ h))
    intro d hd'
    obtain ⟨s, hinj, hs⟩ := atLeast_sound J h d (eA.2 hn.1 d hd')
    exact ⟨s, hinj, fun i => ⟨(hR hr _ _).2 (hs i).1, eC.1 _ (hs i).2⟩⟩
  | atMost n A r C =>
    obtain ⟨hA, hC, hr⟩ := hc
    have eA := red_ext intro hb A hA (fun oc h => hd oc (List.mem_append_left _ h))
    have eC := red_ext intro hb C hC (fun oc h => hd oc (List.mem_append_right _ h))
    intro d hd' ⟨s, hinj, hs⟩
    exact (atMost_iff J).1 h d (eA.2 hn.1 d hd') s
      (fun i => ⟨(hR hr _ _).1 (hs i).1, eC.2 hn.2 _ (hs i).2⟩) hinj
  | atLeastRec n r C A =>
    obtain ⟨hA, hC, hr⟩ := hc
    have eA := red_ext intro hb A hA (fun oc h => hd oc (List.mem_append_left _ h))
    have eC := red_ext intro hb C hC (fun oc h => hd oc (List.mem_append_right _ h))
    intro d ⟨s, hinj, hs⟩
    exact eA.1 d ((atLeastRec_iff J).1 h d
      ⟨s, hinj, fun i => ⟨(hR hr _ _).1 (hs i).1, eC.2 hn.2 _ (hs i).2⟩⟩)
  | func r =>
    intro d e₁ e₂ h₁ h₂
    exact (functional_iff J).1 h d e₁ e₂ ((hR hc _ _).1 h₁) ((hR hc _ _).1 h₂)

theorem red_gmodel (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D} (hJ : ModelE J (trQG intro O rs X)) :
    GModel (red (resI J)) O X := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ
  have hm : Model (resI J) (trG intro O rs X) := (modelE_embed J _).1 h1
  have htr : Model (resI J) (Front.tr intro O rs) := fun oc h => hm oc (List.mem_append_left _ h)
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI J) oc := fun r hr oc hoc =>
    htr oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  refine ⟨red_model intro hcov hneg htr, fun ax hax => ?_⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hax
  exact gholds_red J hb k.val (hcg _ hax) (hng _ hax)
    (fun oc h => hm oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hax, h⟩)))
    (fun oc h => h2 oc (List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩))

end Reduct

/-! ## From a model of the axioms to a Skolem model of the clauses -/

section Skolem

variable {D : Type} (I : DInterp CN RN D) (X : List (CAxG CN RN))

open Classical in
noncomputable def witG (n : ℕ) (A : Concept CN RN) (r : Role RN) (C : Concept CN RN) (d : D) : Fin n → D :=
  if h : ext I A d ∧ ALS I n r C d then Classical.choose h.2 else fun _ => d

theorem witG_spec {n : ℕ} {A C : Concept CN RN} {r : Role RN} {d : D}
    (h : GHolds I (.atLeast n A r C)) (hA : ext I A d) :
    Function.Injective (witG I n A r C d) ∧
      ∀ i, evalR I r d (witG I n A r C d i) ∧ ext I C (witG I n A r C d i) := by
  have hex : ext I A d ∧ ALS I n r C d := ⟨hA, h d hA⟩
  unfold witG
  rw [dif_pos hex]
  exact Classical.choose_spec hex.2

noncomputable def cardFnG (k i : ℕ) (d : D) : D :=
  if hk : k < X.length then
    match X.get ⟨k, hk⟩ with
    | .atLeast n A r C => if hi : i < n then witG I n A r C d ⟨i, hi⟩ else d
    | _ => d
  else d

noncomputable def skQG : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D :=
  ⟨(sk I).conc, (sk I).role, fun g => match g with
    | .inl g => (sk I).fn g
    | .inr (k, i) => cardFnG I X k i⟩

theorem skQG_card {k : Fin X.length} (h : GHolds I (X.get k)) :
    ModelE (skQG I X) (cardClG k.val (X.get k)) := by
  have hget : ∀ ax, X.get k = ax → GHolds I ax → ModelE (skQG I X) (cardClG k.val ax) := by
    intro ax hax h
    cases ax with
    | atLeast n A r C =>
      refine atLeastCl_of_wit (fun d hA => ?_)
      have hA' : ext I A d := (sk_qn I A d).1 hA
      have hfn : ∀ i : Fin n, (skQG I X).fn (.inr (k.val, i.val)) d = witG I n A r C d i := by
        intro i
        show cardFnG I X k.val i.val d = _
        unfold cardFnG
        rw [dif_pos k.2]
        have : X.get ⟨k.val, k.2⟩ = .atLeast n A r C := hax
        simp only [this, dif_pos i.2]
      obtain ⟨hinj, hs⟩ := witG_spec I h hA'
      refine ⟨fun i j hij => hinj (by simpa only [hfn] using hij), fun i => ?_⟩
      rw [hfn]
      exact ⟨(sk_role I r _ _).2 (hs i).1, (sk_qn I C _).2 (hs i).2⟩
    | atMost n A r C =>
      refine (atMost_iff _).2 (fun d hA s hs hinj => h d ((sk_qn I A d).1 hA) ⟨s, hinj, fun i =>
        ⟨(sk_role I r _ _).1 (hs i).1, (sk_qn I C _).1 (hs i).2⟩⟩)
    | atLeastRec n r C A =>
      refine (atLeastRec_iff _).2 (fun d ⟨s, hinj, hs⟩ => (sk_qn I A d).2 (h d ⟨s, hinj, fun i =>
        ⟨(sk_role I r _ _).1 (hs i).1, (sk_qn I C _).1 (hs i).2⟩⟩))
    | func r =>
      exact (functional_iff _).2 (fun d e₁ e₂ h₁ h₂ =>
        h d e₁ e₂ ((sk_role I r _ _).1 h₁) ((sk_role I r _ _).1 h₂))
  exact hget _ rfl h

theorem skQG_model {O : List (Axiom CN RN)} (hI : GModel I O X) (rs : List RN) :
    ModelE (skQG I X) (trQG intro O rs X) := by
  refine modelE_app.2 ⟨(modelE_embed _ _).2 (fun oc hoc => ?_), fun oc hoc => ?_⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact sk_model intro I hI.1 rs oc h
    · obtain ⟨ax, -, h⟩ := List.mem_flatMap.1 h
      cases ax with
      | atLeast n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact sk_defs intro I A oc h
        · exact sk_defs intro I C oc h
      | atMost n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact sk_defs intro I A oc h
        · exact sk_defs intro I C oc h
      | atLeastRec n r C A =>
        rcases List.mem_append.1 h with h | h
        · exact sk_defs intro I A oc h
        · exact sk_defs intro I C oc h
      | func r => cases h
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
    exact skQG_card I X (hI.2 _ (List.get_mem X k)) oc hk

end Skolem

/-! ## Correctness -/

section Correct

variable {intro}
variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}

theorem trQG_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (A B : CN) :
    GEntails O X A B ↔ EntailsE (trQG intro O rs X) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red (resI J)) (red_gmodel hcov hneg hcg hng hJ) d hA
  · intro h D I hI d hA
    exact h D (skQG I X) (skQG_model intro I X hI rs) d hA

theorem trQG_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (A : CN) :
    GUnsat O X A ↔ UnsatE (trQG intro O rs X) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red (resI J)) (red_gmodel hcov hneg hcg hng hJ) d hA
  · intro h D I hI d hA
    exact h D (skQG I X) (skQG_model intro I X hI rs) d hA

theorem trQG_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) :
    GConsistent O X ↔
      ∃ (D : Type) (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D), ModelE J (trQG intro O rs X) ∧
        Nonempty D := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, skQG I X, skQG_model intro I X hI rs, hne⟩
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, red (resI J), hne, red_gmodel hcov hneg hcg hng hJ⟩

theorem cardG_ineq (X : List (CAxG CN RN)) : IneqOK (cardG X) := by
  intro oc hoc p hp
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
  have hsub : ∀ oc ∈ cardClG k.val (X.get k), oc ∈ cardG X := fun oc h =>
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩
  generalize X.get k = ax at hk hsub
  cases ax with
  | atLeast n A r B => exact atLeastCl_ineq hsub oc hk p hp
  | atMost n A r B =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk; simp [atMostCl] at hp
  | atLeastRec n r B A =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk; simp [atLeastRec] at hp
  | func r =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk; simp [functionalCl] at hp

theorem trQG_ineq : IneqOK (trQG intro O rs X) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    simp [embedC] at hp
  · have hc := cardG_ineq X oc h p hp
    exact ⟨creates_mono (fun c hc => List.mem_append_right _ hc) hc.1,
      creates_mono (fun c hc => List.mem_append_right _ hc) hc.2⟩

theorem trQG_guarded : ∀ oc ∈ trQG intro O rs X, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    refine embedC_guarded ?_
    rcases List.mem_append.1 h0 with h0 | h0
    · exact tr_guarded intro O rs oc0 h0
    · obtain ⟨ax, -, h⟩ := List.mem_flatMap.1 h0
      cases ax with
      | atLeast n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact defs_guarded intro A oc0 h
        · exact defs_guarded intro C oc0 h
      | atMost n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact defs_guarded intro A oc0 h
        · exact defs_guarded intro C oc0 h
      | atLeastRec n r C A =>
        rcases List.mem_append.1 h with h | h
        · exact defs_guarded intro A oc0 h
        · exact defs_guarded intro C oc0 h
      | func r => cases h
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    generalize X.get k = ax at hk
    cases ax with
    | atLeast n A r B => exact atLeastCl_guarded oc hk
    | atMost n A r B =>
      simp only [cardClG, List.mem_singleton] at hk; subst hk; exact atMostCl_guarded
    | atLeastRec n r B A =>
      simp only [cardClG, List.mem_singleton] at hk; subst hk; exact atLeastRec_guarded
    | func r =>
      simp only [cardClG, List.mem_singleton] at hk; subst hk; exact functionalCl_guarded

end Correct

/-! ## End to end: one run of the engine -/

section EndToEnd

open EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)}

variable (intro O rs X) in
def symsG : Finset (CSym CN RN) := symsCE (trQG intro O rs X) ∪ Finset.univ.image Sum.inl

variable (intro O rs X) in
def gname (A : CN) : FinOf (symsG intro O rs X) := pull _ (.inl A)

theorem mem_symsG (A : CN) : (.inl A : CSym CN RN) ∈ symsG intro O rs X :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

attribute [local irreducible] saturateE runE

variable {fr : GF (trQG intro O rs X) → ℕ} {rid : GR (trQG intro O rs X) → ℕ}

local notation "RQ" => rustSetupE (finLE (trQG intro O rs X) (symsG intro O rs X)) fr rid

/-- **End to end with general number restrictions, subsumption for every
pair**: inverse roles and complex fillers and left-hand sides. -/
theorem km_qg_rust_entails_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (A B : CN) :
    (PClause.bot ∈ saturateE RQ (.inl (some (gname intro O rs X A))) ∨
      unitG (.p (.c (gname intro O rs X B)) none) ∈
        saturateE RQ (.inl (some (gname intro O rs X A)))) ↔ GEntails O X A B :=
  (km_gen_rust_entails_iff trQG_guarded trQG_ineq Finset.subset_union_left hfr hrid
    (mem_symsG A) (mem_symsG B)).trans (trQG_entails_iff hcov hneg hcg hng A B).symm

theorem km_qg_rust_unsat_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (A : CN) :
    PClause.bot ∈ saturateE RQ (.inl (some (gname intro O rs X A))) ↔ GUnsat O X A :=
  (km_gen_rust_unsat_iff trQG_guarded trQG_ineq Finset.subset_union_left hfr hrid
    (mem_symsG A)).trans (trQG_unsat_iff hcov hneg hcg hng A).symm

theorem km_qg_rust_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) :
    PClause.bot ∉ saturateE RQ (.inl none) ↔ GConsistent O X :=
  (km_gen_rust_consistent_iff trQG_guarded trQG_ineq Finset.subset_union_left hfr hrid).trans
    (trQG_consistent_iff hcov hneg hcg hng).symm

end EndToEnd

end ContextCalculus.CBAlg.FrontQG
