import ContextCalculus.CBAlg.Front
import ContextCalculus.CBAlg.FrontCard

/-!
# The frontend for whole ontologies with number restrictions

An ontology here is a list of ALCHI axioms (`Front.Axiom`, clausified by
`Front.tr`) together with a list of cardinality axioms in KM's normal form
(`Clausifier::define`, normalise.rs, default options): `A ⊑ ≥ n r.B`,
`A ⊑ ≤ n r.B`, `≥ n r.B ⊑ A` and `Functional(r)`, for names `A`, `B` and a
named role `r` (complex fillers and left-hand sides are named by definers
first, which is the ALCHI part).  `trQ` emits `Front.tr`'s clauses (as
clauses with equality, no equations) and, for the `k`-th cardinality axiom,
FrontCard's clauses with Skolem symbols `(k, i)`.

Proved: `trQ_entails_iff`, `trQ_unsat_iff`, `trQ_consistent_iff` (the
translation preserves and reflects subsumption between names,
unsatisfiability of names, and consistency, equality read as identity), and
the side conditions of the completeness theorem with equality:
`trQ_guarded` (`GuardedE` for every clause) and `trQ_ineq` (`IneqOK`).
-/

namespace ContextCalculus.CBAlg.FrontQ

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.EqGlobal
  ContextCalculus.CBAlg.FrontCard

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

/-! ## Cardinality axioms -/

inductive CAx (CN RN : Type) where
  /-- `A ⊑ ≥ n r.B` -/
  | atLeast : ℕ → CN → RN → CN → CAx CN RN
  /-- `A ⊑ ≤ n r.B` -/
  | atMost : ℕ → CN → RN → CN → CAx CN RN
  /-- `≥ n r.B ⊑ A` -/
  | atLeastRec : ℕ → RN → CN → CN → CAx CN RN
  /-- `Functional(r)` -/
  | func : RN → CAx CN RN

section DSem

variable {D : Type} (I : DInterp CN RN D)

def CHolds : CAx CN RN → Prop
  | .atLeast n A r B => ∀ d, I.conc A d →
      ∃ s : Fin n → D, Function.Injective s ∧ ∀ i, I.role r d (s i) ∧ I.conc B (s i)
  | .atMost n A r B => ∀ d, I.conc A d → ∀ s : Fin (n + 1) → D,
      (∀ i, I.role r d (s i) ∧ I.conc B (s i)) → ¬ Function.Injective s
  | .atLeastRec n r B A => ∀ d,
      (∃ s : Fin n → D, Function.Injective s ∧ ∀ i, I.role r d (s i) ∧ I.conc B (s i)) →
      I.conc A d
  | .func r => ∀ d e₁ e₂, I.role r d e₁ → I.role r d e₂ → e₁ = e₂

def QModel (O : List (Axiom CN RN)) (X : List (CAx CN RN)) : Prop :=
  DModel I O ∧ ∀ ax ∈ X, CHolds I ax

end DSem

def QEntails (O : List (Axiom CN RN)) (X : List (CAx CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), QModel I O X → ∀ d, I.conc A d → I.conc B d

def QUnsat (O : List (Axiom CN RN)) (X : List (CAx CN RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), QModel I O X → ∀ d, ¬ I.conc A d

def QConsistent (O : List (Axiom CN RN)) (X : List (CAx CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ QModel I O X

/-! ## The clauses -/

/-- Function symbols: `Front`'s Skolem functions and the `i`-th successor of
the `k`-th cardinality axiom. -/
abbrev FQ (CN RN : Type) := FSym CN RN ⊕ (ℕ × ℕ)

/-- A direct instance (the derived one is too deep for nested searches such
as `DecidableEq (Option {x // x ∈ S})`). -/
instance FQ.instDecEq : DecidableEq (FQ CN RN) :=
  inferInstanceAs (DecidableEq (FSym CN RN ⊕ (ℕ × ℕ)))

local notation "OCE" => OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)

def liftT : OT (FSym CN RN) → OT (FQ CN RN)
  | .z j => .z j
  | .f g => .f (.inl g)

def liftA : OA (FSym CN RN) (CSym CN RN) (RSym RN) → OA (FQ CN RN) (CSym CN RN) (RSym RN)
  | .cx B => .cx B
  | .cn B t => .cn B (liftT t)
  | .out R t => .out R (liftT t)
  | .inn R t => .inn R (liftT t)

/-- An equality-free clause as a clause with equality. -/
def embedC (oc : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) : OCE :=
  ⟨oc.body.map liftA, oc.head.map liftA, [], []⟩

/-- The clauses of the `k`-th cardinality axiom. -/
def cardCl (k : ℕ) : CAx CN RN → List OCE
  | .atLeast n A r B => atLeastCl (.inl A) (.inl B) (.inl r) n (fun i => .inr (k, i.val))
  | .atMost n A r B => [atMostCl (.inl A) (.inl B) (.inl r) n]
  | .atLeastRec n r B A => [atLeastRec (.inl A) (.inl B) (.inl r) n]
  | .func r => [functionalCl (.inl r)]

variable (intro : Concept CN RN → Bool)

/-- KM's clausification of an ontology with number restrictions. -/
def trQ (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAx CN RN)) : List OCE :=
  (tr intro O rs).map embedC ++ (List.finRange X.length).flatMap (fun k => cardCl k.val (X.get k))

/-! ## Semantics of the lifted clauses -/

section Lift

variable {D : Type} (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D)

/-- The restriction to `Front`'s Skolem functions. -/
def resI : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D := ⟨J.conc, J.role, fun g => J.fn (.inl g)⟩

theorem evalO_lift (d : D) (e : ℕ → D) (t : OT (FSym CN RN)) :
    evalO J d e (liftT t) = evalO (resI J) d e t := by
  cases t <;> rfl

theorem holdsO_lift (d : D) (e : ℕ → D) (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) :
    holdsO J d e (liftA a) ↔ holdsO (resI J) d e a := by
  cases a <;> simp only [liftA, holdsO, evalO_lift] <;> exact Iff.rfl

theorem modelE_embed (L : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))) :
    ModelE J (L.map embedC) ↔ Model (resI J) L := by
  constructor
  · intro h oc hoc d e hb
    rcases h _ (List.mem_map_of_mem hoc) d e (fun a ha => by
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        exact (holdsO_lift J d e a').2 (hb a' ha')) with ⟨a, ha, hh⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      exact ⟨a', ha', (holdsO_lift J d e a').1 hh⟩
    · cases h
    · cases h
  · intro h oc hoc d e hb
    obtain ⟨oc', hoc', rfl⟩ := List.mem_map.1 hoc
    obtain ⟨a, ha, hh⟩ := h oc' hoc' d e (fun a ha =>
      (holdsO_lift J d e a).1 (hb _ (List.mem_map_of_mem ha)))
    exact Or.inl ⟨liftA a, List.mem_map_of_mem ha, (holdsO_lift J d e a).2 hh⟩

end Lift

theorem modelE_append {D : Type} {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
    {L M : List OCE} : ModelE J (L ++ M) ↔ ModelE J L ∧ ModelE J M := by
  constructor
  · intro h
    exact ⟨fun oc hoc => h oc (List.mem_append_left _ hoc),
      fun oc hoc => h oc (List.mem_append_right _ hoc)⟩
  · rintro ⟨h1, h2⟩ oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact h1 oc h
    · exact h2 oc h

theorem modelE_card {D : Type} {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
    {X : List (CAx CN RN)} :
    ModelE J ((List.finRange X.length).flatMap (fun k => cardCl k.val (X.get k))) ↔
      ∀ k : Fin X.length, ModelE J (cardCl k.val (X.get k)) := by
  constructor
  · intro h k oc hoc
    exact h oc (List.mem_flatMap.2 ⟨k, List.mem_finRange _, hoc⟩)
  · intro h oc hoc
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
    exact h k oc hk

/-! ## From a model of the clauses to a model of the axioms -/

section Reduct

variable {D : Type} (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D)

theorem cholds_red (k : ℕ) {ax : CAx CN RN} (h : ModelE J (cardCl k ax)) :
    CHolds (red (resI J)) ax := by
  cases ax with
  | atLeast n A r B => exact atLeast_sound J h
  | atMost n A r B => exact (atMost_iff J).1 h
  | atLeastRec n r B A => exact (atLeastRec_iff J).1 h
  | func r => exact (functional_iff J).1 h

end Reduct

/-! ## From a model of the axioms to a Skolem model of the clauses -/

section Skolem

variable {D : Type} (I : DInterp CN RN D) (X : List (CAx CN RN))

open Classical in
/-- The successor witnesses of a `≥` axiom. -/
noncomputable def wit (n : ℕ) (A : CN) (r : RN) (B : CN) (d : D) : Fin n → D :=
  if h : I.conc A d ∧ ∃ s : Fin n → D, Function.Injective s ∧ ∀ i, I.role r d (s i) ∧ I.conc B (s i)
  then Classical.choose h.2 else fun _ => d

theorem wit_spec {n : ℕ} {A : CN} {r : RN} {B : CN} {d : D}
    (h : CHolds I (.atLeast n A r B)) (hA : I.conc A d) :
    Function.Injective (wit I n A r B d) ∧
      ∀ i, I.role r d (wit I n A r B d i) ∧ I.conc B (wit I n A r B d i) := by
  have hex : I.conc A d ∧ ∃ s : Fin n → D, Function.Injective s ∧
      ∀ i, I.role r d (s i) ∧ I.conc B (s i) := ⟨hA, h d hA⟩
  unfold wit
  rw [dif_pos hex]
  exact Classical.choose_spec hex.2

/-- The Skolem function of the `i`-th successor of the `k`-th axiom. -/
noncomputable def cardFn (k i : ℕ) (d : D) : D :=
  if hk : k < X.length then
    match X.get ⟨k, hk⟩ with
    | .atLeast n A r B => if hi : i < n then wit I n A r B d ⟨i, hi⟩ else d
    | _ => d
  else d

/-- The Skolem expansion with the cardinality successors. -/
noncomputable def skQ : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D :=
  ⟨(sk I).conc, (sk I).role, fun g => match g with
    | .inl g => (sk I).fn g
    | .inr (k, i) => cardFn I X k i⟩

theorem resI_skQ : resI (skQ I X) = sk I := rfl

theorem atLeastCl_of_wit {q C : CSym CN RN} {R : RSym RN} {n : ℕ} {sk' : Fin n → FQ CN RN}
    {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
    (hw : ∀ d, J.conc q d → Function.Injective (fun i => J.fn (sk' i) d) ∧
      ∀ i, J.role R d (J.fn (sk' i) d) ∧ J.conc C (J.fn (sk' i) d)) :
    ModelE J (atLeastCl q C R n sk') := by
  intro oc hoc d e hb
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have hq : J.conc q d := hb _ (List.mem_singleton_self _)
      exact Or.inl ⟨_, List.mem_singleton_self _, ((hw d hq).2 i).1⟩
    · have hq : J.conc q d := hb _ (List.mem_singleton_self _)
      exact Or.inl ⟨_, List.mem_singleton_self _, ((hw d hq).2 i).2⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have hq : J.conc q d := hb _ (List.mem_singleton_self _)
    refine Or.inr (Or.inr ⟨_, List.mem_singleton_self _, fun heq => ?_⟩)
    have := (hw d hq).1 heq
    exact absurd this (ne_of_lt (mem_pairs.1 hp))

theorem skQ_card {k : Fin X.length} (h : CHolds I (X.get k)) :
    ModelE (skQ I X) (cardCl k.val (X.get k)) := by
  have hget : ∀ ax, X.get k = ax → CHolds I ax → ModelE (skQ I X) (cardCl k.val ax) := by
    intro ax hax h
    cases ax with
    | atLeast n A r B =>
      refine atLeastCl_of_wit (fun d hA => ?_)
      have hfn : ∀ i : Fin n, (skQ I X).fn (.inr (k.val, i.val)) d = wit I n A r B d i := by
        intro i
        show cardFn I X k.val i.val d = _
        unfold cardFn
        rw [dif_pos k.2]
        have : X.get ⟨k.val, k.2⟩ = .atLeast n A r B := hax
        simp only [this, dif_pos i.2]
      obtain ⟨hinj, hs⟩ := wit_spec I h hA
      refine ⟨fun i j hij => hinj (by simpa only [hfn] using hij), fun i => ?_⟩
      rw [hfn]; exact hs i
    | atMost n A r B => exact (atMost_iff _).2 h
    | atLeastRec n r B A => exact (atLeastRec_iff _).2 h
    | func r => exact (functional_iff _).2 h
  exact hget _ rfl h

theorem skQ_model {O : List (Axiom CN RN)} (hI : QModel I O X) (rs : List RN) :
    ModelE (skQ I X) (trQ intro O rs X) :=
  modelE_append.2 ⟨(modelE_embed _ _).2 (sk_model intro I hI.1 rs),
    modelE_card.2 (fun k => skQ_card I X (hI.2 _ (List.get_mem X k)))⟩

end Skolem

/-! ## Correctness -/

section Correct

variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAx CN RN)}

theorem red_qmodel (hcov : Covers O rs) (hneg : NegCover intro O)
    {D : Type} {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
    (hJ : ModelE J (trQ intro O rs X)) : QModel (red (resI J)) O X := by
  obtain ⟨h1, h2⟩ := modelE_append.1 hJ
  refine ⟨red_model intro hcov hneg ((modelE_embed J _).1 h1), fun ax hax => ?_⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hax
  exact cholds_red J k.val (modelE_card.1 h2 k)

/-- **The translation preserves and reflects subsumption between names.** -/
theorem trQ_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    QEntails O X A B ↔ EntailsE (trQ intro O rs X) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red (resI J)) (red_qmodel intro hcov hneg hJ) d hA
  · intro h D I hI d hA
    exact h D (skQ I X) (skQ_model intro I X hI rs) d hA

/-- **The translation preserves and reflects unsatisfiability of names.** -/
theorem trQ_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A : CN) :
    QUnsat O X A ↔ UnsatE (trQ intro O rs X) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red (resI J)) (red_qmodel intro hcov hneg hJ) d hA
  · intro h D I hI d hA
    exact h D (skQ I X) (skQ_model intro I X hI rs) d hA

/-- **The translation preserves and reflects consistency.** -/
theorem trQ_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O) :
    QConsistent O X ↔
      ∃ (D : Type) (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D), ModelE J (trQ intro O rs X) ∧
        Nonempty D := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, skQ I X, skQ_model intro I X hI rs, hne⟩
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, red (resI J), hne, red_qmodel intro hcov hneg hJ⟩

end Correct

/-! ## Side conditions of the completeness theorem with equality -/

theorem liftA_hasF (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) : (liftA a).hasF = a.hasF := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩ <;> try rfl
  all_goals cases t <;> rfl

theorem liftA_term_z (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) (j : ℕ) :
    (liftA a).term? = some (.z j) ↔ a.term? = some (.z j) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · simp [liftA, OA.term?]
  all_goals cases t <;> simp [liftA, liftT, OA.term?]

theorem liftA_guards (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) (j : ℕ) :
    (liftA a).guards j ↔ a.guards j := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Iff.rfl
  all_goals cases t <;> exact Iff.rfl

theorem embedC_guarded {oc : OClause (FSym CN RN) (CSym CN RN) (RSym RN)} (h : oc.Guarded) :
    GuardedE (embedC oc) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun p hp => by simp [embedC] at hp⟩
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    rw [liftA_hasF]; exact h1 a' ha'
  · simp only [embedC, ← List.map_append] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨g, hg, hgj⟩ := h2 a' ha' j ((liftA_term_z a' j).1 hj)
    exact ⟨liftA g, List.mem_map_of_mem hg, (liftA_guards g j).2 hgj⟩

/-- Every clause of `trQ` is guarded. -/
theorem trQ_guarded (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAx CN RN)) :
    ∀ oc ∈ trQ intro O rs X, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc', hoc', rfl⟩ := List.mem_map.1 h
    exact embedC_guarded (tr_guarded intro O rs oc' hoc')
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    generalize X.get k = ax at hk
    cases ax with
    | atLeast n A r B => exact atLeastCl_guarded oc hk
    | atMost n A r B =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; exact atMostCl_guarded
    | atLeastRec n r B A =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; exact atLeastRec_guarded
    | func r =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; exact functionalCl_guarded

/-- `trQ` meets `IneqOK`: only the `≥` clauses have head inequations, and
their Skolem terms are created by their own clauses. -/
theorem trQ_ineq (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAx CN RN)) :
    IneqOK (trQ intro O rs X) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc', -, rfl⟩ := List.mem_map.1 h
    simp [embedC] at hp
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    have hsub : ∀ oc ∈ cardCl k.val (X.get k), oc ∈ trQ intro O rs X := fun oc h =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩)
    generalize X.get k = ax at hk hsub
    cases ax with
    | atLeast n A r B => exact atLeastCl_ineq hsub oc hk p hp
    | atMost n A r B =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [atMostCl] at hp
    | atLeastRec n r B A =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [atLeastRec] at hp
    | func r =>
      simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [functionalCl] at hp

end ContextCalculus.CBAlg.FrontQ
