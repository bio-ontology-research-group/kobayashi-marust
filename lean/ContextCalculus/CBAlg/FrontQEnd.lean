import ContextCalculus.CBAlg.EqProc
import ContextCalculus.CBAlg.FrontQ
import ContextCalculus.CBAlg.Rename

/-!
# End to end with number restrictions: from the ontology to KM's answers

Renaming invariance for clauses with equality (`entailsE_map`,
`unsatE_map`, `consistentE_map`, `guardedE_map`, `ineqOK_map`), the
interning of the symbols of `FrontQ.trQ` into finite types (`finLE`), and
the end-to-end theorems `km_q_entails_iff`, `km_q_unsat_iff`,
`km_q_consistent_iff`: for an ontology of ALCHI axioms and cardinality
axioms in KM's normal form, the answers read off the saturated state of any
run of the procedure with equality (`EqProc`) whose literal order meets
`OrdOK` and whose strategy meets the two strategy conditions are exactly the
DL answers.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.CBAlg.EqGlobal

section MapE

variable {F Con Rol F' Con' Rol' : Type}
variable (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

def mapOQ (p : OT F × OT F) : OT F' × OT F' := (mapOT φF p.1, mapOT φF p.2)

def mapOCE (oc : OClauseE F Con Rol) : OClauseE F' Con' Rol' :=
  ⟨oc.body.map (mapOA φF φC φR), oc.head.map (mapOA φF φC φR), oc.heq.map (mapOQ φF),
    oc.hne.map (mapOQ φF)⟩

variable {D : Type}

theorem evalO_push (J : Interp F' Con' Rol' D) (d : D) (e : ℕ → D) (t : OT F) :
    evalO (pushI φF φC φR J) d e t = evalO J d e (mapOT φF t) := by
  cases t <;> rfl

theorem modelE_push {O : List (OClauseE F Con Rol)} {J : Interp F' Con' Rol' D}
    (h : ModelE J (O.map (mapOCE φF φC φR))) : ModelE (pushI φF φC φR J) O := by
  intro oc hoc d e hb
  rcases h _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (by
      intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact (holdsO_push φF φC φR J d e a0).1 (hb a0 ha0)) with
    ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
  · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact Or.inl ⟨a0, ha0, (holdsO_push φF φC φR J d e a0).2 hh⟩
  · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    refine Or.inr (Or.inl ⟨p0, hp0, ?_⟩)
    rw [evalO_push, evalO_push]; exact hh
  · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    refine Or.inr (Or.inr ⟨p0, hp0, ?_⟩)
    rw [evalO_push, evalO_push]; exact hh

variable {PF : F → Prop} {PC : Con → Prop} {PR : Rol → Prop}
variable {φF φC φR}

/-- Every Skolem symbol of a term satisfies `PF`. -/
def TermOK (PF : F → Prop) (t : OT F) : Prop := ∀ i, t = .f i → PF i

theorem evalO_pull (hF : Set.InjOn φF {f | PF f}) (J : Interp F Con Rol D) (d : D) (e : ℕ → D)
    {t : OT F} (ht : TermOK PF t) :
    evalO (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) d e (mapOT φF t) = evalO J d e t := by
  classical
  cases t with
  | z j => rfl
  | f i =>
    have hpi := ht i rfl
    have hex : ∃ f, PF f ∧ φF f = φF i := ⟨i, hpi, rfl⟩
    show (if h : ∃ f, PF f ∧ φF f = φF i then J.fn (Classical.choose h) d else d) = J.fn i d
    rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hF this.1 hpi this.2]

/-- All symbols of a clause satisfy the predicates. -/
def SymOKE (PF : F → Prop) (PC : Con → Prop) (PR : Rol → Prop) (oc : OClauseE F Con Rol) : Prop :=
  (∀ a ∈ oc.body ++ oc.head, SymOK PF PC PR a) ∧
    ∀ p ∈ oc.heq ++ oc.hne, TermOK PF p.1 ∧ TermOK PF p.2

theorem modelE_pull (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
    (hR : Set.InjOn φR {r | PR r}) {O : List (OClauseE F Con Rol)}
    (hO : ∀ oc ∈ O, SymOKE PF PC PR oc) {J : Interp F Con Rol D} (h : ModelE J O) :
    ModelE (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) (O.map (mapOCE φF φC φR)) := by
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  obtain ⟨hA, hQ⟩ := hO oc hoc
  rcases h oc hoc d e (by
      intro a ha
      exact (holdsO_pull hF hC hR J d e (hA a (List.mem_append_left _ ha))).1
        (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩))) with ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
  · exact Or.inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩,
      (holdsO_pull hF hC hR J d e (hA a (List.mem_append_right _ ha))).2 hh⟩
  · have hq := hQ p (List.mem_append_left _ hp)
    refine Or.inr (Or.inl ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩)
    simp only [mapOQ]
    rw [evalO_pull hF J d e hq.1, evalO_pull hF J d e hq.2]; exact hh
  · have hq := hQ p (List.mem_append_right _ hp)
    refine Or.inr (Or.inr ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩)
    simp only [mapOQ]
    rw [evalO_pull hF J d e hq.1, evalO_pull hF J d e hq.2]; exact hh

variable (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
  (hR : Set.InjOn φR {r | PR r}) {O : List (OClauseE F Con Rol)}
  (hO : ∀ oc ∈ O, SymOKE PF PC PR oc)
include hF hC hR hO

theorem entailsE_map {A B : Con} (hA : PC A) (hB : PC B) :
    EntailsE (O.map (mapOCE φF φC φR)) (φC A) (φC B) ↔ EntailsE O A B := by
  constructor
  · intro h D J hJ d hAd
    obtain ⟨c0, h0, he, hJ'⟩ := h D _ (modelE_pull hF hC hR hO hJ) d ⟨A, hA, rfl, hAd⟩
    rw [← hC h0 hB he]; exact hJ'
  · intro h D J hJ d hAd
    exact h D (pushI φF φC φR J) (modelE_push φF φC φR hJ) d hAd

theorem unsatE_map {A : Con} (hA : PC A) :
    UnsatE (O.map (mapOCE φF φC φR)) (φC A) ↔ UnsatE O A := by
  constructor
  · intro h D J hJ d hAd
    exact h D _ (modelE_pull hF hC hR hO hJ) d ⟨A, hA, rfl, hAd⟩
  · intro h D J hJ d hAd
    exact h D (pushI φF φC φR J) (modelE_push φF φC φR hJ) d hAd

theorem consistentE_map :
    (∃ (D : Type) (J : Interp F' Con' Rol' D), ModelE J (O.map (mapOCE φF φC φR)) ∧ Nonempty D) ↔
      ∃ (D : Type) (J : Interp F Con Rol D), ModelE J O ∧ Nonempty D := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, pushI φF φC φR J, modelE_push φF φC φR hJ, hne⟩
  · rintro ⟨D, J, hJ, hne⟩; exact ⟨D, _, modelE_pull hF hC hR hO hJ, hne⟩

end MapE

section MapSide

variable {F Con Rol F' Con' Rol' : Type} (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

theorem mapOA_term (a : OA F Con Rol) : (mapOA φF φC φR a).term? = (a.term?).map (mapOT φF) := by
  cases a <;> rfl

theorem mapOT_z {t : OT F} {j : ℕ} : mapOT φF t = .z j ↔ t = .z j := by
  cases t <;> simp [mapOT]

theorem mapOA_guards (a : OA F Con Rol) (j : ℕ) : a.guards j → (mapOA φF φC φR a).guards j := by
  cases a with
  | cx _ => exact id
  | cn _ _ => exact id
  | out _ t => cases t <;> exact id
  | inn _ t => cases t <;> exact id

theorem mapOA_hasF (a : OA F Con Rol) : (mapOA φF φC φR a).hasF = a.hasF := by
  unfold OA.hasF
  rw [mapOA_term]
  rcases a.term? with _ | t
  · rfl
  · cases t <;> rfl

theorem guardedE_map {oc : OClauseE F Con Rol} (h : GuardedE oc) : GuardedE (mapOCE φF φC φR oc) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun p hp j hj => ?_⟩
  · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    rw [mapOA_hasF]; exact h1 a0 ha0
  · simp only [mapOCE, ← List.map_append] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    rw [mapOA_term] at hj
    rcases hq : a0.term? with _ | t
    · rw [hq] at hj; simp at hj
    · rw [hq] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      rw [mapOT_z] at hj; subst hj
      obtain ⟨g, hg, hgj⟩ := h2 a0 ha0 j hq
      exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, mapOA_guards φF φC φR g j hgj⟩
  · simp only [mapOCE, ← List.map_append] at hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    simp only [mapOQ, mapOT_z] at hj
    obtain ⟨g, hg, hgj⟩ := h3 p0 hp0 j hj
    exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, mapOA_guards φF φC φR g j hgj⟩

theorem creates_map {O : List (OClauseE F Con Rol)} {oc : OClauseE F Con Rol} {t : OT F}
    (h : Creates O oc t) : Creates (O.map (mapOCE φF φC φR)) (mapOCE φF φC φR oc) (mapOT φF t) := by
  cases t with
  | z j => trivial
  | f i =>
    obtain ⟨oc', hoc', hsub, hheq, hhne, a, hhead, hterm⟩ := h
    refine ⟨mapOCE φF φC φR oc', List.mem_map.2 ⟨oc', hoc', rfl⟩, fun b hb => ?_,
      by simp [mapOCE, hheq], by simp [mapOCE, hhne], mapOA φF φC φR a,
      by simp [mapOCE, hhead], by rw [mapOA_term, hterm]; rfl⟩
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact List.mem_map.2 ⟨b0, hsub b0 hb0, rfl⟩

theorem ineqOK_map {O : List (OClauseE F Con Rol)} (h : IneqOK O) :
    IneqOK (O.map (mapOCE φF φC φR)) := by
  intro oc hoc p hp
  obtain ⟨oc0, hoc0, rfl⟩ := List.mem_map.1 hoc
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
  exact ⟨creates_map φF φC φR (h oc0 hoc0 p0 hp0).1, creates_map φF φC φR (h oc0 hoc0 p0 hp0).2⟩

end MapSide

/-! ## Interning the symbols -/

section FinE

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

def OT.funSym : OT F → Option F
  | .f i => some i
  | _ => none

def atomsOfE (L : List (OClauseE F Con Rol)) : List (OA F Con Rol) :=
  L.flatMap fun oc => oc.body ++ oc.head

def termsOfE (L : List (OClauseE F Con Rol)) : List (OT F) :=
  L.flatMap fun oc => (oc.heq ++ oc.hne).flatMap fun p => [p.1, p.2]

def symsCE (L : List (OClauseE F Con Rol)) : Finset Con :=
  ((atomsOfE L).filterMap OA.conSym).toFinset
def symsRE (L : List (OClauseE F Con Rol)) : Finset Rol :=
  ((atomsOfE L).filterMap OA.rolSym).toFinset
def symsFE (L : List (OClauseE F Con Rol)) : Finset F :=
  ((atomsOfE L).filterMap OA.funSym).toFinset ∪ ((termsOfE L).filterMap OT.funSym).toFinset

theorem symOKE_of_mem {L : List (OClauseE F Con Rol)} (SC : Finset Con) (hSC : symsCE L ⊆ SC) :
    ∀ oc ∈ L, SymOKE (fun f => f ∈ symsFE L) (fun c => c ∈ SC) (fun r => r ∈ symsRE L) oc := by
  intro oc hoc
  refine ⟨fun a ha => ?_, fun p hp => ?_⟩
  · have hat : a ∈ atomsOfE L := List.mem_flatMap.2 ⟨oc, hoc, ha⟩
    have hc : ∀ B, a.conSym = some B → B ∈ SC := fun B h =>
      hSC (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩))
    have hr : ∀ R, a.rolSym = some R → R ∈ symsRE L := fun R h =>
      List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩)
    have hf : ∀ i, a.funSym = some i → i ∈ symsFE L := fun i h =>
      Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩))
    cases a with
    | cx B => exact hc B rfl
    | cn B t => exact ⟨hc B rfl, fun i hi => hf i (by subst hi; rfl)⟩
    | out R t => exact ⟨hr R rfl, fun i hi => hf i (by subst hi; rfl)⟩
    | inn R t => exact ⟨hr R rfl, fun i hi => hf i (by subst hi; rfl)⟩
  · have ht : ∀ t, (t = p.1 ∨ t = p.2) → TermOK (fun f => f ∈ symsFE L) t := by
      rintro t htp i rfl
      refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2
        ⟨.f i, List.mem_flatMap.2 ⟨oc, hoc, List.mem_flatMap.2 ⟨p, hp, ?_⟩⟩, rfl⟩))
      rcases htp with h | h <;> simp [h]
    exact ⟨ht _ (Or.inl rfl), ht _ (Or.inr rfl)⟩

/-- The clause set with its symbols interned into finite types. -/
def finLE (L : List (OClauseE F Con Rol)) (SC : Finset Con) :
    List (OClauseE (FinOf (symsFE L)) (FinOf SC) (FinOf (symsRE L))) :=
  L.map (mapOCE (pull (symsFE L)) (pull SC) (pull (symsRE L)))

end FinE

/-! ## End to end with number restrictions -/

section EndToEndQ

open Front FrontQ EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable (intro : Front.Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)
  (X : List (CAx CN RN))

/-- Concept symbols: those of the clauses and every class name. -/
def symsAllQ : Finset (CSym CN RN) := symsCE (trQ intro O rs X) ∪ Finset.univ.image Sum.inl

/-- The finite types of the interned symbols. -/
def QF := FinOf (symsFE (trQ intro O rs X))
def QC := FinOf (symsAllQ intro O rs X)
def QR := FinOf (symsRE (trQ intro O rs X))

instance : DecidableEq (QF intro O rs X) := inferInstanceAs (DecidableEq (FinOf _))
instance : DecidableEq (QC intro O rs X) := inferInstanceAs (DecidableEq (FinOf _))
instance : DecidableEq (QR intro O rs X) := inferInstanceAs (DecidableEq (FinOf _))
instance : Fintype (QF intro O rs X) := inferInstanceAs (Fintype (FinOf _))
instance : Fintype (QC intro O rs X) := inferInstanceAs (Fintype (FinOf _))
instance : Fintype (QR intro O rs X) := inferInstanceAs (Fintype (FinOf _))

/-- The interned clause set KM saturates. -/
def kmClausesQ : List (OClauseE (QF intro O rs X) (QC intro O rs X) (QR intro O rs X)) :=
  finLE (trQ intro O rs X) (symsAllQ intro O rs X)

/-- The interned name of a class. -/
def cname (A : CN) : QC intro O rs X := pull (symsAllQ intro O rs X) (.inl A)

variable {intro O rs X}

theorem mem_symsAllQ (A : CN) : (Sum.inl A : CSym CN RN) ∈ symsAllQ intro O rs X :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem kmClausesQ_guarded : ∀ oc ∈ kmClausesQ intro O rs X, GuardedE oc := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guardedE_map _ _ _ (trQ_guarded intro O rs X oc0 h0)

theorem kmClausesQ_ineq : IneqOK (kmClausesQ intro O rs X) :=
  ineqOK_map _ _ _ (trQ_ineq intro O rs X)


theorem entails_kmClausesQ (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    EntailsE (kmClausesQ intro O rs X) (cname intro O rs X A) (cname intro O rs X B) ↔
      QEntails O X A B := by
  unfold kmClausesQ finLE cname QF QC QR
  rw [entailsE_map (pull_injOn _) (pull_injOn _) (pull_injOn _)
    (symOKE_of_mem (symsAllQ intro O rs X) Finset.subset_union_left) (mem_symsAllQ A) (mem_symsAllQ B),
    trQ_entails_iff intro hcov hneg]

theorem unsat_kmClausesQ (hcov : Covers O rs) (hneg : NegCover intro O) (A : CN) :
    UnsatE (kmClausesQ intro O rs X) (cname intro O rs X A) ↔ QUnsat O X A := by
  unfold kmClausesQ finLE cname QF QC QR
  rw [unsatE_map (pull_injOn _) (pull_injOn _) (pull_injOn _)
    (symOKE_of_mem (symsAllQ intro O rs X) Finset.subset_union_left) (mem_symsAllQ A), trQ_unsat_iff intro hcov hneg]

theorem consistent_kmClausesQ (hcov : Covers O rs) (hneg : NegCover intro O) :
    ConsistentE (kmClausesQ intro O rs X) ↔ QConsistent O X := by
  unfold kmClausesQ finLE ConsistentE QF QC QR
  rw [consistentE_map (pull_injOn _) (pull_injOn _) (pull_injOn _)
    (symOKE_of_mem (symsAllQ intro O rs X) Finset.subset_union_left), trQ_consistent_iff intro hcov hneg]

attribute [local irreducible] saturateE runE

variable {Ctx : Type} [Fintype Ctx] {P : SetupE (QF intro O rs X) (QC intro O rs X) (QR intro O rs X) Ctx}

/-- **End to end with number restrictions, subsumption.** For an ontology of
ALCHI axioms and cardinality axioms in KM's normal form (inverted roles with
bridges, left-hand sides with the `∀` introduction), and any run of the
procedure with equality on KM's interned clause set (a literal order meeting
`OrdOK`, a strategy meeting the strategy conditions) whose query context for
`A` has core `{A(x)}` and an order with `B(x)` below the other concept atoms
over `x`: `A ⊑ B` iff the saturated query context holds the empty clause or
the unit `→ B(x)`. -/
theorem km_q_entails_iff (hO : P.O = kmClausesQ intro O rs X) (hwf : P.WF)
    {lr : Ctx → Bool × GA (QF intro O rs X) (QC intro O rs X) (QR intro O rs X) → ℕ} (hc : Compat P lr)
    (hord : ∀ v, EqPred.OrdOK (trk P.fr) (lr v))
    (hcov : Covers O rs) (hneg : NegCover intro O) {q : Ctx} (hq : P.isRoot q) (A B : CN)
    (hcore : P.core q = {.p (.c (cname intro O rs X A)) none})
    (hB : ∀ C, C ≠ cname intro O rs X B →
      lr q (true, .p (.c (cname intro O rs X B)) none) < lr q (true, .p (.c C) none)) :
    (PClause.bot ∈ saturateE P q ∨ unitG (.p (.c (cname intro O rs X B)) none) ∈ saturateE P q) ↔
      QEntails O X A B := by
  rw [← kmE_entails_iff hwf hc hord (by rw [hO]; exact kmClausesQ_ineq) hq hcore hB, hO,
    entails_kmClausesQ hcov hneg]

/-- **End to end with number restrictions, unsatisfiable classes.** -/
theorem km_q_unsat_iff (hO : P.O = kmClausesQ intro O rs X) (hwf : P.WF)
    {lr : Ctx → Bool × GA (QF intro O rs X) (QC intro O rs X) (QR intro O rs X) → ℕ} (hc : Compat P lr)
    (hord : ∀ v, EqPred.OrdOK (trk P.fr) (lr v))
    (hcov : Covers O rs) (hneg : NegCover intro O) {q : Ctx} (hq : P.isRoot q) (A : CN)
    (hcore : P.core q = {.p (.c (cname intro O rs X A)) none}) :
    PClause.bot ∈ saturateE P q ↔ QUnsat O X A := by
  rw [← kmE_unsat_iff hwf hc hord (by rw [hO]; exact kmClausesQ_ineq) hq hcore, hO, unsat_kmClausesQ hcov hneg]

/-- **End to end with number restrictions, consistency** (the `⊤` context). -/
theorem km_q_consistent_iff (hO : P.O = kmClausesQ intro O rs X) (hwf : P.WF)
    {lr : Ctx → Bool × GA (QF intro O rs X) (QC intro O rs X) (QR intro O rs X) → ℕ} (hc : Compat P lr)
    (hord : ∀ v, EqPred.OrdOK (trk P.fr) (lr v))
    (hcov : Covers O rs) (hneg : NegCover intro O) {q : Ctx} (hq : P.isRoot q)
    (hcore : P.core q = ∅) :
    PClause.bot ∉ saturateE P q ↔ QConsistent O X := by
  rw [← kmE_consistent_iff hwf hc hord (by rw [hO]; exact kmClausesQ_ineq) hq hcore, hO,
    consistent_kmClausesQ hcov hneg]

end EndToEndQ

end ContextCalculus.CBAlg
