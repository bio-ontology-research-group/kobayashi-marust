import ContextCalculus.CBAlg.RustInstances
import ContextCalculus.CBAlg.Front

/-!
# Renaming symbols, and the end-to-end theorem for ALCHI

`Entails`, `Unsat` and `Consistent` are invariant under a renaming of the
symbols that is injective on the symbols that occur (`entails_map`,
`unsat_map`, `consistent_map`).  KM interns every symbol of the clause set as
an integer; here the symbols of `tr O` are renamed into finite types
(`Option` of the subtype of the occurring symbols), on which the CB theorems
apply.  `km_alchi_entails_iff` joins the frontend and the engine: KM's
readout on the clausification of an ALCHI ontology is exactly DL
subsumption.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

section Map

variable {F Con Rol F' Con' Rol' : Type}
variable (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

def mapOT : OT F → OT F'
  | .z j => .z j
  | .f i => .f (φF i)

def mapOA : OA F Con Rol → OA F' Con' Rol'
  | .cx B => .cx (φC B)
  | .cn B t => .cn (φC B) (mapOT φF t)
  | .out R t => .out (φR R) (mapOT φF t)
  | .inn R t => .inn (φR R) (mapOT φF t)

def mapOC (oc : OClause F Con Rol) : OClause F' Con' Rol' :=
  ⟨oc.body.map (mapOA φF φC φR), oc.head.map (mapOA φF φC φR)⟩

/-- All symbols of an atom satisfy the predicates. -/
def SymOK (PF : F → Prop) (PC : Con → Prop) (PR : Rol → Prop) : OA F Con Rol → Prop
  | .cx B => PC B
  | .cn B t => PC B ∧ ∀ i, t = .f i → PF i
  | .out R t => PR R ∧ ∀ i, t = .f i → PF i
  | .inn R t => PR R ∧ ∀ i, t = .f i → PF i

variable {D : Type}

/-- Pushforward: read the renamed symbols. -/
def pushI (J : Interp F' Con' Rol' D) : Interp F Con Rol D :=
  ⟨fun c => J.conc (φC c), fun r => J.role (φR r), fun f => J.fn (φF f)⟩

theorem holdsO_push (J : Interp F' Con' Rol' D) (d : D) (e : ℕ → D) (a : OA F Con Rol) :
    holdsO (pushI φF φC φR J) d e a ↔ holdsO J d e (mapOA φF φC φR a) := by
  cases a with
  | cx _ => exact Iff.rfl
  | cn _ t => cases t <;> exact Iff.rfl
  | out _ t => cases t <;> exact Iff.rfl
  | inn _ t => cases t <;> exact Iff.rfl

theorem model_push {O : List (OClause F Con Rol)} {J : Interp F' Con' Rol' D}
    (h : Model J (O.map (mapOC φF φC φR))) : Model (pushI φF φC φR J) O := by
  intro oc hoc d e hb
  obtain ⟨a, ha, hh⟩ := h _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact (holdsO_push φF φC φR J d e a0).1 (hb a0 ha0))
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  exact ⟨a0, ha0, (holdsO_push φF φC φR J d e a0).2 hh⟩

variable {PF : F → Prop} {PC : Con → Prop} {PR : Rol → Prop}

open Classical in
/-- Pullback: a renamed symbol takes the value of its source. -/
noncomputable def pullI (J : Interp F Con Rol D) : Interp F' Con' Rol' D :=
  ⟨fun c' d => ∃ c, PC c ∧ φC c = c' ∧ J.conc c d,
    fun r' d e => ∃ r, PR r ∧ φR r = r' ∧ J.role r d e,
    fun f' d => if h : ∃ f, PF f ∧ φF f = f' then J.fn (Classical.choose h) d else d⟩

variable {φF φC φR}

theorem holdsO_pull (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
    (hR : Set.InjOn φR {r | PR r}) (J : Interp F Con Rol D) (d : D) (e : ℕ → D)
    {a : OA F Con Rol} (ha : SymOK PF PC PR a) :
    holdsO (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) d e (mapOA φF φC φR a) ↔
      holdsO J d e a := by
  classical
  have hc : ∀ c, PC c → ∀ x, (∃ c0, PC c0 ∧ φC c0 = φC c ∧ J.conc c0 x) ↔ J.conc c x := by
    intro c hc x
    constructor
    · rintro ⟨c0, h0, he, hJ⟩; rw [← hC h0 hc he]; exact hJ
    · intro hJ; exact ⟨c, hc, rfl, hJ⟩
  have hr : ∀ r, PR r → ∀ x y, (∃ r0, PR r0 ∧ φR r0 = φR r ∧ J.role r0 x y) ↔ J.role r x y := by
    intro r hr x y
    constructor
    · rintro ⟨r0, h0, he, hJ⟩; rw [← hR h0 hr he]; exact hJ
    · intro hJ; exact ⟨r, hr, rfl, hJ⟩
  have ht : ∀ t : OT F, (∀ i, t = .f i → PF i) →
      evalO (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) d e (mapOT φF t) = evalO J d e t := by
    intro t htf
    cases t with
    | z j => rfl
    | f i =>
      have hpi := htf i rfl
      have hex : ∃ f, PF f ∧ φF f = φF i := ⟨i, hpi, rfl⟩
      show (if h : ∃ f, PF f ∧ φF f = φF i then J.fn (Classical.choose h) d else d) = J.fn i d
      rw [dif_pos hex]
      have := Classical.choose_spec hex
      rw [hF this.1 hpi this.2]
  cases a with
  | cx B => exact hc B ha d
  | cn B t =>
    show (∃ c0, PC c0 ∧ φC c0 = φC B ∧ J.conc c0 _) ↔ _
    rw [ht t ha.2]; exact hc B ha.1 _
  | out R t =>
    show (∃ r0, PR r0 ∧ φR r0 = φR R ∧ J.role r0 d _) ↔ _
    rw [ht t ha.2]; exact hr R ha.1 _ _
  | inn R t =>
    show (∃ r0, PR r0 ∧ φR r0 = φR R ∧ J.role r0 _ d) ↔ _
    rw [ht t ha.2]; exact hr R ha.1 _ _

theorem model_pull (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
    (hR : Set.InjOn φR {r | PR r}) {O : List (OClause F Con Rol)}
    (hO : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, SymOK PF PC PR a)
    {J : Interp F Con Rol D} (h : Model J O) :
    Model (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) (O.map (mapOC φF φC φR)) := by
  intro oc' hoc' d e hb
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  obtain ⟨a, ha, hh⟩ := h oc hoc d e (by
    intro a ha
    exact (holdsO_pull hF hC hR J d e (hO oc hoc a (List.mem_append_left _ ha))).1
      (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
  exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩,
    (holdsO_pull hF hC hR J d e (hO oc hoc a (List.mem_append_right _ ha))).2 hh⟩

variable (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
  (hR : Set.InjOn φR {r | PR r}) {O : List (OClause F Con Rol)}
  (hO : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, SymOK PF PC PR a)
include hF hC hR hO

theorem entails_map {A B : Con} (hA : PC A) (hB : PC B) :
    Entails (O.map (mapOC φF φC φR)) (φC A) (φC B) ↔ Entails O A B := by
  constructor
  · intro h D J hJ d hAd
    have := h D _ (model_pull hF hC hR hO hJ) d ⟨A, hA, rfl, hAd⟩
    obtain ⟨c0, h0, he, hJ'⟩ := this
    rw [← hC h0 hB he]; exact hJ'
  · intro h D J hJ d hAd
    exact h D (pushI φF φC φR J) (model_push φF φC φR hJ) d hAd

theorem unsat_map {A : Con} (hA : PC A) :
    Unsat (O.map (mapOC φF φC φR)) (φC A) ↔ Unsat O A := by
  constructor
  · intro h D J hJ d hAd
    exact h D _ (model_pull hF hC hR hO hJ) d ⟨A, hA, rfl, hAd⟩
  · intro h D J hJ d hAd
    exact h D (pushI φF φC φR J) (model_push φF φC φR hJ) d hAd

theorem consistent_map : Consistent (O.map (mapOC φF φC φR)) ↔ Consistent O := by
  constructor
  · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, pushI φF φC φR J, hne, model_push φF φC φR hJ⟩
  · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, _, hne, model_pull hF hC hR hO hJ⟩

end Map

theorem guarded_map {F Con Rol F' Con' Rol' : Type} (φF : F → F') (φC : Con → Con')
    (φR : Rol → Rol') {oc : OClause F Con Rol} (h : oc.Guarded) :
    (mapOC φF φC φR oc).Guarded := by
  have hterm : ∀ a : OA F Con Rol, (mapOA φF φC φR a).term? = (a.term?).map (mapOT φF) := by
    intro a; cases a <;> rfl
  have hguard : ∀ (a : OA F Con Rol) j, a.guards j → (mapOA φF φC φR a).guards j := by
    intro a j; cases a with
    | cx _ => exact id
    | cn _ _ => exact id
    | out _ t => cases t <;> exact id
    | inn _ t => cases t <;> exact id
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    have := h.1 a0 ha0
    unfold OA.hasF at this ⊢
    rw [hterm]
    rcases hq : a0.term? with _ | t
    · rfl
    · rw [hq] at this; cases t <;> simp_all [mapOT]
  · intro a ha j hj
    simp only [mapOC, ← List.map_append] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    rw [hterm] at hj
    rcases hq : a0.term? with _ | t
    · rw [hq] at hj; simp at hj
    · rw [hq] at hj
      cases t with
      | f _ => simp [mapOT] at hj
      | z k =>
        simp only [Option.map_some, mapOT, Option.some.injEq, OT.z.injEq] at hj
        subst hj
        obtain ⟨g, hg, hgj⟩ := h.2 a0 ha0 k hq
        exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hguard g k hgj⟩

/-! ## Finitisation of the occurring symbols -/

section Fin

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

def OA.conSym : OA F Con Rol → Option Con
  | .cx B => some B
  | .cn B _ => some B
  | _ => none

def OA.rolSym : OA F Con Rol → Option Rol
  | .out R _ => some R
  | .inn R _ => some R
  | _ => none

def OA.funSym (a : OA F Con Rol) : Option F :=
  match a.term? with
  | some (.f i) => some i
  | _ => none

def atomsOf (L : List (OClause F Con Rol)) : List (OA F Con Rol) :=
  L.flatMap fun oc => oc.body ++ oc.head

def symsC (L : List (OClause F Con Rol)) : Finset Con := ((atomsOf L).filterMap OA.conSym).toFinset
def symsR (L : List (OClause F Con Rol)) : Finset Rol := ((atomsOf L).filterMap OA.rolSym).toFinset
def symsF (L : List (OClause F Con Rol)) : Finset F := ((atomsOf L).filterMap OA.funSym).toFinset

/-- The finite type of a finite set of symbols. -/
abbrev FinOf {X : Type} (S : Finset X) := Option {x // x ∈ S}

def pull {X : Type} [DecidableEq X] (S : Finset X) (x : X) : FinOf S :=
  if h : x ∈ S then some ⟨x, h⟩ else none

theorem pull_injOn {X : Type} [DecidableEq X] (S : Finset X) : Set.InjOn (pull S) {x | x ∈ S} := by
  intro a ha b hb h
  simp only [Set.mem_setOf_eq] at ha hb
  simp only [pull, dif_pos ha, dif_pos hb, Option.some.injEq, Subtype.mk.injEq] at h
  exact h

theorem symOK_of_mem {L : List (OClause F Con Rol)} (SC : Finset Con) (hSC : symsC L ⊆ SC) :
    ∀ oc ∈ L, ∀ a ∈ oc.body ++ oc.head,
      SymOK (fun f => f ∈ symsF L) (fun c => c ∈ SC) (fun r => r ∈ symsR L) a := by
  intro oc hoc a ha
  have hat : a ∈ atomsOf L := List.mem_flatMap.2 ⟨oc, hoc, ha⟩
  have hc : ∀ B, a.conSym = some B → B ∈ SC := fun B h =>
    hSC (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩))
  have hr : ∀ R, a.rolSym = some R → R ∈ symsR L := fun R h =>
    List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩)
  have hf : ∀ i, a.funSym = some i → i ∈ symsF L := fun i h =>
    List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, hat, h⟩)
  cases a with
  | cx B => exact hc B rfl
  | cn B t => exact ⟨hc B rfl, fun i hi => hf i (by subst hi; rfl)⟩
  | out R t => exact ⟨hr R rfl, fun i hi => hf i (by subst hi; rfl)⟩
  | inn R t => exact ⟨hr R rfl, fun i hi => hf i (by subst hi; rfl)⟩

/-- The clause set with its symbols renamed into finite types (KM's
interning). -/
def finL (L : List (OClause F Con Rol)) (SC : Finset Con) :
    List (OClause (FinOf (symsF L)) (FinOf SC) (FinOf (symsR L))) :=
  L.map (mapOC (pull (symsF L)) (pull SC) (pull (symsR L)))

theorem entails_finL {L : List (OClause F Con Rol)} {SC : Finset Con} (hSC : symsC L ⊆ SC)
    {A B : Con} (hA : A ∈ SC) (hB : B ∈ SC) :
    Entails (finL L SC) (pull SC A) (pull SC B) ↔ Entails L A B :=
  entails_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOK_of_mem SC hSC) hA hB

theorem unsat_finL {L : List (OClause F Con Rol)} {SC : Finset Con} (hSC : symsC L ⊆ SC)
    {A : Con} (hA : A ∈ SC) : Unsat (finL L SC) (pull SC A) ↔ Unsat L A :=
  unsat_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOK_of_mem SC hSC) hA

theorem consistent_finL {L : List (OClause F Con Rol)} {SC : Finset Con} (hSC : symsC L ⊆ SC) :
    Consistent (finL L SC) ↔ Consistent L :=
  consistent_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOK_of_mem SC hSC)

theorem finL_guarded {L : List (OClause F Con Rol)} (SC : Finset Con) (hg : ∀ oc ∈ L, oc.Guarded) :
    ∀ oc ∈ finL L SC, oc.Guarded := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guarded_map _ _ _ (hg oc0 h0)

end Fin

/-! ## End to end: OWL ALCHI to KM's published answers -/

section EndToEnd

open Front

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable (intro : Front.Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)

/-- Concept symbols: those of the clauses and every class name. -/
def symsAll : Finset (CSym CN RN) :=
  symsC (Front.tr intro O rs) ∪ Finset.univ.image Sum.inl

/-- The interned clause set KM saturates. -/
def kmClauses := finL (Front.tr intro O rs) (symsAll intro O rs)

variable (fr : FinOf (symsF (Front.tr intro O rs)) → ℕ) (rr : FinOf (symsR (Front.tr intro O rs)) → ℕ)
  (bwd fwd : FinOf (symsR (Front.tr intro O rs)) → Bool)

variable {intro O rs}

theorem symsC_sub : symsC (Front.tr intro O rs) ⊆ symsAll intro O rs :=
  Finset.subset_union_left

theorem mem_symsAll (A : CN) : (Sum.inl A : CSym CN RN) ∈ symsAll intro O rs :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

/-- **End to end, subsumption.** For an ALCHI ontology whose inverted roles
have bridges and whose left-hand sides get the `∀` introduction, KM's
readout on the saturated query context of `A` (default literal order,
central strategy) is exactly DL subsumption `A ⊑ B`. -/
theorem km_alchi_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    (PClause.bot ∈ kmRun (kmClauses intro O rs) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAll intro O rs) (.inl A)))) ∨
      unitC (.cx (pull (symsAll intro O rs) (.inl B))) ∈
        kmRun (kmClauses intro O rs) fr rr bwd fwd incomparable
          (.inl (some (pull (symsAll intro O rs) (.inl A))))) ↔ DEntails O A B := by
  unfold kmClauses
  rw [km_default_entails_iff (finL_guarded _ (tr_guarded intro O rs)),
    entails_finL symsC_sub (mem_symsAll A) (mem_symsAll B),
    tr_entails_iff intro hcov hneg]

/-- **End to end, unsatisfiable classes.** -/
theorem km_alchi_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A : CN) :
    PClause.bot ∈ kmRun (kmClauses intro O rs) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAll intro O rs) (.inl A)))) ↔ DUnsat O A := by
  unfold kmClauses
  rw [km_unsat_iff (finL_guarded _ (tr_guarded intro O rs)) (fun _ h => h) (fun _ _ _ h _ => h),
    unsat_finL symsC_sub (mem_symsAll A), tr_unsat_iff intro hcov hneg]

/-- **End to end, consistency.** -/
theorem km_alchi_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O) :
    PClause.bot ∉ kmRun (kmClauses intro O rs) fr rr bwd fwd incomparable (.inl none) ↔
      DConsistent O := by
  unfold kmClauses
  rw [km_consistent_iff (finL_guarded _ (tr_guarded intro O rs)) (fun _ h => h)
    (fun _ _ _ h _ => h), consistent_finL symsC_sub, tr_consistent_iff intro hcov hneg]

end EndToEnd

end ContextCalculus.CBAlg
