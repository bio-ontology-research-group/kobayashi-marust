import ContextCalculus.CBAlg.FrontSelf
import ContextCalculus.CBAlg.GroundKM
import ContextCalculus.CBAlg.GroundSRI

/-!
# Self together with individuals: loops in the ground context

Work item 5 of docs/CB-ALGORITHM-PROOF.md section 6 (Self with
individuals), for KM's ground route (`nominals`: a TBox without individuals,
the ABox as ground facts in one ground context, section 4.20).

The TBox has loop atoms `R(x, x)` (`SClause`, as in `FrontSelf`); the ABox
is a list of ground facts over individuals (`IndAtom`), among them role
facts `R(o, o)` (`ObjectPropertyAssertion(R, o, o)`).  The loop elimination
`elimS` of `FrontSelf` works on the TBox; the facts are renamed by `renA`:
a role fact between one ground term and itself becomes the loop concept
`(.inr R)(t)`, every other fact keeps its predicate.

The two-copy model of `FrontSelf` duplicates every element, also the
individuals.  Here the model of the eliminated clauses is first pulled back
to `D ⊕ Ind` (`pb`: every individual gets an element of its own, with the
labels of its value; equality-free clauses cannot tell the difference), and
then doubled; the individuals denote `(inr o, false)`.  Distinct individuals
then denote distinct elements, so a role fact `R(o, p)` with `o ≠ p` is not
a loop of the doubled model, and `R(o, o)` is the loop read off the loop
symbol.

* **`elimA_consistent_iff`**, **`elimA_entails_iff`**: the TBox with loops
  and the ABox have the answers of `elimS O` with the renamed facts.
* **`instGS_ren`**: the engine's ground Hyper (engine.rs `unify` with
  `x ↦ o` and a neighbour variable bound to `o` itself when it meets the
  fact `R(o, o)`), renamed, is the ground instance of the loop-free instance
  clause with those variables sent to `x` (the analogue of
  `HyperSelf.instE_inst` for the ground context).
* **`km_selfA_consistent_iff`**, **`km_selfA_entails_iff`**: one run of the
  engine instance with the ground context (`kmG`, section 4.20) on
  `elimS O` and the renamed facts gives the answers of the TBox with loops
  and the ABox.
* **`aboxX_consistent_iff`**, **`aboxX_entails_iff`**: from the source,
  ALCHI axioms with Self axioms and an ABox of class and role assertions
  (`FrontABox`'s encoding plus `FrontSelf`'s loop clauses, `trTX`).
* **`km_aboxX_run_consistent`**, **`km_aboxX_run_entails`**: ALCHI with Self
  and an ABox end to end: one run of the engine with the ground context on
  the interned loop-free instances and renamed facts gives the source
  answers.
* Non-vacuity: `nv_selfA` (clause level: the fact `r(a, a)` with
  `∃r.Self ⊑ B` gives `B(a)`, so `B ⊓ C ⊑ ⊥` makes the ABox `r(a, a)`,
  `C(a)` inconsistent; the renamed side is inconsistent too) and
  `nv_aboxX_run` (source level: `B ⊑ ⊥`, `∃r.Self ⊑ B`, `r(a, a)`; every
  hypothesis holds and the run's ground context holds the empty clause).
-/

namespace ContextCalculus.CBAlg.GroundSelf

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSelf Ground

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **Ground facts with the loop renamed.** -/
def renA : GA F Con Rol Ind → GA F (Con ⊕ Rol) Rol Ind
  | .c B t => .c (.inl B) t
  | .r R s t => if s = t then .c (.inr R) s else .r R s t

section Sem

variable {D : Type}

/-- A model of the TBox with loops and of the ABox facts. -/
def SModelA (I : Interp F Con Rol D) (ind : Ind → D) (O : List (SClause F Con Rol))
    (A : List (GA F Con Rol Ind)) : Prop :=
  SModel I O ∧ ∀ a ∈ A, holdsG I ind a

end Sem

def SConsistentA (O : List (SClause F Con Rol)) (A : List (GA F Con Rol Ind)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), SModelA I ind O A

def SEntailsA (O : List (SClause F Con Rol)) (A : List (GA F Con Rol Ind)) (B C : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), SModelA I ind O A →
    ∀ d, I.conc B d → I.conc C d

/-! ## From a model with loops -/

section Fwd

variable {D : Type}

theorem evG_selfI (I : Interp F Con Rol D) (ind : Ind → D) (t : GT F Ind) :
    evG (selfI I) ind t = evG I ind t := by
  cases t <;> rfl

theorem holdsG_selfI (I : Interp F Con Rol D) (ind : Ind → D) (a : GA F Con Rol Ind) :
    holdsG (selfI I) ind (renA a) ↔ holdsG I ind a := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · simp only [renA, holdsG, evG_selfI]; rfl
  · by_cases h : s = t
    · subst h; simp only [renA, if_true, holdsG, evG_selfI]; rfl
    · simp only [renA, h, if_false, holdsG, evG_selfI]; rfl

theorem selfI_modelA {I : Interp F Con Rol D} {ind : Ind → D} {O : List (SClause F Con Rol)}
    {A : List (GA F Con Rol Ind)} (h : SModelA I ind O A) :
    ModelA (selfI I) ind (elimS O) (A.map renA) :=
  ⟨selfI_model h.1, fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (holdsG_selfI I ind a).2 (h.2 a ha)⟩

end Fwd

/-! ## Back: pull back to `D ⊕ Ind`, then double -/

section Bwd

variable {C' : Type} {D : Type}

/-- The value of an element of `D ⊕ Ind`. -/
def hv (ind : Ind → D) : D ⊕ Ind → D := Sum.elim id ind

/-- **The pull-back**: every individual gets an element of its own with the
labels of its value. -/
def pb (J : Interp F C' Rol D) (ind : Ind → D) : Interp F C' Rol (D ⊕ Ind) :=
  ⟨fun B p => J.conc B (hv ind p), fun R p q => J.role R (hv ind p) (hv ind q),
    fun k p => .inl (J.fn k (hv ind p))⟩

theorem evalO_pb (J : Interp F C' Rol D) (ind : Ind → D) (d : D ⊕ Ind) (e : ℕ → D ⊕ Ind)
    (t : OT F) : hv ind (evalO (pb J ind) d e t) = evalO J (hv ind d) (fun j => hv ind (e j)) t := by
  cases t <;> rfl

theorem holdsO_pb (J : Interp F C' Rol D) (ind : Ind → D) (d : D ⊕ Ind) (e : ℕ → D ⊕ Ind)
    (a : OA F C' Rol) : holdsO (pb J ind) d e a ↔ holdsO J (hv ind d) (fun j => hv ind (e j)) a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩ <;> simp only [holdsO]
  · rfl
  · exact iff_of_eq (congrArg (J.conc B) (evalO_pb J ind d e t))
  · exact iff_of_eq (congrArg (J.role R (hv ind d)) (evalO_pb J ind d e t))
  · exact iff_of_eq (congrArg (fun u => J.role R u (hv ind d)) (evalO_pb J ind d e t))

theorem pb_model {J : Interp F C' Rol D} {ind : Ind → D} {L : List (OClause F C' Rol)}
    (hJ : Model J L) : Model (pb J ind) L := by
  intro oc hoc d e hb
  obtain ⟨a, ha, hh⟩ := hJ oc hoc (hv ind d) (fun j => hv ind (e j))
    (fun a ha => (holdsO_pb J ind d e a).1 (hb a ha))
  exact ⟨a, ha, (holdsO_pb J ind d e a).2 hh⟩

/-- The individuals of the doubled model. -/
def indU : Ind → (D ⊕ Ind) × Bool := fun o => (.inr o, false)

theorem evG_unS_i (J : Interp F (Con ⊕ Rol) Rol D) (ind : Ind → D) (o : Ind) :
    evG (unS (pb J ind)) (indU (D := D)) (.i o) = (.inr o, false) := rfl

/-- The facts hold in the doubled pull-back. -/
theorem unS_holdsG {J : Interp F (Con ⊕ Rol) Rol D} {ind : Ind → D} {a : GA F Con Rol Ind}
    (hi : IndAtom a) (h : holdsG J ind (renA a)) : holdsG (unS (pb J ind)) indU a := by
  rcases a with ⟨B, (o | ⟨k, o⟩)⟩ | ⟨R, (o | ⟨k, o⟩), (p | ⟨k', p⟩)⟩ <;> simp [IndAtom] at hi
  · simpa [renA, holdsG, evG, unS, pb, hv, indU] using h
  · by_cases hop : o = p
    · subst hop
      simp only [renA, if_true, holdsG] at h
      simp only [holdsG, evG, indU, unS, pb, hv]
      exact Or.inl ⟨by first | rfl | trivial, h⟩
    · have hne : (GT.i o : GT F Ind) ≠ .i p := fun h' => hop (by cases h'; rfl)
      simp only [renA, hne, if_false, holdsG] at h
      simp only [holdsG, evG, indU, unS, pb, hv]
      exact Or.inr ⟨fun h' => hop (by simpa using h'), h⟩

theorem unS_modelA {J : Interp F (Con ⊕ Rol) Rol D} {ind : Ind → D} {O : List (SClause F Con Rol)}
    {A : List (GA F Con Rol Ind)} (hA : ∀ a ∈ A, IndAtom a) (h : ModelA J ind (elimS O) (A.map renA)) :
    SModelA (unS (pb J ind)) indU O A :=
  ⟨unS_model (pb_model h.1), fun a ha => unS_holdsG (hA a ha) (h.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩

end Bwd

/-! ## The answers coincide -/

/-- **Self with an ABox: consistency.** -/
theorem elimA_consistent_iff {O : List (SClause F Con Rol)} {A : List (GA F Con Rol Ind)}
    (hA : ∀ a ∈ A, IndAtom a) : SConsistentA O A ↔ ConsistentA (elimS O) (A.map renA) := by
  constructor
  · rintro ⟨D, I, ind, h⟩; exact ⟨D, selfI I, ind, selfI_modelA h⟩
  · rintro ⟨D, J, ind, h⟩; exact ⟨_, _, _, unS_modelA hA h⟩

/-- **Self with an ABox: subsumption.** -/
theorem elimA_entails_iff {O : List (SClause F Con Rol)} {A : List (GA F Con Rol Ind)}
    (hA : ∀ a ∈ A, IndAtom a) (B C : Con) :
    SEntailsA O A B C ↔ EntailsA (elimS O) (A.map renA) (.inl B) (.inl C) := by
  constructor
  · intro h D J ind hJ d hB
    exact h _ _ _ (unS_modelA hA hJ) (.inl d, false) hB
  · intro h D I ind hI d hB
    exact h D (selfI I) ind (selfI_modelA hI) d hB

theorem renA_ind {a : GA F Con Rol Ind} (h : IndAtom a) : IndAtom (renA a) := by
  rcases a with ⟨B, (o | ⟨k, o⟩)⟩ | ⟨R, (o | ⟨k, o⟩), (p | ⟨k', p⟩)⟩ <;> simp [IndAtom] at h
  · trivial
  · by_cases hop : o = p
    · subst hop; simp [renA, IndAtom]
    · have hne : (GT.i o : GT F Ind) ≠ .i p := fun h' => hop (by cases h'; rfl)
      simp [renA, hne, IndAtom]

/-! ## The engine's ground Hyper on loop atoms -/

/-- The engine's ground instance of an atom with loops at `x ↦ o`. -/
def instGS (o : Ind) (σ : ℕ → GT F Ind) : SAt F Con Rol → GA F Con Rol Ind
  | .self R => .r R (.i o) (.i o)
  | .o a => instG o σ a

/-- **The engine's ground Hyper, renamed, is the ground instance of the
loop-free instance clause** whose variables sent to `x` are those bound to
`o` itself. -/
theorem instGS_ren (o : Ind) (σ : ℕ → GT F Ind) (T : List ℕ) (a : SAt F Con Rol)
    (hT : ∀ j, a.var? = some j → (j ∈ T ↔ σ j = .i o)) :
    renA (instGS o σ a) = instG o σ (tA T a) := by
  rcases a with (B | ⟨B, (j | k)⟩ | ⟨R, (j | k)⟩ | ⟨R, (j | k)⟩) | R
  · rfl
  · have h := hT j rfl
    by_cases hj : σ j = .i o
    · simp [instGS, instG, renA, tA, h.2 hj, hj]
    · have : j ∉ T := fun h' => hj (h.1 h')
      simp [instGS, instG, renA, tA, this]
  · rfl
  · have h := hT j rfl
    by_cases hj : σ j = .i o
    · simp [instGS, instG, renA, tA, h.2 hj, hj]
    · have : j ∉ T := fun h' => hj (h.1 h')
      have hj' : (GT.i o : GT F Ind) ≠ σ j := fun h' => hj h'.symm
      simp [instGS, instG, renA, tA, this, hj']
  · simp [instGS, instG, renA, tA]
  · have h := hT j rfl
    by_cases hj : σ j = .i o
    · simp [instGS, instG, renA, tA, h.2 hj, hj]
    · have : j ∉ T := fun h' => hj (h.1 h')
      simp [instGS, instG, renA, tA, this, hj]
  · simp [instGS, instG, renA, tA]
  · simp [instGS, instG, renA, tA]

/-- The whole clause: body and head of the engine's ground instance, renamed,
are those of the instance clause in `elimS O` with `T` the variables bound
to `o`. -/
theorem hyperGS_fwd {O : List (SClause F Con Rol)} {oc : SClause F Con Rol} (hoc : oc ∈ O)
    (o : Ind) (σ : ℕ → GT F Ind) :
    let T := (svars oc).filter (fun j => decide (σ j = .i o))
    instS T oc ∈ elimS O ∧
      (oc.body.map (instGS o σ)).map renA = (instS T oc).body.map (instG o σ) ∧
      (oc.head.map (instGS o σ)).map renA = (instS T oc).head.map (instG o σ) := by
  intro T
  have hT : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → (j ∈ T ↔ σ j = .i o) := by
    intro a ha j hj
    simp [T, List.mem_filter, var_mem ha j hj]
  refine ⟨List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2 ⟨T, List.mem_sublists.2 List.filter_sublist,
    rfl⟩⟩, ?_, ?_⟩ <;> simp only [instS, List.map_map]
  · exact List.map_congr_left (fun a ha => instGS_ren o σ T a (hT a (List.mem_append_left _ ha)))
  · exact List.map_congr_left (fun a ha => instGS_ren o σ T a (hT a (List.mem_append_right _ ha)))

/-! ## End to end: the engine's run with the ground context -/

section EndToEnd

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]
  {fr : F → ℕ} {rr : Rol → ℕ} {bwd fwd : Rol → Bool} {ctie : Con ⊕ Rol → Con ⊕ Rol → Prop}

/-- **Self with an ABox, end to end: consistency.**  For a guarded TBox with
loop atoms and an ABox of facts over individuals, the TBox and the ABox are
consistent iff the saturated ground context of the engine's run on the
loop-free instances and the renamed facts does not hold the empty clause. -/
theorem km_selfA_consistent_iff {O : List (SClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    {A : List (GA F Con Rol Ind)} (hA : ∀ a ∈ A, IndAtom a)
    (hc1 : ∀ A, ¬ ctie A A) (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C)
    {ordG : GA F (Con ⊕ Rol) Rol Ind → GA F (Con ⊕ Rol) Rol Ind → Prop}
    (hirr : ∀ a, ¬ ordG a a) (htr : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SConsistentA O A ↔
      PClause.bot ∉ (gsaturate (kmG fr rr bwd fwd ctie (elimS O) (A.map renA) ordG)).1 := by
  rw [elimA_consistent_iff hA]
  exact km_ground_consistent_iff (elimS_guarded hg) hc1 hc2
    (fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact renA_ind (hA b hb)) hirr htr

/-- **Self with an ABox, end to end: subsumption** `B ⊑ C`, for a `C` with
nothing below it in the concept tie (the engine's order). -/
theorem km_selfA_entails_iff {O : List (SClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    {A : List (GA F Con Rol Ind)} (hA : ∀ a ∈ A, IndAtom a)
    (hc1 : ∀ A, ¬ ctie A A) (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C)
    {ordG : GA F (Con ⊕ Rol) Rol Ind → GA F (Con ⊕ Rol) Rol Ind → Prop}
    (hirr : ∀ a, ¬ ordG a a) (htr : ∀ a b c, ordG a b → ordG b c → ordG a c)
    (B C : Con) (hC : ∀ D, ¬ ctie D (.inl C)) :
    SEntailsA O A B C ↔
      (PClause.bot ∈ (gsaturate (kmG fr rr bwd fwd ctie (elimS O) (A.map renA) ordG)).1 ∨
        PClause.bot ∈ (gsaturate (kmG fr rr bwd fwd ctie (elimS O) (A.map renA) ordG)).2
          (.inl (some (.inl B))) ∨
        unitC (.cx (.inl C)) ∈ (gsaturate (kmG fr rr bwd fwd ctie (elimS O) (A.map renA) ordG)).2
          (.inl (some (.inl B)))) := by
  rw [elimA_entails_iff hA]
  exact km_ground_entailsA_iff (elimS_guarded hg) hc1 hc2
    (fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact renA_ind (hA b hb)) hirr htr
    _ _ hC

end EndToEnd

/-! ## From the source: ALCHI with Self axioms and an ABox -/

section Source

open Front FrontABox GroundSRI

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

variable {D : Type} in
/-- The source semantics: ALCHI axioms, Self axioms, an ABox. -/
def DModelAX (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (X : List (SelfAx CN RN)) (Ab : ABox CN RN Ind) : Prop :=
  DModelA I ind O Ab ∧ ∀ x ∈ X, SelfHolds I x

def DConsistentAX (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) (Ab : ABox CN RN Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelAX I ind O X Ab

def DEntailsAX (O : List (Axiom CN RN)) (X : List (SelfAx CN RN)) (Ab : ABox CN RN Ind)
    (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelAX I ind O X Ab →
    ∀ d, I.conc A d → I.conc B d

variable (intro : Concept CN RN → Bool)

/-- KM's TBox clauses with loop atoms: the clausification, the definer
clauses of the asserted concepts, the loop clauses. -/
def trTX (O : List (Axiom CN RN)) (rs : List RN) (X : List (SelfAx CN RN)) (Ab : ABox CN RN Ind) :
    List (SClause (FSym CN RN) (CSym CN RN) (RSym RN)) :=
  (trT intro O rs Ab).map liftS ++ X.map selfCl

variable {intro} {O : List (Axiom CN RN)} {rs : List RN} {X : List (SelfAx CN RN)}
  {Ab : ABox CN RN Ind}

theorem sk_modelAX {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : DModelAX I ind O X Ab) : SModelA (sk I) ind (trTX intro O rs X Ab) (trA Ab) := by
  have hA := sk_modelA (intro := intro) (rs := rs) hI.1
  refine ⟨fun oc hoc => ?_, hA.2⟩
  rcases List.mem_append.1 hoc with h | h
  · exact sModel_liftS.2 hA.1 oc h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact selfHolds_sk I x (hI.2 x hx)

theorem red_modelAX (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    (hX : ∀ x ∈ X, RoleOK rs x.role) {D : Type}
    {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : SModelA J ind (trTX intro O rs X Ab) (trA Ab)) : DModelAX (red J) ind O X Ab := by
  have hT : Model J (trT intro O rs Ab) :=
    sModel_liftS.1 (fun oc hoc => hJ.1 oc (List.mem_append_left _ hoc))
  have hX' : SModel J (FrontSelf.trX intro O rs X) := by
    intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
      exact hJ.1 _ (List.mem_append_left _ (List.mem_map.2 ⟨oc0, List.mem_append_left _ h0, rfl⟩))
    · exact hJ.1 _ (List.mem_append_right _ h)
  exact ⟨red_modelA hcov hneg hab ⟨hT, hJ.2⟩, (red_modelX intro hcov hneg hX hX').2⟩

/-- **ALCHI with Self and an ABox: KM's clauses with loop atoms have the
source answers (consistency).** -/
theorem aboxX_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    (hX : ∀ x ∈ X, RoleOK rs x.role) :
    DConsistentAX O X Ab ↔ SConsistentA (trTX intro O rs X Ab) (trA Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩; exact ⟨D, sk I, ind, sk_modelAX hI⟩
  · rintro ⟨D, J, ind, hJ⟩; exact ⟨D, red J, ind, red_modelAX hcov hneg hab hX hJ⟩

/-- **Subsumption.** -/
theorem aboxX_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    (hX : ∀ x ∈ X, RoleOK rs x.role) (A B : CN) :
    DEntailsAX O X Ab A B ↔ SEntailsA (trTX intro O rs X Ab) (trA Ab) (.inl A) (.inl B) := by
  constructor
  · intro h D J ind hJ d hA
    exact h D (red J) ind (red_modelAX hcov hneg hab hX hJ) d hA
  · intro h D I ind hI d hA
    exact h D (sk I) ind (sk_modelAX hI) d hA

theorem trTX_guarded : ∀ oc ∈ trTX intro O rs X Ab, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact liftS_guarded (trT_guarded O rs Ab oc0 h0)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact selfCl_guarded x

/-! ### The engine's run on the interned eliminated clauses -/

variable [Fintype CN] [Fintype Ind]

variable (CN RN) in
/-- Every class name is interned. -/
def namesX : Finset (CSym CN RN ⊕ RSym RN) :=
  Finset.univ.image (fun A : CN => (Sum.inl (Sum.inl A) : CSym CN RN ⊕ RSym RN))

theorem mem_namesX {L : List (OClause (FSym CN RN) (CSym CN RN ⊕ RSym RN) (RSym RN))}
    {Af : List (GA (FSym CN RN) (CSym CN RN ⊕ RSym RN) (RSym RN) Ind)} (A : CN) :
    (.inl (.inl A) : CSym CN RN ⊕ RSym RN) ∈ symsCG L Af (namesX CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem renA_trA_ind : ∀ a ∈ (trA (CN := CN) (RN := RN) Ab).map renA, IndAtom a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact renA_ind (trA_ind Ab b hb)

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {L : List (OClause (FSym CN RN) (CSym CN RN ⊕ RSym RN) (RSym RN))}
  {Af : List (GA (FSym CN RN) (CSym CN RN ⊕ RSym RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **ALCHI with Self and an ABox, end to end: consistency.**  The ontology
with its Self axioms (on named or bridged inverse roles) and its ABox of
class and role assertions (`r(a, a)` among them) is consistent iff the
saturated ground context of the engine's run on the interned loop-free
instances `L = elimS (trTX …)` and the renamed facts `Af` does not hold the
empty clause. -/
theorem km_aboxX_run_consistent (hL : L = elimS (trTX intro O rs X Ab))
    (hAf : Af = (trA Ab).map renA) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hX : ∀ x ∈ X, RoleOK rs x.role)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    DConsistentAX O X Ab ↔ PClause.bot ∉ (kmGRun L Af (namesX CN RN) fr rr bwd fwd ordG).1 := by
  rw [aboxX_consistent_iff hcov hneg hab hX, elimA_consistent_iff (trA_ind Ab), ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ renA_trA_ind))]
  exact km_ground_consistent_iff (finLG_guarded (hL ▸ elimS_guarded trTX_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ renA_trA_ind)) hirr htrans

/-- **ALCHI with Self and an ABox, end to end: subsumption** between class
names: `A ⊑ B` holds iff the saturated ground context holds the empty
clause, or the query context of `A` holds the empty clause or `→ B(x)`. -/
theorem km_aboxX_run_entails (hL : L = elimS (trTX intro O rs X Ab))
    (hAf : Af = (trA Ab).map renA) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hX : ∀ x ∈ X, RoleOK rs x.role)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    DEntailsAX O X Ab A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [aboxX_entails_iff hcov hneg hab hX, elimA_entails_iff (trA_ind Ab), ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ renA_trA_ind)) (mem_namesX A) (mem_namesX B)]
  exact km_ground_entailsA_iff (finLG_guarded (hL ▸ elimS_guarded trTX_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ renA_trA_ind)) hirr htrans _ _ (fun _ h => h)

end Source

/-! ## Non-vacuity -/

/-- `∃r.Self ⊑ B` and `B ⊓ C ⊑ ⊥` with the ABox `r(a, a)`, `C(a)`: the TBox
with loops and the ABox are inconsistent, and so are the eliminated clauses
with the renamed facts (`r(a, a)` becomes the loop concept at `a`); the
facts are over individuals, so `elimA_consistent_iff` applies. -/
theorem nv_selfA :
    let O : List (SClause Unit (Fin 3) Unit) :=
      [⟨[.self ()], [.o (.cx 1)]⟩, ⟨[.o (.cx 1), .o (.cx 2)], []⟩]
    let A : List (GA Unit (Fin 3) Unit Unit) := [.r () (.i ()) (.i ()), .c 2 (.i ())]
    (∀ a ∈ A, IndAtom a) ∧ ¬ SConsistentA O A ∧ ¬ ConsistentA (elimS O) (A.map renA) := by
  intro O A
  have hA : ∀ a ∈ A, IndAtom a := by
    intro a ha; simp only [A, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> trivial
  have hn : ¬ SConsistentA O A := by
    rintro ⟨D, I, ind, hS, hF⟩
    have hr : I.role () (ind ()) (ind ()) := hF (.r () (.i ()) (.i ())) (by simp [A])
    have hc : I.conc 2 (ind ()) := hF (.c 2 (.i ())) (by simp [A])
    obtain ⟨a, ha, hh⟩ := hS ⟨[.self ()], [.o (.cx 1)]⟩ (by simp [O]) (ind ()) (fun _ => ind ())
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hr)
    simp only [List.mem_singleton] at ha; subst ha
    obtain ⟨a', ha', -⟩ := hS ⟨[.o (.cx 1), .o (.cx 2)], []⟩ (by simp [O]) (ind ()) (fun _ => ind ())
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hh
        · exact hc)
    simp at ha'
  exact ⟨hA, hn, fun h => hn ((elimA_consistent_iff hA).2 h)⟩

section NVSource

open Front FrontABox GroundSRI

attribute [local irreducible] Ground.gsaturate Ground.grun

/-- `B ⊑ ⊥`, `∃r.Self ⊑ B`, ABox `r(a, a)`. -/
abbrev xO : List (Axiom Unit Unit) := [.sub (.atom ()) .bot]
abbrev xX : List (SelfAx Unit Unit) := [.sup (.name ()) ()]
abbrev xAb : ABox Unit Unit Unit := ⟨[], [(.name (), (), ())]⟩

theorem x_inconsistent : ¬ DConsistentAX xO xX xAb := by
  rintro ⟨D, I, ind, ⟨hM, -, hra⟩, hX⟩
  have hr : I.role () (ind ()) (ind ()) := hra _ (List.mem_singleton_self _)
  have hB := hX _ (List.mem_singleton_self _) (ind ()) hr
  exact hM _ (List.mem_singleton_self _) (ind ()) hB

/-- **The source-level theorem applies**: on KM's encoding of `B ⊑ ⊥`,
`∃r.Self ⊑ B` with the ABox `r(a, a)` (renamed to the loop concept at `a`),
every hypothesis holds and the ground context of the run holds the empty
clause. -/
theorem nv_aboxX_run
    {L : List (OClause (FSym Unit Unit) (CSym Unit Unit ⊕ RSym Unit) (RSym Unit))}
    {Af : List (GA (FSym Unit Unit) (CSym Unit Unit ⊕ RSym Unit) (RSym Unit) Unit)}
    (hL : L = elimS (trTX (fun _ => false) xO [] xX xAb)) (hAf : Af = (trA xAb).map renA)
    (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ) (bwd fwd : FinOf (symsRG L Af) → Bool) :
    PClause.bot ∈ (kmGRun L Af (namesX Unit Unit) fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  refine x_inconsistent ((km_aboxX_run_consistent hL hAf ?_ ?_ ?_ ?_ (fun _ h => h)
    (fun _ _ _ h _ => h)).2 h)
  · intro ax hax
    simp only [List.mem_singleton] at hax
    subst hax
    exact ⟨trivial, trivial⟩
  · intro ax hax
    simp only [List.mem_singleton] at hax
    subst hax
    trivial
  · exact ⟨fun p hp => by simp at hp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; trivial⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    trivial

end NVSource

end ContextCalculus.CBAlg.GroundSelf
