import ContextCalculus.CBAlg.PredK

/-!
# A source-level frontend for positive nominals

KM writes a nominal `{o}` as the class name `__nom__o` (normalise.rs
`nominal_name`), `hasValue(R, o)` as `∃R.{o}` and `ObjectOneOf(o₁ … oₙ)` as
`{o₁} ⊔ … ⊔ {oₙ}` (frontend `ObjectHasValue`, `ObjectOneOf`), and an
assertion `C(o)` as `{o} ⊑ C`, `R(o, p)` as `{o} ⊑ ∃R.{p}` on the nominal
route.  So a source with nominals is an ALCHI TBox over class names in
which `nom o` stands for `{o}`, read with `{o}^I = {ind o}`; positive
occurrences (`A ⊑ ∃R.{o}`, `A ⊑ {o}`) are allowed.

* `SModelP`, `SEntailsP`, `SConsistentP`: the source semantics (every
  individual's nominal is a singleton).
* **`pos_entails_iff`**, **`pos_consistent_iff`**: the clausification `tr`
  of `Front` has exactly the source answers under the nominal semantics of
  `EngineLoop` (`EntailsNom`, `ConsistentNom`, with `nom o` read as the
  clause name `.inl (nom o)`).  The proof is the Skolem expansion `sk` and
  the reduct `red` of `Front`; no shrinking is needed because the nominal
  semantics is imposed on both sides.
* **`tr_rshape`**: every clause `tr` emits has the shape `RShape` that
  `posnom_model_fullK` asks for (no number restrictions in ALCHI).
* **`km_posnom_entails`**, **`km_posnom_consistent`**: the positive route as
  one statement: for a source of this fragment and a KM run state that meets
  the hypotheses of `posnom_model_fullK` (listed in the theorem) and the
  soundness invariant, KM's readout (`→ B(x)` or `Q(x) → B(x)` in the
  query context; no empty clause in the ground context) is exact.

What is not covered here: `DisjointUnion`/`DifferentIndividuals` with
positive nominals, number restrictions with nominals (H5), true equality
literals (H3), and the run-state hypotheses themselves (they are the
closure conditions of sections 4.29–4.36, met by a fair run of engine.rs).
-/

namespace ContextCalculus.CBAlg.FrontPos

open ContextCalculus.CBAlg ContextCalculus.PropRes Front Redirect EngineLoop SoundB
  GroundSk GroundReal GroundHyper PredK

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

section Sem

variable (nom : Ind → CN)

/-- A model of the TBox in which `nom o` denotes `{ind o}`. -/
def SModelP {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN)) : Prop :=
  DModel I O ∧ ∀ o d, I.conc (nom o) d ↔ d = ind o

def SEntailsP (O : List (Axiom CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelP nom I ind O →
    ∀ d, I.conc A d → I.conc B d

def SConsistentP (O : List (Axiom CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelP nom I ind O

/-- The clause name of a nominal. -/
def nomC : Ind → CSym CN RN := fun o => .inl (nom o)

end Sem

variable {nom : Ind → CN} (intro : Concept CN RN → Bool) {O : List (Axiom CN RN)} {rs : List RN}

theorem nomOK_sk {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (h : ∀ o d, I.conc (nom o) d ↔ d = ind o) : EngineLoop.NomOK (sk I) (nomC nom) :=
  fun o => ⟨ind o, fun e => h o e⟩

/-- **Subsumption**: the source with positive nominals entails `A ⊑ B` iff
KM's clauses do under the nominal semantics. -/
theorem pos_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    SEntailsP nom O A B ↔ EntailsNom (Front.tr intro O rs) (nomC nom) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ hN d hA
    choose ind hind using hN
    exact h D (red J) ind ⟨red_model intro hcov hneg hJ, fun o e => hind o e⟩ d hA
  · intro h D I ind hI d hA
    exact h D (sk I) (sk_model intro I hI.1 rs) (nomOK_sk hI.2) d hA

/-- **Consistency** under the nominal semantics. -/
theorem pos_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O) :
    SConsistentP nom O ↔ ConsistentNom (Front.tr intro O rs) (nomC nom) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, sk I, sk_model intro I hI.1 rs, nomOK_sk hI.2⟩
  · rintro ⟨D, J, hJ, hN⟩
    choose ind hind using hN
    exact ⟨D, red J, ind, red_model intro hcov hneg hJ, fun o e => hind o e⟩

/-! ## The shape of the emitted clauses -/

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)

/-- The three fields of `RShape` besides guardedness. -/
def Sh (oc : OC) : Prop :=
  (∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → j = 0) ∧
  (∀ a ∈ oc.body, ∀ b ∈ oc.body, a.guards 0 → b.guards 0 → a = b) ∧
  ((∃ g ∈ oc.body, g.guards 0) → ∀ a ∈ oc.head, a.hasF = false)

theorem defs_sh : ∀ C : Concept CN RN, ∀ oc ∈ defs intro C, Sh oc := by
  intro C
  induction C with
  | top => simp [defs, Sh, cx', OA.term?, OA.guards]
  | bot => simp [defs, Sh, cx', OA.term?, OA.guards]
  | atom A => simp [defs]
  | natom A => simp [defs, Sh, cx', OA.term?, OA.guards]
  | and C E ih1 ih2 =>
    simp only [defs, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨⟨?_, ?_, ?_, fun _ h => by cases h⟩, ih1⟩, ih2⟩ <;> simp [Sh, cx', OA.term?, OA.guards]
  | or C E ih1 ih2 =>
    simp only [defs, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨⟨?_, ?_, ?_, fun _ h => by cases h⟩, ih1⟩, ih2⟩ <;> simp [Sh, cx', OA.term?, OA.guards]
  | ex R C ih =>
    simp only [defs, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨?_, ?_, ?_, fun _ h => by cases h⟩, ih⟩ <;> cases R <;>
      simp [Sh, cx', ratom, OA.term?, OA.guards, OA.hasF]
  | all R C ih =>
    simp only [defs, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨⟨?_, fun _ h => by cases h⟩, ?_⟩, ih⟩
    · cases R <;> simp [Sh, cx', ratom, OA.term?, OA.guards, OA.hasF]
    · split
      · simp only [List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => by cases h⟩ <;> cases R <;>
          simp [Sh, cx', ratom, OA.term?, OA.guards, OA.hasF]
      · simp

/-- **Every clause of `tr` has the shape of the positive-nominal model
construction.** -/
theorem tr_rshape (O : List (Axiom CN RN)) (rs : List RN) :
    ∀ oc ∈ Front.tr intro O rs, RShape oc := by
  intro oc hoc
  have hg := Front.tr_guarded intro O rs oc hoc
  have hs : Sh oc := by
    simp only [Front.tr, List.mem_append, List.mem_flatMap] at hoc
    rcases hoc with ⟨ax, -, hoc⟩ | ⟨r, -, hoc⟩
    · cases ax with
      | sub C E =>
        simp only [axClauses, List.mem_append, List.mem_singleton] at hoc
        rcases hoc with (rfl | h) | h
        · simp [Sh, cx', OA.term?, OA.guards]
        · exact defs_sh intro _ oc h
        · exact defs_sh intro _ oc h
      | rsub R S =>
        simp only [axClauses, List.mem_singleton] at hoc
        subst hoc
        cases R <;> cases S <;> simp [Sh, ratom, OA.term?, OA.guards, OA.hasF]
    · simp only [bridges, List.mem_cons, List.mem_nil_iff, or_false] at hoc
      rcases hoc with rfl | rfl <;> simp [Sh, OA.term?, OA.guards, OA.hasF]
  exact ⟨hg, hs.1, hs.2.1, hs.2.2⟩

/-! ## The positive route as one statement -/


/-- **The positive-nominal route, subsumption.**  For an ALCHI source with
nominals (any polarity; `hasValue`, `ObjectOneOf` and assertions written
through `nom o`) and a KM run state on KM's clauses `Front.tr intro O rs`
that meets `PosRunOK` (the closure conditions, KM's Pred and r-Pred), whose
query element `e0` has core `A(x)`, holds only valid clauses (`hsound`) and
follows the readout convention `hB`: the query context holds `A(x) → B(x)`
(or `→ B(x)`) iff the source entails `A ⊑ B`. -/
theorem km_posnom_entails (hcov : Covers O rs) (hneg : NegCover intro O) {A B : CN} {E : Type}
    {R : PosRun (FSym CN RN) (CSym CN RN) (RSym RN) Ind E}
    (h : PosRunOK (Front.tr intro O rs) (nomC nom) R) {e0 : E} (he0 : R.par e0 = none)
    (hQ : R.VB e0 (.a (.l (.cx (.inl A)))))
    (hsound : ∀ c ∈ R.SE e0, ValidB (Front.tr intro O rs) (nomC nom) {.a (.l (.cx (.inl A)))} c)
    (hB : ∀ c ∈ R.SE e0, MaxA (R.lt e0) c (.a (.l (.cx (.inl B)))) →
      c.pos ⊆ {.a (.l (.cx (.inl B)))} ∧ c.neg ⊆ {.a (.l (.cx (.inl A)))}) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx (.inl A)))} ∧ c.pos ⊆ {.a (.l (.cx (.inl B)))}) ↔
      SEntailsP nom O A B :=
  (posRun_entails_iff (tr_rshape intro O rs) h he0 hQ hsound hB).trans
    (pos_entails_iff intro hcov hneg A B).symm

/-- **The positive-nominal route, consistency**: the ground context `SG`
(valid clauses) lacks the empty clause iff the source is consistent, given
that a run without it meets `PosRunOK`. -/
theorem km_posnom_consistent (hcov : Covers O rs) (hneg : NegCover intro O) (o : Ind)
    {SG : Finset (PClause (XB (FSym CN RN) (CSym CN RN) (RSym RN) Ind))}
    (hsound : ∀ c ∈ SG, ValidB (Front.tr intro O rs) (nomC nom) ∅ c)
    (hcomp : PClause.bot ∉ SG → ∃ (E : Type) (R : PosRun (FSym CN RN) (CSym CN RN) (RSym RN) Ind E),
      PosRunOK (Front.tr intro O rs) (nomC nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    PClause.bot ∉ SG ↔ SConsistentP nom O :=
  (posRun_consistent_iff o (tr_rshape intro O rs) hsound hcomp).trans
    (pos_consistent_iff intro hcov hneg).symm

end ContextCalculus.CBAlg.FrontPos
