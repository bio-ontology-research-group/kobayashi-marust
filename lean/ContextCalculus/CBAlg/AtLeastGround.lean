import ContextCalculus.CBAlg.GroundSRI

/-!
# At-least restrictions with an ABox on the ground route

KM writes `A ⊑ ≥ n r.C` as `n` Skolem successors `f_i(x)` and the clauses
`Q(x) ∧ f_i(x) ≈ f_j(x) → ⊥` for `i < j` (`FrontCard.atLeastCl`: head
inequations `f_i(x) ≉ f_j(x)`).  The ground context of the Lean model
(`Ground`) has no equality.  This file proves that it needs none for these
clauses: when no clause has a head equation and every head inequation is
between two *different* Skolem terms, the inequation clauses can be dropped
(`dropNe`) without changing consistency or any subsumption, with or without
ground facts.  The model argument is a copy construction: the element
`(d, some f)` is the value of `f` at `d`, so different Skolem functions never
meet (`cpI`, `modelE_cp`).

* **`consistentAE_iff`**, **`entailsAE_iff`**: the clause-level statements.
* **`atl_consistent_iff`**, **`atl_entails_iff`**: an ALCHI ontology with
  number restrictions and an ABox of class and role assertions has the
  answers of KM's clauses with equality (`trQA`: `trQG` and the ABox
  definers) and the ABox facts.
* **`km_atl_abox_run_consistent`**, **`km_atl_abox_run_entails`**: with only
  at-least restrictions (`AtLeastOnly`), consistency and every subsumption
  are read off one run of the engine's ground context on the clauses without
  the inequation clauses, which is what `engine/src/ineqdrop.rs` hands the
  engine on the `nominals` route.
-/

namespace ContextCalculus.CBAlg.AtLeastGround

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ FrontQG
  FrontABox AboxSep Ground GroundSRI

set_option linter.unusedSectionVars false

/-! ## Dropping inequation clauses -/

section Drop

variable {F Con Rol Ind : Type}

/-- No head equation, and every head inequation is between two different
Skolem terms. -/
def NeOnly (N : List (OClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ N, oc.heq = [] ∧ ∀ q ∈ oc.hne, ∃ f g, q = (.f f, .f g) ∧ f ≠ g

/-- The clauses without inequations, as equality-free clauses. -/
def dropNe (N : List (OClauseE F Con Rol)) : List (OClause F Con Rol) :=
  (N.filter (fun oc => oc.hne.isEmpty)).map (fun oc => ⟨oc.body, oc.head⟩)

/-- A model of clauses with equality and of ground facts. -/
def ModelAE {D : Type} (J : Interp F Con Rol D) (ind : Ind → D) (N : List (OClauseE F Con Rol))
    (A : List (GA F Con Rol Ind)) : Prop :=
  ModelE J N ∧ ∀ a ∈ A, holdsG J ind a

def ConsistentAE (N : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) : Prop :=
  ∃ (D : Type) (J : Interp F Con Rol D) (ind : Ind → D), ModelAE J ind N A

def EntailsAE (N : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) (B C : Con) : Prop :=
  ∀ (D : Type) (J : Interp F Con Rol D) (ind : Ind → D), ModelAE J ind N A →
    ∀ d, J.conc B d → J.conc C d

variable {D : Type}

/-- The copy model: every value of a Skolem function `f` is tagged with `f`. -/
def cpI (J : Interp F Con Rol D) : Interp F Con Rol (D × Option F) :=
  ⟨fun c p => J.conc c p.1, fun r p q => J.role r p.1 q.1, fun f p => (J.fn f p.1, some f)⟩

theorem evalO_cp (J : Interp F Con Rol D) (p : D × Option F) (e : ℕ → D × Option F) (t : OT F) :
    (evalO (cpI J) p e t).1 = evalO J p.1 (fun j => (e j).1) t := by
  cases t <;> rfl

theorem holdsO_cp (J : Interp F Con Rol D) (p : D × Option F) (e : ℕ → D × Option F)
    (a : OA F Con Rol) : holdsO (cpI J) p e a ↔ holdsO J p.1 (fun j => (e j).1) a := by
  cases a with
  | cx B => exact Iff.rfl
  | cn B t => show J.conc B (evalO (cpI J) p e t).1 ↔ _; rw [evalO_cp]; rfl
  | out R t => show J.role R p.1 (evalO (cpI J) p e t).1 ↔ _; rw [evalO_cp]; rfl
  | inn R t => show J.role R (evalO (cpI J) p e t).1 p.1 ↔ _; rw [evalO_cp]; rfl

theorem holdsG_cp (J : Interp F Con Rol D) (ind : Ind → D) (a : GA F Con Rol Ind) :
    holdsG (cpI J) (fun o => (ind o, none)) a ↔ holdsG J ind a := by
  have he : ∀ t : GT F Ind, (evG (cpI J) (fun o => (ind o, none)) t).1 = evG J ind t := by
    intro t; cases t <;> rfl
  cases a with
  | c B t => show J.conc B (evG (cpI J) _ t).1 ↔ _; rw [he]; rfl
  | r R s t => show J.role R (evG (cpI J) _ s).1 (evG (cpI J) _ t).1 ↔ _; rw [he, he]; rfl

theorem mem_dropNe {N : List (OClauseE F Con Rol)} {oc : OClauseE F Con Rol} (h : oc ∈ N)
    (hne : oc.hne = []) : (⟨oc.body, oc.head⟩ : OClause F Con Rol) ∈ dropNe N :=
  List.mem_map.2 ⟨oc, List.mem_filter.2 ⟨h, by simp [hne]⟩, rfl⟩

/-- **The copy of a model of the clauses without inequations is a model of
all clauses.** -/
theorem modelE_cp {N : List (OClauseE F Con Rol)} (hN : NeOnly N) {J : Interp F Con Rol D}
    (hJ : Model J (dropNe N)) : ModelE (cpI J) N := by
  intro oc hoc p e hb
  by_cases h : oc.hne = []
  · left
    obtain ⟨a, ha, hh⟩ := hJ _ (mem_dropNe hoc h) p.1 (fun j => (e j).1)
      (fun a ha => (holdsO_cp J p e a).1 (hb a ha))
    exact ⟨a, ha, (holdsO_cp J p e a).2 hh⟩
  · right; right
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨f, g, rfl, hfg⟩ := (hN oc hoc).2 q hq
    refine ⟨_, hq, fun h' => hfg ?_⟩
    have := congrArg Prod.snd h'
    simpa [evalO, cpI] using this

theorem model_dropNe {N : List (OClauseE F Con Rol)} (hN : NeOnly N) {J : Interp F Con Rol D}
    (hJ : ModelE J N) : Model J (dropNe N) := by
  intro oc hoc d e hb
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  obtain ⟨h0, hne⟩ := List.mem_filter.1 h0
  have hne' : oc0.hne = [] := by simpa using hne
  rcases hJ oc0 h0 d e hb with h | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
  · exact h
  · rw [(hN oc0 h0).1] at hq; cases hq
  · rw [hne'] at hq; cases hq

/-- **Consistency does not change when the inequation clauses are dropped.** -/
theorem consistentAE_iff {N : List (OClauseE F Con Rol)} (hN : NeOnly N)
    (A : List (GA F Con Rol Ind)) : ConsistentAE N A ↔ ConsistentA (dropNe N) A := by
  constructor
  · rintro ⟨D, J, ind, hJ, hA⟩
    exact ⟨D, J, ind, model_dropNe hN hJ, hA⟩
  · rintro ⟨D, J, ind, hJ, hA⟩
    exact ⟨D × Option F, cpI J, fun o => (ind o, none), modelE_cp hN hJ,
      fun a ha => (holdsG_cp J ind a).2 (hA a ha)⟩

/-- **No subsumption changes when the inequation clauses are dropped.** -/
theorem entailsAE_iff {N : List (OClauseE F Con Rol)} (hN : NeOnly N)
    (A : List (GA F Con Rol Ind)) (B C : Con) : EntailsAE N A B C ↔ EntailsA (dropNe N) A B C := by
  constructor
  · intro h D J ind hJ d hB
    exact h (D × Option F) (cpI J) (fun o => (ind o, none))
      ⟨modelE_cp hN hJ.1, fun a ha => (holdsG_cp J ind a).2 (hJ.2 a ha)⟩ (d, none) hB
  · intro h D J ind hJ d hB
    exact h D J ind ⟨model_dropNe hN hJ.1, hJ.2⟩ d hB

theorem dropNe_guarded {N : List (OClauseE F Con Rol)} (hg : ∀ oc ∈ N, GuardedE oc) :
    ∀ oc ∈ dropNe N, oc.Guarded := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  have h := hg oc0 (List.mem_filter.1 h0).1
  exact ⟨h.1, h.2.1⟩

end Drop

/-! ## KM's clauses for number restrictions with an ABox -/

section Source

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
variable (intro : Concept CN RN → Bool)

local notation "GQ" => GA (FQ CN RN) (CSym CN RN) (RSym RN) Ind

/-- A fact over `Front`'s Skolem symbols as a fact over `FQ`. -/
def liftGA : GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind → GQ := mapGA Sum.inl id id

/-- KM's clauses: `trQG` and the definers of the asserted concepts. -/
def trQA (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :
    List (OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)) :=
  trQG intro O rs X ++ (Ab.cas.flatMap (fun p => defs intro (nnf true p.1))).map embedC

/-- KM's facts. -/
def trAQ (Ab : ABox CN RN Ind) : List GQ := (trA Ab).map liftGA

/-- Every number restriction is an at-least restriction on the right. -/
def AtLeastOnly (X : List (CAxG CN RN)) : Prop := ∀ ax ∈ X, ∃ n A r C, ax = .atLeast n A r C

variable {intro}

theorem holdsG_lift {D : Type} (J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D) (ind : Ind → D)
    (a : GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind) :
    holdsG J ind (liftGA a) ↔ holdsG (resI J) ind a := by
  have he : ∀ t : GT (FSym CN RN) Ind, evG J ind (mapGT Sum.inl t) = evG (resI J) ind t := by
    intro t; cases t <;> rfl
  cases a with
  | c B t => show J.conc B (evG J ind (mapGT Sum.inl t)) ↔ _; rw [he]; rfl
  | r R s t => show J.role R (evG J ind (mapGT Sum.inl s)) (evG J ind (mapGT Sum.inl t)) ↔ _
               rw [he, he]; rfl

theorem trAQ_ind (Ab : ABox CN RN Ind) : ∀ a ∈ trAQ (CN := CN) (RN := RN) Ab, IndAtom a := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  have := trA_ind Ab a0 h0
  rcases a0 with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o | ⟨k, o⟩
    · trivial
    · exact this.elim
  · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
    · trivial
    all_goals exact this.elim

theorem trQA_guarded (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN))
    (Ab : ABox CN RN Ind) : ∀ oc ∈ trQA intro O rs X Ab, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact trQG_guarded oc h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h0
    exact embedC_guarded (defs_guarded intro _ oc0 hp)

/-- **KM's clauses for at-least restrictions meet `NeOnly`.** -/
theorem trQA_neOnly {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}
    (hX : AtLeastOnly X) (Ab : ABox CN RN Ind) : NeOnly (trQA intro O rs X Ab) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
      exact ⟨rfl, fun q hq => by simp [embedC] at hq⟩
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
      obtain ⟨n, A, r, C, hax⟩ := hX _ (List.get_mem X k)
      rw [hax] at hk
      simp only [cardClG, atLeastCl, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hk
      rcases hk with ⟨i, rfl | rfl⟩ | ⟨p, hp, rfl⟩
      · exact ⟨rfl, fun q hq => by simp at hq⟩
      · exact ⟨rfl, fun q hq => by simp at hq⟩
      · refine ⟨rfl, fun q hq => ?_⟩
        simp only [List.mem_singleton] at hq
        subst hq
        refine ⟨_, _, rfl, fun h => ?_⟩
        have h1 : p.1.val = p.2.val := by simpa using h
        exact absurd (mem_pairs.1 hp) (by rw [Fin.lt_def, h1]; exact lt_irrefl _)
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, fun q hq => by simp [embedC] at hq⟩

variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Ab : ABox CN RN Ind}

theorem rmodel_nil {D : Type} (I : DInterp CN RN D) : RModel (rI I) (⟨[], []⟩ : RBox (RSym RN)) :=
  ⟨fun p hp => (by cases hp), fun p hp => (by cases hp)⟩

/-- The Skolem expansion of a source model is a model of KM's clauses and
facts. -/
theorem sk_modelAE {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : SModelGA I ind O X ⟨[], []⟩ Ab []) :
    ModelAE (skQG I X) ind (trQA intro O rs X Ab) (trAQ Ab) := by
  have hA : DModelA I ind O Ab := ⟨hI.1.1.1, hI.2.1, hI.2.2.1⟩
  have hS := sk_modelA (intro := intro) (rs := rs) hA
  refine ⟨modelE_app.2 ⟨skQG_model intro I X hI.1.1 rs, (modelE_embed _ _).2 ?_⟩, fun a ha => ?_⟩
  · intro oc hoc
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hoc
    exact sk_defs intro I _ oc hp
  · obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
    exact (holdsG_lift (skQG I X) ind a0).2 (hS.2 a0 h0)

/-- The reduct of a model of KM's clauses and facts is a source model. -/
theorem red_modelAE (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {D : Type} {J : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelAE J ind (trQA intro O rs X Ab) (trAQ Ab)) :
    SModelGA (red (resI J)) ind O X ⟨[], []⟩ Ab [] := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ.1
  have hG := red_gmodel hcov hneg hcg hng h1
  obtain ⟨h11, -⟩ := modelE_app.1 h1
  have hm : Model (resI J) (trG intro O rs X) := (modelE_embed J _).1 h11
  have hd : Model (resI J) (Ab.cas.flatMap (fun p => defs intro (nnf true p.1))) :=
    (modelE_embed J _).1 h2
  have hT : ModelA (resI J) ind (trT intro O rs Ab) (trA Ab) := by
    refine ⟨fun oc hoc => ?_, fun a ha => ?_⟩
    · rcases List.mem_append.1 hoc with h | h
      · exact hm oc (List.mem_append_left _ h)
      · exact hd oc h
    · exact (holdsG_lift J ind a).1 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  have hA := red_modelA hcov hneg hab hT
  exact ⟨⟨hG, rmodel_nil _⟩, hA.2.1, hA.2.2, fun t ht => by cases ht⟩

/-- **Number restrictions with an ABox: KM's clauses and facts have the
source's consistency.** -/
theorem atl_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔ ConsistentAE (trQA intro O rs X Ab) (trAQ Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, skQG I X, ind, sk_modelAE hI⟩
  · rintro ⟨D, J, ind, hJ⟩
    exact ⟨D, red (resI J), ind, red_modelAE hcov hneg hcg hng hab hJ⟩

/-- **… and its subsumptions between class names.** -/
theorem atl_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab) (A B : CN) :
    SGEntailsA O X ⟨[], []⟩ Ab [] A B ↔
      EntailsAE (trQA intro O rs X Ab) (trAQ Ab) (.inl A) (.inl B) := by
  constructor
  · intro h D J ind hJ d hA
    exact h D (red (resI J)) ind (red_modelAE hcov hneg hcg hng hab hJ) d hA
  · intro h D I ind hI d hA
    exact h D (skQG I X) ind (sk_modelAE hI) d hA

end Source

/-! ## The engine's run -/

section Run

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Ab : ABox CN RN Ind}

variable (CN RN) in
/-- Every class name is interned. -/
def namesE : Finset (CSym CN RN) := Finset.univ.image (fun A : CN => (Sum.inl A : CSym CN RN))

theorem mem_E {L : List (OClause (FQ CN RN) (CSym CN RN) (RSym RN))}
    {Af : List (GA (FQ CN RN) (CSym CN RN) (RSym RN) Ind)} (A : CN) :
    (.inl A : CSym CN RN) ∈ symsCG L Af (namesE CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

variable {L : List (OClause (FQ CN RN) (CSym CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (CSym CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesE CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesE CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **At-least restrictions with an ABox, end to end: consistency.**  For
ALCHI axioms, at-least restrictions `A ⊑ ≥ n r.C` (complex `A`, `C`, inverse
`r`) and an ABox of class and role assertions, the ontology is consistent iff
the saturated ground context of the engine's run on KM's clauses without the
inequation clauses (`L = dropNe (trQA …)`) and KM's facts does not hold the
empty clause. -/
theorem km_atl_abox_run_consistent (hL : L = dropNe (trQA intro O rs X Ab)) (hAf : Af = trAQ Ab)
    (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔
      PClause.bot ∉ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).1 := by
  rw [atl_consistent_iff hcov hneg hcg hng hab, consistentAE_iff (trQA_neOnly hX Ab), ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAQ_ind Ab))]
  exact km_ground_consistent_iff (finLG_guarded (hL ▸ dropNe_guarded (trQA_guarded O rs X Ab)))
    (fun _ h => h) (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAQ_ind Ab)) hirr htrans

/-- **At-least restrictions with an ABox, end to end: subsumption.**  `A ⊑ B`
holds iff the saturated ground context holds the empty clause, or the query
context of `A` holds the empty clause or `→ B(x)`. -/
theorem km_atl_abox_run_entails (hL : L = dropNe (trQA intro O rs X Ab)) (hAf : Af = trAQ Ab)
    (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsA O X ⟨[], []⟩ Ab [] A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl A)))) ∨
        unitC (.cx (pull _ (.inl B))) ∈
          (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl A))))) := by
  rw [atl_entails_iff hcov hneg hcg hng hab, entailsAE_iff (trQA_neOnly hX Ab), ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAQ_ind Ab)) (mem_E A) (mem_E B)]
  exact km_ground_entailsA_iff (finLG_guarded (hL ▸ dropNe_guarded (trQA_guarded O rs X Ab)))
    (fun _ h => h) (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAQ_ind Ab)) hirr htrans _ _
    (fun _ h => h)

end Run

end ContextCalculus.CBAlg.AtLeastGround
