import ContextCalculus.CBAlg.EngineLoop

/-!
# Soundness over KM's extended atoms; the two-way readout (twenty-third session)

`EngineLoop.posnom_readout` is the completeness side of the readout for
positive nominals: a closed state without `Q → B` gives a counter-model.  This
module proves the other side.  The atoms `XB` of a context with individual
terms are read in a first-order model `I` with Skolem functions, an
assignment `w` of the individuals (`{o}^I = {w o}`, `NomW`), and the values
`p` of `y` and `d` of `x` (`holdsB`):

* `B(x)`, `B(y)`, `B(f_i(x))`, `R(x, y)`, ... as in `holdsL`;
* `B(o)` is `w o ∈ B^I`; `R(x, o)` is `(d, w o) ∈ R^I`; `R(o, x)` likewise;
* `f_i(x) ≈ o` is `f_i^I(d) = w o`;
* `R(f_i(x), o)` (`so`) is `(f_i^I(d), w o) ∈ R^I`, `R(o, f_i(x))` likewise.

A clause is **valid** for a core `K` (`ValidB`) when it holds at every
`(I, w, p, d)` with `I` a model of the ontology clauses, `w` naming the
nominals, and every core atom true.  The ground context is the context with
the empty core.  Every rule of KM's nominal mode is resolution of premises
against a *side clause*; the side clauses are valid:

* `inst_validB`: an ontology clause with the neighbour at `y`, a successor
  `f_i(x)` or an individual (`z ↦ o`); `instR_validB`: the same instance after
  the Eq rewrite `f_i(x) ↦ o`, with the equalities used in the body;
* `eq_*_validB`: the congruence axioms of `f_i(x) ≈ o` for `B(f_i(x))`,
  `R(x, f_i(x))`, `R(f_i(x), x)`; `nomEq_validB`, `eqNom_validB`: the Nom
  rule `{o}(f_i(x)) ↔ f_i(x) ≈ o`; `nomSelf_validB`: `{o}(o)`;
  `nomX_validB`, `nomXinv_validB`: ground atoms read in a context whose `x` is
  in `{o}`;
* `inv_validB`: an ontology clause with the centre at an individual and the
  neighbour at the context's `x` (Hyper in the ground context after r-Succ),
  for clauses without Skolem terms;
* `pred_validB`: a valid successor clause over KM's interface `IfcB`, mapped
  by the Pred substitution `upB` with the successor's core in the body (the
  side clause of `PredGClG`);
* `validB_unit`, `validB_hyp`: core units and Succ / r-Succ hypotheses;
  `validB_mono`: ground-context clauses are valid everywhere (r-Pred, Join).

**`resA_validB`**: the hyperresolvent of valid premises against a valid side
clause is valid, with any free atoms kept in the body (`LocClB`, `HyperFull`,
`RPredCl`, `PredGClG` all use `resA`).  **`run_validB`**: a run in which every
new clause is valid whenever the previous state is valid keeps every clause
valid (subsumption deletion only removes clauses).

**Readout.**  **`entailsNom_of_validB`**: a valid clause `Γ → Δ` in the
context with core `{Q(x)}`, with `Γ ⊆ {Q(x)}` and `Δ ⊆ {B(x)}`, gives
`O ⊨ Q ⊑ B` over the models with singleton nominals.
**`not_consistentNom_of_validB`**: a valid empty clause in the ground context
refutes consistency.  **`posnom_entails_iff`**, **`posnom_consistent_iff`**:
with the conclusion of `posnom_model_fullS` (the completeness side), the
readout is two-way.
-/

namespace ContextCalculus.CBAlg.SoundB

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundRules
  ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.EngineLoop

set_option linter.unusedSectionVars false

/-! ## Resolution over a valuation, any atom type -/

section Gen

variable {α : Type} [DecidableEq α]

/-- **Hyperresolution is sound on one valuation.** -/
theorem resA_sat (free : α → Prop) [DecidablePred free] {body head : Finset α}
    {prem : α → PClause α} {v : α → Prop} (hside : (⟨body, head⟩ : PClause α).sat v)
    (hprem : ∀ a ∈ body, ¬ free a → (prem a).sat v) : (resA free body head prem).sat v := by
  classical
  intro hneg
  by_contra hno
  have hall : ∀ a ∈ body, v a := by
    intro a ha
    by_cases hf : free a
    · exact hneg a (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hf⟩))
    · obtain ⟨b, hb, hvb⟩ := hprem a ha hf (fun x hx => hneg x (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, hf⟩, hx⟩)))
      by_cases hba : b = a
      · exact hba ▸ hvb
      · exact absurd ⟨b, Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨a, Finset.mem_filter.2 ⟨ha, hf⟩, Finset.mem_erase.2 ⟨hba, hb⟩⟩), hvb⟩ hno
  obtain ⟨b, hb, hvb⟩ := hside hall
  exact hno ⟨b, Finset.mem_union_right _ hb, hvb⟩

theorem sat_weaken {c c' : PClause α} {v : α → Prop} (h : c.sat v) (hn : c.neg ⊆ c'.neg)
    (hp : c.pos ⊆ c'.pos) : c'.sat v := by
  intro hb
  obtain ⟨a, ha, hva⟩ := h (fun a ha => hb a (hn ha))
  exact ⟨a, hp ha, hva⟩

theorem sat_cut {c1 c2 c : PClause α} {v : α → Prop} (a : α) (h1 : c1.sat v) (h2 : c2.sat v)
    (hn : c1.neg ∪ c2.neg.erase a ⊆ c.neg) (hp : c1.pos.erase a ∪ c2.pos ⊆ c.pos) :
    c.sat v := by
  intro hb
  obtain ⟨b, hb1, hvb⟩ := h1 (fun x hx => hb x (hn (Finset.mem_union_left _ hx)))
  by_cases hba : b = a
  · subst hba
    obtain ⟨e, he, hve⟩ := h2 (fun x hx => by
      by_cases hxb : x = b
      · exact hxb ▸ hvb
      · exact hb x (hn (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxb, hx⟩))))
    exact ⟨e, hp (Finset.mem_union_right _ he), hve⟩
  · exact ⟨b, hp (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hba, hb1⟩)), hvb⟩

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-! ## Semantics of the extended atoms -/

/-- The value of an atom of `XB` at `x ↦ d`, `y ↦ p`, individuals by `w`. -/
def holdsB {D : Type} (I : Interp F Con Rol D) (w : Ind → D) (p d : D) :
    XB F Con Rol Ind → Prop
  | .a (.l a) => holdsL I p d a
  | .a (.g B o) => I.conc B (w o)
  | .a (.ro R o) => I.role R d (w o)
  | .a (.ri R o) => I.role R (w o) d
  | .a (.e i o) => I.fn i d = w o
  | .so R i o => I.role R (I.fn i d) (w o)
  | .si R i o => I.role R (w o) (I.fn i d)

/-- `w` names the nominals: `{o}^I = {w o}`. -/
def NomW {D : Type} (I : Interp F Con Rol D) (nom : Ind → Con) (w : Ind → D) : Prop :=
  ∀ o e, I.conc (nom o) e ↔ e = w o

/-- The valuations of a context with core `K`. -/
def ValsB (O : List (OClause F Con Rol)) (nom : Ind → Con) (K : Finset (XB F Con Rol Ind))
    (v : XB F Con Rol Ind → Prop) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (w : Ind → D) (p d : D), Model I O ∧ NomW I nom w ∧
    (∀ a ∈ K, holdsB I w p d a) ∧ v = holdsB I w p d

/-- A clause is valid for the core `K`. -/
def ValidB (O : List (OClause F Con Rol)) (nom : Ind → Con) (K : Finset (XB F Con Rol Ind))
    (c : PClause (XB F Con Rol Ind)) : Prop :=
  ∀ v, ValsB O nom K v → c.sat v

variable {O : List (OClause F Con Rol)} {nom : Ind → Con}

/-- A clause valid for a smaller core is valid for a larger one; in
particular every clause of the ground context (core `∅`) is valid in every
context (r-Pred, Join). -/
theorem validB_mono {K K' : Finset (XB F Con Rol Ind)} (hK : K ⊆ K')
    {c : PClause (XB F Con Rol Ind)} (h : ValidB O nom K c) : ValidB O nom K' c := by
  rintro v ⟨D, I, w, p, d, hm, hn, hk, rfl⟩
  exact h _ ⟨D, I, w, p, d, hm, hn, fun a ha => hk a (hK ha), rfl⟩

theorem validB_unit {K : Finset (XB F Con Rol Ind)} {a : XB F Con Rol Ind} (ha : a ∈ K) :
    ValidB O nom K ⟨∅, {a}⟩ := by
  rintro v ⟨D, I, w, p, d, -, -, hk, rfl⟩ -
  exact ⟨a, Finset.mem_singleton_self _, hk a ha⟩

theorem validB_hyp {K : Finset (XB F Con Rol Ind)} (a : XB F Con Rol Ind) :
    ValidB O nom K (hypA a) := by
  intro v _ hb
  exact ⟨a, Finset.mem_singleton_self _, hb a (Finset.mem_singleton_self _)⟩

/-- **Every rule's conclusion is valid**: hyperresolution of valid premises
against a valid side clause. -/
theorem resA_validB {K : Finset (XB F Con Rol Ind)} (free : XB F Con Rol Ind → Prop)
    [DecidablePred free] {body head : Finset (XB F Con Rol Ind)}
    {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hside : ValidB O nom K ⟨body, head⟩) (hprem : ∀ a ∈ body, ¬ free a → ValidB O nom K (prem a)) :
    ValidB O nom K (resA free body head prem) :=
  fun v hv => resA_sat free (hside v hv) (fun a ha hf => hprem a ha hf v hv)

theorem validB_weaken {K : Finset (XB F Con Rol Ind)} {c c' : PClause (XB F Con Rol Ind)}
    (h : ValidB O nom K c) (hn : c.neg ⊆ c'.neg) (hp : c.pos ⊆ c'.pos) : ValidB O nom K c' :=
  fun v hv => sat_weaken (h v hv) hn hp

theorem validB_cut {K : Finset (XB F Con Rol Ind)} {c1 c2 c : PClause (XB F Con Rol Ind)}
    (a : XB F Con Rol Ind) (h1 : ValidB O nom K c1) (h2 : ValidB O nom K c2)
    (hn : c1.neg ∪ c2.neg.erase a ⊆ c.neg) (hp : c1.pos.erase a ∪ c2.pos ⊆ c.pos) :
    ValidB O nom K c :=
  fun v hv => sat_cut a (h1 v hv) (h2 v hv) hn hp

/-! ## The side clauses -/

/-- The value of a neighbour target. -/
def tgt {D : Type} (I : Interp F Con Rol D) (w : Ind → D) (p d : D) : NX F Ind → D
  | .y => p
  | .f i => I.fn i d
  | .o o => w o

theorem holdsB_instX {D : Type} (I : Interp F Con Rol D) (w : Ind → D) (p d : D)
    {ρ : F → Option Ind} (hρ : ∀ i o, ρ i = some o → I.fn i d = w o) (σ : ℕ → NX F Ind)
    (hσ : ∀ j i, σ j = .f i → ρ i = none) (a : OA F Con Rol) :
    holdsB I w p d (.a (instX ρ σ a)) ↔ holdsO I d (fun j => tgt I w p d (σ j)) a := by
  rcases a with B | ⟨B, j | i⟩ | ⟨R, j | i⟩ | ⟨R, j | i⟩
  · rfl
  · rcases h : σ j with _ | i | o
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, SyncEq.rwA, hσ j i h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
  · rcases h : ρ i with _ | o
    · simp [instX, SyncEq.rwA, h, holdsB, holdsL, holdsO, evalO, evalN]
    · simp [instX, SyncEq.rwA, h, hρ i o h, holdsB, holdsL, holdsO, evalO, evalN]
  · rcases h : σ j with _ | i | o
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, SyncEq.rwA, hσ j i h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
  · rcases h : ρ i with _ | o
    · simp [instX, SyncEq.rwA, h, holdsB, holdsL, holdsO, evalO, evalN]
    · simp [instX, SyncEq.rwA, h, hρ i o h, holdsB, holdsL, holdsO, evalO, evalN]
  · rcases h : σ j with _ | i | o
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, SyncEq.rwA, hσ j i h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
    · simp [instX, h, holdsB, holdsL, holdsO, evalO, evalN, tgt]
  · rcases h : ρ i with _ | o
    · simp [instX, SyncEq.rwA, h, holdsB, holdsL, holdsO, evalO, evalN]
    · simp [instX, SyncEq.rwA, h, hρ i o h, holdsB, holdsL, holdsO, evalO, evalN]

/-- The instance of an ontology clause at the context's `x`, the neighbours
by `σ` (the predecessor, a successor, or an individual), every successor
position `f_i(x)` with `ρ i = some o` rewritten to `o`, with the equalities
`f_i(x) ≈ o` used in the body (`E`). -/
def instRB (ρ : F → Option Ind) (σ : ℕ → NX F Ind) (E : Finset (XB F Con Rol Ind))
    (oc : OClause F Con Rol) : PClause (XB F Con Rol Ind) :=
  ⟨E ∪ (oc.body.map (fun a => XB.a (instX ρ σ a))).toFinset,
    (oc.head.map (fun a => XB.a (instX ρ σ a))).toFinset⟩

/-- **Hyper composed with the Eq rewrite is sound.** -/
theorem instR_validB {K : Finset (XB F Con Rol Ind)} {oc : OClause F Con Rol} (hoc : oc ∈ O)
    {ρ : F → Option Ind} (σ : ℕ → NX F Ind) (hσ : ∀ j i, σ j = .f i → ρ i = none)
    {E : Finset (XB F Con Rol Ind)} (hE : ∀ i o, ρ i = some o → .a (.e i o) ∈ E) :
    ValidB O nom K (instRB ρ σ E oc) := by
  rintro v ⟨D, I, w, p, d, hm, -, -, rfl⟩ hb
  have hρ : ∀ i o, ρ i = some o → I.fn i d = w o := fun i o h =>
    hb _ (Finset.mem_union_left _ (hE i o h))
  obtain ⟨a, ha, hva⟩ := hm oc hoc d (fun j => tgt I w p d (σ j)) (fun a ha =>
    (holdsB_instX I w p d hρ σ hσ a).1 (hb _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)))))
  exact ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩),
    (holdsB_instX I w p d hρ σ hσ a).2 hva⟩

/-- **Hyper is sound** (no rewrite: `ρ = none`, `E = ∅`). -/
theorem inst_validB {K : Finset (XB F Con Rol Ind)} {oc : OClause F Con Rol} (hoc : oc ∈ O)
    (σ : ℕ → NX F Ind) : ValidB O nom K (instRB (fun _ => none) σ ∅ oc) :=
  instR_validB hoc σ (fun _ _ _ => rfl) (fun _ _ h => by simp at h)

variable (O nom) in
/-- The congruence axioms of `f_i(x) ≈ o` and the Nom rule. -/
theorem eq_cn_validB {K : Finset (XB F Con Rol Ind)} (i : F) (o : Ind) (B : Con) :
    ValidB O nom K ⟨{.a (.e i o), .a (.l (.cn B (.f i)))}, {.a (.g B o)}⟩ ∧
      ValidB O nom K ⟨{.a (.e i o), .a (.g B o)}, {.a (.l (.cn B (.f i)))}⟩ := by
  constructor <;> rintro v ⟨D, I, w, p, d, -, -, -, rfl⟩ hb <;>
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩ <;>
    have he := hb _ (Finset.mem_insert_self _ _) <;>
    have h2 := hb _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) <;>
    simp only [holdsB, holdsL, evalN] at he h2 ⊢
  · exact he ▸ h2
  · exact he ▸ h2

variable (O nom) in
theorem eq_out_validB {K : Finset (XB F Con Rol Ind)} (i : F) (o : Ind) (R : Rol) :
    ValidB O nom K ⟨{.a (.e i o), .a (.l (.out R (.f i)))}, {.a (.ro R o)}⟩ ∧
      ValidB O nom K ⟨{.a (.e i o), .a (.ro R o)}, {.a (.l (.out R (.f i)))}⟩ ∧
      ValidB O nom K ⟨{.a (.e i o), .a (.l (.inn R (.f i)))}, {.a (.ri R o)}⟩ ∧
      ValidB O nom K ⟨{.a (.e i o), .a (.ri R o)}, {.a (.l (.inn R (.f i)))}⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro v ⟨D, I, w, p, d, -, -, -, rfl⟩ hb <;>
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩ <;>
    have he := hb _ (Finset.mem_insert_self _ _) <;>
    have h2 := hb _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) <;>
    simp only [holdsB, holdsL, evalN] at he h2 ⊢
  · exact he ▸ h2
  · exact he ▸ h2
  · exact he ▸ h2
  · exact he ▸ h2

variable (O) in
/-- The Nom rule: a successor in `{o}` is `o`, and back. -/
theorem nomEq_validB {K : Finset (XB F Con Rol Ind)} (i : F) (o : Ind) :
    ValidB O nom K ⟨{.a (.l (.cn (nom o) (.f i)))}, {.a (.e i o)}⟩ ∧
      ValidB O nom K ⟨{.a (.e i o)}, {.a (.l (.cn (nom o) (.f i)))}⟩ := by
  constructor <;> rintro v ⟨D, I, w, p, d, -, hn, -, rfl⟩ hb <;>
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩ <;>
    have h := hb _ (Finset.mem_singleton_self _) <;>
    simp only [holdsB, holdsL, evalN] at h ⊢
  · exact (hn o _).1 h
  · exact (hn o _).2 h

variable (O) in
/-- `{o}(o)`, and ground atoms read at an `x` in `{o}`. -/
theorem nomSelf_validB {K : Finset (XB F Con Rol Ind)} (o : Ind) :
    ValidB O nom K ⟨∅, {.a (.g (nom o) o)}⟩ := by
  rintro v ⟨D, I, w, p, d, -, hn, -, rfl⟩ -
  exact ⟨_, Finset.mem_singleton_self _, (hn o (w o)).2 rfl⟩

variable (O) in
theorem nomX_validB {K : Finset (XB F Con Rol Ind)} (o : Ind) (B : Con) :
    ValidB O nom K ⟨{.a (.l (.cx (nom o))), .a (.l (.cx B))}, {.a (.g B o)}⟩ ∧
      ValidB O nom K ⟨{.a (.l (.cx (nom o))), .a (.g B o)}, {.a (.l (.cx B))}⟩ := by
  constructor <;> rintro v ⟨D, I, w, p, d, -, hn, -, rfl⟩ hb <;>
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩ <;>
    have he := hb _ (Finset.mem_insert_self _ _) <;>
    have h2 := hb _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) <;>
    simp only [holdsB, holdsL] at he h2 ⊢ <;>
    have hd := (hn o d).1 he
  · exact hd ▸ h2
  · exact hd ▸ h2

/-- The instance with the centre at the individual `o` and every neighbour at
the context's `x` (r-Succ, Hyper in the ground context). -/
def invB (o : Ind) (oc : OClause F Con Rol) : PClause (XB F Con Rol Ind) :=
  ⟨(oc.body.map (fun a => XB.a (invX o a))).toFinset,
    (oc.head.map (fun a => XB.a (invX o a))).toFinset⟩

theorem holdsB_invX {D : Type} (I : Interp F Con Rol D) (w : Ind → D) (p d : D) (o : Ind)
    (a : OA F Con Rol) (ha : a.hasF = false) :
    holdsB I w p d (.a (invX o a)) ↔ holdsO I (w o) (fun _ => d) a := by
  rcases a with B | ⟨B, j | i⟩ | ⟨R, j | i⟩ | ⟨R, j | i⟩ <;>
    simp_all [OA.hasF, OA.term?, invX, holdsB, holdsL, holdsO, evalO]

/-- **Hyper in the ground context is sound** for clauses without Skolem
terms. -/
theorem inv_validB {K : Finset (XB F Con Rol Ind)} {oc : OClause F Con Rol} (hoc : oc ∈ O)
    (hz : ∀ a ∈ oc.body ++ oc.head, a.hasF = false) (o : Ind) :
    ValidB O nom K (invB o oc) := by
  rintro v ⟨D, I, w, p, d, hm, -, -, rfl⟩ hb
  obtain ⟨a, ha, hva⟩ := hm oc hoc (w o) (fun _ => d) (fun a ha =>
    (holdsB_invX I w p d o a (hz a (List.mem_append_left _ ha))).1
      (hb _ (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩))))
  exact ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩),
    (holdsB_invX I w p d o a (hz a (List.mem_append_right _ ha))).2 hva⟩

/-- The Pred substitution is the parent's view of the child at `f_i(d)`. -/
theorem holdsB_upB {D : Type} (I : Interp F Con Rol D) (w : Ind → D) (p d : D) (i : F)
    (a : XB F Con Rol Ind) (ha : IfcB a) :
    holdsB I w d (I.fn i d) a ↔ holdsB I w p d (upB i a) := by
  rcases a with (a | _ | _ | _ | _) | _ | _ <;> simp only [IfcB] at ha
  · rcases a with B | ⟨B, _ | j⟩ | ⟨R, _ | j⟩ | ⟨R, _ | j⟩ <;>
      simp_all [LA.isV, upB, up, holdsB, holdsL, evalN]
  all_goals simp [upB, holdsB]

/-- **Pred is sound**: a valid successor clause over KM's interface, mapped by
`upB i` with the successor's core in the body, is valid in the parent (for
any parent core). -/
theorem pred_validB {K Kc : Finset (XB F Con Rol Ind)} (i : F) {c : PClause (XB F Con Rol Ind)}
    (hc : ValidB O nom Kc c) (hif : ∀ a ∈ c.neg ∪ c.pos ∪ Kc, IfcB a) :
    ValidB O nom K ⟨(c.neg ∪ Kc).image (upB i), c.pos.image (upB i)⟩ := by
  rintro v ⟨D, I, w, p, d, hm, hn, -, rfl⟩ hb
  have hup : ∀ a ∈ c.neg ∪ Kc, holdsB I w d (I.fn i d) a := fun a ha =>
    (holdsB_upB I w p d i a (hif a (by
      rcases Finset.mem_union.1 ha with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h))).2 (hb _ (Finset.mem_image_of_mem _ ha))
  obtain ⟨a, ha, hva⟩ := hc _ ⟨D, I, w, d, I.fn i d, hm, hn,
    fun a ha => hup a (Finset.mem_union_right _ ha), rfl⟩
    (fun a ha => hup a (Finset.mem_union_left _ ha))
  exact ⟨_, Finset.mem_image_of_mem _ ha,
    (holdsB_upB I w p d i a (hif a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))).1 hva⟩

/-! ## The rule conclusions of the closure conditions -/

/-- The conclusion of `PredGClG` (Pred with ground body atoms kept) is valid
in the parent when the child clause is valid and the parent premises are. -/
theorem predG_step_validB {K Kc : Finset (XB F Con Rol Ind)} (i : F)
    {c : PClause (XB F Con Rol Ind)} (hc : ValidB O nom Kc c)
    (hif : ∀ a ∈ c.neg ∪ c.pos ∪ Kc, IfcB a) {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ (c.neg ∪ Kc).image (upB i), ¬ IsGB a → ValidB O nom K (prem a)) :
    ValidB O nom K (resA IsGB ((c.neg ∪ Kc).image (upB i)) (c.pos.image (upB i)) prem) :=
  resA_validB IsGB (pred_validB i hc hif) hprem

/-- The conclusion of `RPredCl` (r-Pred of a ground-context clause into a
context) is valid there. -/
theorem rpred_step_validB {K : Finset (XB F Con Rol Ind)} (free : XB F Con Rol Ind → Prop)
    [DecidablePred free] {d : PClause (XB F Con Rol Ind)} (hd : ValidB O nom ∅ d)
    {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ d.neg, ¬ free a → ValidB O nom K (prem a)) :
    ValidB O nom K (resA free d.neg d.pos prem) :=
  resA_validB free (validB_mono (Finset.empty_subset _) hd) hprem

/-- The conclusion of `HyperFull` (Hyper in the ground context with the
centre at `o`) is valid in the ground context. -/
theorem hyperFull_step_validB {oc : OClause F Con Rol} (hoc : oc ∈ O)
    (hz : ∀ a ∈ oc.body ++ oc.head, a.hasF = false) (o : Ind)
    {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ (invB o oc).neg, ValidB O nom ∅ (prem a)) :
    ValidB O nom ∅ (resA (fun _ => False) (invB o oc).neg (invB o oc).pos prem) :=
  resA_validB _ (inv_validB hoc hz o) (fun a ha _ => hprem a ha)

/-- The conclusion of `LocClB`'s Hyper composed with the Eq rewrite is valid
once the equality premises are resolved as well. -/
theorem loc_step_validB {K : Finset (XB F Con Rol Ind)} {oc : OClause F Con Rol} (hoc : oc ∈ O)
    {ρ : F → Option Ind} (σ : ℕ → NX F Ind) (hσ : ∀ j i, σ j = .f i → ρ i = none)
    {E : Finset (XB F Con Rol Ind)} (hE : ∀ i o, ρ i = some o → .a (.e i o) ∈ E)
    {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ (instRB ρ σ E oc).neg, ¬ IsGB a → ValidB O nom K (prem a)) :
    ValidB O nom K (resA IsGB (instRB ρ σ E oc).neg (instRB ρ σ E oc).pos prem) :=
  resA_validB IsGB (instR_validB hoc σ hσ hE) hprem

/-! ## Runs -/

/-- **Soundness along a run**: if every clause of the initial state is valid
and every clause of a later state is either kept or valid whenever the
previous state is, every clause of every state is valid.  Subsumption
deletion only removes clauses, so it needs no argument. -/
theorem run_validB {U : Type} (K : U → Finset (XB F Con Rol Ind))
    (S : ℕ → U → Finset (PClause (XB F Con Rol Ind)))
    (h0 : ∀ u, ∀ c ∈ S 0 u, ValidB O nom (K u) c)
    (hstep : ∀ k u, ∀ c ∈ S (k + 1) u, c ∈ S k u ∨
      ((∀ u', ∀ d ∈ S k u', ValidB O nom (K u') d) → ValidB O nom (K u) c)) :
    ∀ k u, ∀ c ∈ S k u, ValidB O nom (K u) c := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro u c hc
    rcases hstep k u c hc with h | h
    · exact ih u c h
    · exact h ih

/-! ## The readout -/

theorem nomW_of_nomOK {D : Type} {I : Interp F Con Rol D} (h : NomOK I nom) :
    ∃ w : Ind → D, NomW I nom w :=
  ⟨fun o => Classical.choose (h o), fun o => Classical.choose_spec (h o)⟩

/-- **Soundness of the readout of a subsumption.** -/
theorem entailsNom_of_validB {Q B : Con} {c : PClause (XB F Con Rol Ind)}
    (hc : ValidB O nom {.a (.l (.cx Q))} c) (hn : c.neg ⊆ {.a (.l (.cx Q))})
    (hp : c.pos ⊆ {.a (.l (.cx B))}) : EntailsNom O nom Q B := by
  intro D I hm hnom d hQ
  obtain ⟨w, hw⟩ := nomW_of_nomOK hnom
  have hQd : holdsB I w d d (.a (.l (.cx Q))) := hQ
  obtain ⟨a, ha, hva⟩ := hc _ ⟨D, I, w, d, d, hm, hw, fun a ha => by
      rw [Finset.mem_singleton] at ha; subst ha; exact hQd, rfl⟩
    (fun a ha => by have := hn ha; rw [Finset.mem_singleton] at this; subst this; exact hQd)
  have := hp ha
  rw [Finset.mem_singleton] at this
  subst this
  exact hva

/-- **Soundness of the readout of inconsistency**: the empty clause in the
ground context. -/
theorem not_consistentNom_of_validB (o : Ind) (h : ValidB O nom ∅ PClause.bot) :
    ¬ ConsistentNom O nom := by
  rintro ⟨D, I, hm, hnom⟩
  obtain ⟨w, hw⟩ := nomW_of_nomOK hnom
  exact PClause.not_sat_bot _ (h _ ⟨D, I, w, w o, w o, hm, hw, by simp, rfl⟩)

/-- **The two-way readout of a subsumption.**  The context with core
`{Q(x)}` holds only valid clauses (`hsound`, from `run_validB` and the side
clauses above); its element `e0` of the realisation reads its valuation `VB
e0`, which is good for the context's clauses (the root hypothesis of
`posnom_model_fullS`), and the realisation is a model (the conclusion of
`posnom_model_fullS`, `hfull`).  `hB` is KM's readout convention: a clause
with `B(x)` maximal has `B(x)` as its only head atom and its body in the
core (the query atom is the least atom of the context, and ground body atoms
have been resolved by r-Pred). -/
theorem posnom_entails_iff {E : Type} {r : Real F Con Rol Ind E}
    {VB : E → XB F Con Rol Ind → Prop} (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) {e0 : E}
    {Q B : Con} {SQ : Finset (PClause (XB F Con Rol Ind))}
    {lt : XB F Con Rol Ind → XB F Con Rol Ind → Prop}
    (hsound : ∀ c ∈ SQ, ValidB O nom {.a (.l (.cx Q))} c)
    (hfull : Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0)
    (hgood : GoodG IsGB lt SQ (VB e0))
    (hB : ∀ c ∈ SQ, MaxA lt c (.a (.l (.cx B))) →
      c.pos ⊆ {.a (.l (.cx B))} ∧ c.neg ⊆ {.a (.l (.cx Q))}) :
    (∃ c ∈ SQ, c.neg ⊆ {.a (.l (.cx Q))} ∧ c.pos ⊆ {.a (.l (.cx B))}) ↔
      EntailsNom O nom Q B := by
  constructor
  · rintro ⟨c, hc, hn, hp⟩
    exact entailsNom_of_validB (hsound c hc) hn hp
  · intro hE
    by_contra hno
    have hVB : VB e0 (.a (.l (.cx B))) := by
      by_contra hnb
      exact (posnom_readout hVr hfull hnb).1 hE
    obtain ⟨c, hc, hmax, -, -⟩ := hgood.2 _ hVB (by simp [IsGB])
    obtain ⟨hp, hn⟩ := hB c hc hmax
    exact hno ⟨c, hc, hn, hp⟩

/-- **The two-way readout of consistency.**  The ground context (core `∅`)
holds only valid clauses; when it does not hold the empty clause, the run
meets the hypotheses of `posnom_model_fullS` and its conclusion holds
(`hcomp`). -/
theorem posnom_consistent_iff (o : Ind) {E : Type} {r : Real F Con Rol Ind E}
    {SG : Finset (PClause (XB F Con Rol Ind))}
    (hsound : ∀ c ∈ SG, ValidB O nom ∅ c)
    (hcomp : PClause.bot ∉ SG →
      Model r.interp O ∧ ∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) :
    PClause.bot ∉ SG ↔ ConsistentNom O nom := by
  constructor
  · intro h
    obtain ⟨hm, hn⟩ := hcomp h
    exact ⟨E, r.interp, hm, fun o => ⟨r.ind o, hn o⟩⟩
  · intro hc hb
    exact not_consistentNom_of_validB o (hsound _ hb) hc

end ContextCalculus.CBAlg.SoundB
