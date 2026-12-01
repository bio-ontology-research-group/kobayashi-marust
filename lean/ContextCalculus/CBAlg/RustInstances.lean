import ContextCalculus.CBAlg.Classification

/-!
# KM's literal order and expansion strategies as instances of the model

`rustLt` transcribes `pred_lteq_base` (engine/src/calc.rs) on the
equality-free, nominal-free atoms, as the strict part used by
`compute_max_head_mask` (clause.rs: a head literal is maximal when no other
head literal is `lteq`-above it):

* predecessor triggers (`Pred::is_pred_trigger`: every `B(y)`, `R(x,y)` when
  the role's backward trigger bit is set, `R(y,x)` when its forward bit is
  set) lie below every other atom and are mutually incomparable;
* otherwise atoms are compared term-major on their largest term
  (`y < x < f_1(x) < f_2(x) < …`, the `u32` term encoding);
* for the same largest term: two concepts are compared by the concept tie
  `ctie` (empty in the default incomparable regime, `i1 == i2`; in the
  Sequoia regime `KM_SEQ_ORDER`, internal definers are ordered by iri above
  named concepts); a concept lies below a role; two roles are compared
  lexicographically by source term, target term, role iri.

The theorems show that this order satisfies `OrdSpec` for every choice of
trigger bits, term ranks and role ranks, and that `B(x)` is minimal among the
atoms without `y` whenever no concept lies below `B` in `ctie` (every concept
for the incomparable regime, every named concept for the Sequoia regime).

The strategies: the central strategy (engine.rs `central_successor_for_key`,
default) keys the successor by the fact triggers (its core) and the
conditional triggers; the pay-as-you-go strategy (`successor_for`,
`KM_NO_CENTRAL`) uses one empty-core context per function symbol.  Both meet
`Setup.WF`.  In both, the predecessor-label offer runs iff the ontology has a
backward role atom (`clause_enables_rsucc`), as in the engine.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section Order

variable (fr : F → ℕ) (rr : Rol → ℕ) (bwd fwd : Rol → Bool) (ctie : Con → Con → Prop)

/-- Term rank: `y = 0`, `x = 1`, `f_i(x) = fr i + 2`. -/
def tr : NT F → ℕ
  | .y => 0
  | .f i => fr i + 2

/-- Rank of the largest term of an atom (calc.rs `max_term`). -/
def mt : LA F Con Rol → ℕ
  | .cx _ => 1
  | .cn _ n => tr fr n
  | .out _ n => max 1 (tr fr n)
  | .inn _ n => max 1 (tr fr n)

/-- Predecessor triggers (calc.rs `Pred::is_pred_trigger`). -/
def pr : LA F Con Rol → Bool
  | .cn _ .y => true
  | .out R .y => bwd R
  | .inn R .y => fwd R
  | _ => false

/-- Lexicographic strict comparison of role keys `(source, target, iri)`. -/
def lex3 (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- Role keys. -/
def rkey : LA F Con Rol → ℕ × ℕ × ℕ
  | .out R n => (1, tr fr n, rr R)
  | .inn R n => (tr fr n, 1, rr R)
  | _ => (0, 0, 0)

def isRole : LA F Con Rol → Bool
  | .out _ _ => true
  | .inn _ _ => true
  | _ => false

def conOf : LA F Con Rol → Option Con
  | .cx B => some B
  | .cn B _ => some B
  | _ => none

/-- The tie-break for atoms with the same largest term. -/
def tie (a b : LA F Con Rol) : Prop :=
  match conOf a, conOf b with
  | some A, some B => ctie A B
  | some _, none => True
  | none, some _ => False
  | none, none => lex3 (rkey fr rr a) (rkey fr rr b)

/-- The strict literal order of the engine on local atoms. -/
def rustLt (a b : LA F Con Rol) : Prop :=
  (pr bwd fwd a = true ∧ pr bwd fwd b = false) ∨
    (pr bwd fwd a = false ∧ pr bwd fwd b = false ∧
      (mt fr a < mt fr b ∨ (mt fr a = mt fr b ∧ tie fr rr ctie a b)))

variable {fr rr bwd fwd ctie}

theorem conOf_none {a : LA F Con Rol} (h : conOf a = none) : isRole a = true := by
  cases a <;> simp_all [conOf, isRole]

theorem tie_irrefl (hc : ∀ A, ¬ ctie A A) (a : LA F Con Rol) : ¬ tie fr rr ctie a a := by
  unfold tie
  rcases h : conOf a with _ | A
  · simp only [lex3]; omega
  · exact hc A

theorem tie_trans (hc : ∀ A B C, ctie A B → ctie B C → ctie A C) {a b c : LA F Con Rol}
    (h1 : tie fr rr ctie a b) (h2 : tie fr rr ctie b c) : tie fr rr ctie a c := by
  unfold tie at *
  rcases ha : conOf a with _ | A <;> rcases hb : conOf b with _ | B <;>
    rcases hc' : conOf c with _ | C <;> simp only [ha, hb, hc'] at h1 h2 ⊢
  · unfold lex3 at *; omega
  · exact hc A B C h1 h2

theorem rustLt_irrefl (hc : ∀ A, ¬ ctie A A) (a : LA F Con Rol) :
    ¬ rustLt fr rr bwd fwd ctie a a := by
  rintro (⟨h1, h2⟩ | ⟨-, -, h | ⟨-, h⟩⟩)
  · rw [h1] at h2; exact Bool.noConfusion h2
  · exact lt_irrefl _ h
  · exact tie_irrefl hc a h

theorem rustLt_trans (hc : ∀ A B C, ctie A B → ctie B C → ctie A C) {a b c : LA F Con Rol}
    (h1 : rustLt fr rr bwd fwd ctie a b) (h2 : rustLt fr rr bwd fwd ctie b c) :
    rustLt fr rr bwd fwd ctie a c := by
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ <;> rcases h2 with ⟨hb', hc'⟩ | ⟨hb', hc', h2⟩
  · rw [hb] at hb'; exact Bool.noConfusion hb'
  · exact Or.inl ⟨ha, hc'⟩
  · rw [hb] at hb'; exact Bool.noConfusion hb'
  · refine Or.inr ⟨ha, hc', ?_⟩
    rcases h1 with h1 | ⟨e1, t1⟩ <;> rcases h2 with h2 | ⟨e2, t2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, tie_trans hc t1 t2⟩

theorem isV_iff_mt (a : LA F Con Rol) : a.isV = true ↔ mt fr a ≤ 1 := by
  cases a with
  | cx _ => simp [LA.isV, mt]
  | cn _ n => cases n <;> simp [LA.isV, mt, tr]
  | out _ n => cases n <;> simp [LA.isV, mt, tr]
  | inn _ n => cases n <;> simp [LA.isV, mt, tr]

theorem pr_isV {a : LA F Con Rol} (h : pr bwd fwd a = true) : a.isV = true ∧ a.isY = true := by
  cases a with
  | cx _ => simp [pr] at h
  | cn _ n => cases n <;> simp_all [pr, LA.isV, LA.isY]
  | out _ n => cases n <;> simp_all [pr, LA.isV, LA.isY]
  | inn _ n => cases n <;> simp_all [pr, LA.isV, LA.isY]

theorem rustLt_down {a b : LA F Con Rol} (h : rustLt fr rr bwd fwd ctie a b)
    (hb : b.isV = true) : a.isV = true := by
  rcases h with ⟨ha, -⟩ | ⟨-, -, h⟩
  · exact (pr_isV ha).1
  · rw [isV_iff_mt (fr := fr)] at hb ⊢
    rcases h with h | ⟨h, -⟩ <;> omega

/-- The engine's order meets the order conditions of the completeness proof. -/
theorem rust_ordSpec {Ctx : Type} [Fintype F] [Fintype Con] [Fintype Rol]
    (P : Setup F Con Rol Ctx) (hord : P.ord = fun _ => rustLt fr rr bwd fwd ctie)
    (hc1 : ∀ A, ¬ ctie A A) (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C) : OrdSpec P := by
  refine ⟨fun v a => ?_, fun v a b c h1 h2 => ?_, fun v a b h hb => ?_⟩ <;> rw [hord] at *
  · exact rustLt_irrefl hc1 a
  · exact rustLt_trans hc2 h1 h2
  · exact rustLt_down h hb

/-- `B(x)` is minimal among atoms without `y` when nothing lies below `B` in
the concept tie. -/
theorem rust_readout_min {B : Con} (hB : ∀ A, ¬ ctie A B) (a : LA F Con Rol)
    (ha : a.isY = false) : ¬ rustLt fr rr bwd fwd ctie a (.cx B) := by
  rintro (⟨h, -⟩ | ⟨hpa, -, h⟩)
  · rw [(pr_isV h).2] at ha; exact Bool.noConfusion ha
  · cases a with
    | cx A =>
      rcases h with h | ⟨-, h⟩
      · simp [mt] at h
      · exact hB A h
    | cn A n =>
      cases n with
      | y => simp [LA.isY] at ha
      | f i => rcases h with h | ⟨h, -⟩ <;> simp [mt, tr] at h
    | out R n =>
      cases n with
      | y => simp [LA.isY] at ha
      | f i => rcases h with h | ⟨h, -⟩ <;> simp [mt, tr] at h
    | inn R n =>
      cases n with
      | y => simp [LA.isY] at ha
      | f i => rcases h with h | ⟨h, -⟩ <;> simp [mt, tr] at h

/-- The default regime: concepts on the same term are incomparable. -/
def incomparable : Con → Con → Prop := fun _ _ => False

/-- The Sequoia regime (`KM_SEQ_ORDER`): internal definers ordered by iri
rank above named concepts, named concepts mutually incomparable. -/
def sequoiaTie (internal : Con → Bool) (cr : Con → ℕ) : Con → Con → Prop := fun A B =>
  (internal A = true ∧ internal B = true ∧ cr A < cr B) ∨
    (internal A = false ∧ internal B = true)

theorem sequoiaTie_irrefl (internal : Con → Bool) (cr : Con → ℕ) (A : Con) :
    ¬ sequoiaTie internal cr A A := by
  rintro (⟨-, -, h⟩ | ⟨h1, h2⟩)
  · exact lt_irrefl _ h
  · rw [h1] at h2; exact Bool.noConfusion h2

theorem sequoiaTie_trans (internal : Con → Bool) (cr : Con → ℕ) {A B C : Con}
    (h1 : sequoiaTie internal cr A B) (h2 : sequoiaTie internal cr B C) :
    sequoiaTie internal cr A C := by
  rcases h1 with ⟨a1, b1, l1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2, l2⟩ | ⟨a2, b2⟩
  · exact Or.inl ⟨a1, b2, lt_trans l1 l2⟩
  · rw [b1] at a2; exact Bool.noConfusion a2
  · exact Or.inr ⟨a1, b2⟩
  · rw [b1] at a2; exact Bool.noConfusion a2

theorem sequoiaTie_named_min (internal : Con → Bool) (cr : Con → ℕ) {B : Con}
    (hB : internal B = false) (A : Con) : ¬ sequoiaTie internal cr A B := by
  rintro (⟨-, h, -⟩ | ⟨-, h⟩) <;> rw [hB] at h <;> exact Bool.noConfusion h

end Order

/-! ## Strategies -/

section Strategies

variable [Fintype F] [Fintype Con] [Fintype Rol]

/-- The ontology has a backward role atom `R(z,x)` (engine.rs
`clause_enables_rsucc`, which switches on the predecessor-label offer). -/
def OA.isInnB : OA F Con Rol → Bool
  | .inn _ _ => true
  | _ => false

def hasInnB (O : List (OClause F Con Rol)) : Bool :=
  O.any fun oc => (oc.body ++ oc.head).any OA.isInnB

theorem noInn_of_hasInnB {O : List (OClause F Con Rol)} (h : hasInnB O = false) :
    ∀ oc ∈ O, oc.NoInn := by
  intro oc hoc a ha R t hat
  subst hat
  have : hasInnB O = true := by
    unfold hasInnB
    rw [List.any_eq_true]
    exact ⟨oc, hoc, List.any_eq_true.2 ⟨_, ha, rfl⟩⟩
  rw [h] at this; exact Bool.noConfusion this

/-- Admissible successor cores: interface atoms, and without the offer no
atom `R(x,y)` (no such fact trigger exists then). -/
def CoreOK (off : Bool) (a : LA F Con Rol) : Prop := a.isV = true ∧ (off = true ∨ isOutY a = false)

instance (off : Bool) (a : LA F Con Rol) : Decidable (CoreOK off a) := by
  unfold CoreOK; infer_instance

/-- Successor keys of the central strategy: a core and the conditional
triggers. -/
def CentralKey (F Con Rol : Type) [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] (off : Bool) :=
  {p : Finset (LA F Con Rol) × Finset (LA F Con Rol) // ∀ a ∈ p.1, CoreOK off a}

/-- Contexts of the central strategy: query contexts (`none` = the `⊤`
context of the consistency test) and successor contexts. -/
abbrev CentralCtx (F Con Rol : Type) [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
    (off : Bool) :=
  Option Con ⊕ CentralKey F Con Rol off

instance (off : Bool) : Fintype (CentralKey F Con Rol off) := by unfold CentralKey; infer_instance
instance (off : Bool) : DecidableEq (CentralKey F Con Rol off) := by
  unfold CentralKey; infer_instance

/-- Cores: `{A(x)}` for the query context of `A`, `∅` for `⊤`, the key's
core for successors. -/
def centralCore {off : Bool} : CentralCtx F Con Rol off → Finset (LA F Con Rol)
  | .inl (some A) => {.cx A}
  | .inl none => ∅
  | .inr k => k.1.1

/-- The central strategy: core = admissible fact triggers, key extra = the
remaining triggers. -/
def centralStrat {off : Bool} (_u : CentralCtx F Con Rol off) (_i : F)
    (K T : Finset (LA F Con Rol)) : CentralCtx F Con Rol off :=
  .inr ⟨(K.filter (CoreOK off), T \ K), fun a ha => (Finset.mem_filter.1 ha).2⟩

/-- The run of the central strategy with order `ord`; the offer is on iff the
ontology has a backward role atom. -/
def centralSetup (O : List (OClause F Con Rol))
    (ord : CentralCtx F Con Rol (hasInnB O) → LA F Con Rol → LA F Con Rol → Prop) :
    Setup F Con Rol (CentralCtx F Con Rol (hasInnB O)) :=
  ⟨O, ord, centralCore, fun v => v.isLeft = true, centralStrat, hasInnB O⟩

theorem centralSetup_wf {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (ord : CentralCtx F Con Rol (hasInnB O) → LA F Con Rol → LA F Con Rol → Prop) :
    (centralSetup O ord).WF := by
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    rcases v with (_ | A) | k
    · simp [centralSetup, centralCore] at ha
    · simp only [centralSetup, centralCore, Finset.mem_singleton] at ha; subst ha; rfl
    · exact (k.2 a ha).1
  · intro v hv a ha
    rcases v with (_ | A) | k
    · simp [centralSetup, centralCore] at ha
    · simp only [centralSetup, centralCore, Finset.mem_singleton] at ha; subst ha; rfl
    · simp [centralSetup] at hv
  · intro u i K T a ha
    exact (Finset.mem_filter.1 ha).1
  · intro u i K T; simp [centralSetup, centralStrat]

theorem centralSetup_offerOK {O : List (OClause F Con Rol)}
    (ord : CentralCtx F Con Rol (hasInnB O) → LA F Con Rol → LA F Con Rol → Prop) :
    OfferOK (centralSetup O ord) := by
  intro hoff
  refine ⟨noInn_of_hasInnB hoff, ?_⟩
  intro v a ha
  rcases v with (_ | A) | k
  · simp [centralSetup, centralCore] at ha
  · simp only [centralSetup, centralCore, Finset.mem_singleton] at ha; subst ha; rfl
  · rcases (k.2 a ha).2 with h | h
    · simp only [centralSetup] at hoff; rw [hoff] at h; exact Bool.noConfusion h
    · exact h

/-- Contexts of the pay-as-you-go strategy: one empty-core successor per
function symbol. -/
abbrev PerFCtx (F Con : Type) := Option Con ⊕ F

def perFCore : PerFCtx F Con → Finset (LA F Con Rol)
  | .inl (some A) => {.cx A}
  | .inl none => ∅
  | .inr _ => ∅

def perFSetup (O : List (OClause F Con Rol))
    (ord : PerFCtx F Con → LA F Con Rol → LA F Con Rol → Prop) :
    Setup F Con Rol (PerFCtx F Con) :=
  ⟨O, ord, perFCore, fun v => v.isLeft = true, fun _ i _ _ => .inr i, hasInnB O⟩

theorem perFSetup_wf {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (ord : PerFCtx F Con → LA F Con Rol → LA F Con Rol → Prop) :
    (perFSetup O ord).WF := by
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    rcases v with (_ | A) | k
    · simp [perFSetup, perFCore] at ha
    · simp only [perFSetup, perFCore, Finset.mem_singleton] at ha; subst ha; rfl
    · simp [perFSetup, perFCore] at ha
  · intro v hv a ha
    rcases v with (_ | A) | k
    · simp [perFSetup, perFCore] at ha
    · simp only [perFSetup, perFCore, Finset.mem_singleton] at ha; subst ha; rfl
    · simp [perFSetup] at hv
  · intro u i K T a ha; simp [perFSetup, perFCore] at ha
  · intro u i K T; simp [perFSetup]

theorem perFSetup_offerOK {O : List (OClause F Con Rol)}
    (ord : PerFCtx F Con → LA F Con Rol → LA F Con Rol → Prop) :
    OfferOK (perFSetup O ord) := by
  intro hoff
  refine ⟨noInn_of_hasInnB hoff, ?_⟩
  intro v a ha
  rcases v with (_ | A) | k
  · simp [perFSetup, perFCore] at ha
  · simp only [perFSetup, perFCore, Finset.mem_singleton] at ha; subst ha; rfl
  · simp [perFSetup, perFCore] at ha

end Strategies

/-! ## The engine's classification, central strategy, engine order -/

section Main

variable [Fintype F] [Fintype Con] [Fintype Rol]
variable (O : List (OClause F Con Rol)) (fr : F → ℕ) (rr : Rol → ℕ) (bwd fwd : Rol → Bool)
  (ctie : Con → Con → Prop)

/-- The run that mirrors the default engine: central strategy, engine order. -/
noncomputable def kmRun : CentralCtx F Con Rol (hasInnB O) → Finset (PClause (LA F Con Rol)) :=
  saturate (centralSetup O (fun _ => rustLt fr rr bwd fwd ctie))

variable {O fr rr bwd fwd ctie}

/-- **Unsatisfiable classes are read off exactly.** -/
theorem km_unsat_iff (hg : ∀ oc ∈ O, oc.Guarded) (hc1 : ∀ A, ¬ ctie A A)
    (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C) (A : Con) :
    PClause.bot ∈ kmRun O fr rr bwd fwd ctie (.inl (some A)) ↔ Unsat O A :=
  unsat_iff (centralSetup_wf hg _) (rust_ordSpec _ rfl hc1 hc2) (centralSetup_offerOK _) (r := .inl (some A)) rfl rfl

/-- **Subsumptions are read off exactly** for every concept with nothing
below it in the concept tie. -/
theorem km_entails_iff (hg : ∀ oc ∈ O, oc.Guarded) (hc1 : ∀ A, ¬ ctie A A)
    (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C) (A B : Con) (hB : ∀ C, ¬ ctie C B) :
    (PClause.bot ∈ kmRun O fr rr bwd fwd ctie (.inl (some A)) ∨
      unitC (.cx B) ∈ kmRun O fr rr bwd fwd ctie (.inl (some A))) ↔ Entails O A B :=
  entails_iff (centralSetup_wf hg _) (rust_ordSpec _ rfl hc1 hc2) (centralSetup_offerOK _) (r := .inl (some A)) rfl rfl
    (fun a ha => rust_readout_min hB a ha)

/-- **Consistency is read off exactly** from the `⊤` context. -/
theorem km_consistent_iff (hg : ∀ oc ∈ O, oc.Guarded) (hc1 : ∀ A, ¬ ctie A A)
    (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C) :
    PClause.bot ∉ kmRun O fr rr bwd fwd ctie (.inl none) ↔ Consistent O :=
  consistent_iff (centralSetup_wf hg _) (rust_ordSpec _ rfl hc1 hc2) (centralSetup_offerOK _) (r := .inl none) rfl rfl

/-- The default incomparable regime: every subsumption is read off exactly. -/
theorem km_default_entails_iff (hg : ∀ oc ∈ O, oc.Guarded) (A B : Con) :
    (PClause.bot ∈ kmRun O fr rr bwd fwd incomparable (.inl (some A)) ∨
      unitC (.cx B) ∈ kmRun O fr rr bwd fwd incomparable (.inl (some A))) ↔ Entails O A B :=
  km_entails_iff hg (fun _ h => h) (fun _ _ _ h _ => h) A B (fun _ h => h)

/-- The Sequoia regime: every subsumption with a named superclass is read off
exactly. -/
theorem km_sequoia_entails_iff (hg : ∀ oc ∈ O, oc.Guarded) (internal : Con → Bool)
    (cr : Con → ℕ) (A B : Con) (hB : internal B = false) :
    (PClause.bot ∈ kmRun O fr rr bwd fwd (sequoiaTie internal cr) (.inl (some A)) ∨
      unitC (.cx B) ∈ kmRun O fr rr bwd fwd (sequoiaTie internal cr) (.inl (some A))) ↔
      Entails O A B :=
  km_entails_iff hg (sequoiaTie_irrefl internal cr) (fun _ _ _ h1 h2 => sequoiaTie_trans _ _ h1 h2)
    A B (sequoiaTie_named_min internal cr hB)

end Main

end ContextCalculus.CBAlg
