import ContextCalculus.CBAlg.PosNomShallow

/-!
# Positive nominals: the engine-side model from a closed state

`PosNomShallow.posnomS_*` reduces positive nominals (for KM's shallow normal
form) to one obligation on the model built from a closed state: every element
whose label contains a nominal name `nom o` has the **concept names** of `o`
(`AUniform`).  This module discharges that obligation for the forest of
`Forest.lean` / `Ground.lean` and composes it with the merging lemma.

How the engine meets the obligation (engine.rs, docs/NOMINALS-CB.md): a
successor context that derives `x ≈ o` (DL8) sends it back by Pred as
`f(x) ≈ o`; the predecessor's Eq rule rewrites `f(x)` to `o`, so the
successor's atoms `B(f(x))` become ground atoms `B(o)`, which r-Succ pushes
into the ground context as hypotheses and whose consequences r-Pred and Join
return.  Read back in the Lean clause language (no individual terms in
ordinary contexts), the effect on the forest is: **whenever the local model
of a node makes `nom o(f_i(x))` true, its values of `B(f_i(x))` are the ground
context's values of `B(o)`** (`SyncOK.ctx`); likewise at the roots
(`SyncOK.root`, `SyncOK.rootSucc`).  In the forest a child's names are the
parent's view of `f_i(x)` (interface atoms), so these conditions are exactly
name-uniformity of the forest model (`forest_aUni`).

* `forest_names`, `forest_aUni`: under `ForestOK` and `SyncOK`, every element
  of the forest in `nom o` has the names of the root `o`.
* `sync_ctx_of_clauses`: a syntactic sufficient condition for `SyncOK.ctx`:
  every context holds the "sync clauses" `nom o(f_i) → B(f_i)` (when `o` is in
  `B` in the ground model) and `nom o(f_i) ∧ B(f_i) → ⊥` (when it is not).
  These are the images, in the Lean language, of the clauses the engine
  derives after rewriting `f(x)` to `o` (Join with the ground context's
  facts).  They are sound only under the nominal semantics, which is why they
  are a hypothesis on the state and not part of the DL8-free clause set.
* `ground_complete_uni`: a closed ground state without the empty clause
  whose candidate models satisfy `SyncOK` has a **name-uniform** model of the
  DL8-free clauses and the facts.
* `posnom_ground_consistent_iff`: for shallow axioms and `UpC` class
  assertions, the source with positive nominals (no negative role assertions)
  is consistent iff the ground context does not hold the empty clause.
* `entailsN_iff_fresh`: subsumption with nominals is inconsistency of the
  source extended by `(A ⊓ ¬B)(q)` for a fresh individual `q`; with
  `posnom_ground_consistent_iff` this is an exact readout of `A ⊑ B` from a
  ground run (the Lean route; KM itself uses a query context, see
  section 4.27 of docs/CB-ALGORITHM-PROOF.md).
-/

namespace ContextCalculus.CBAlg.PosNomForest

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange Ground

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- Clause-level name-uniformity: the elements of each nominal name agree on
every concept name. -/
def AUniC {D : Type} (nom : Ind → Con) (S : List Ind) (I : Interp F Con Rol D) : Prop :=
  ∀ o ∈ S, ∀ d e, I.conc (nom o) d → I.conc (nom o) e → ∀ B, I.conc B d ↔ I.conc B e

/-- The candidate models agree with the root `o` wherever they place an
element in `nom o`: at the roots, at the roots' successors, and at the
successors of ordinary nodes. -/
structure SyncOK (st : CState F Con Rol Ctx) (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    (J0 : Ind → LA F Con Rol → Prop) (T : Ctx → Prop) (nom : Ind → Con) (S : List Ind) :
    Prop where
  root : ∀ o ∈ S, ∀ o', J0 o' (.cx (nom o)) → ∀ B, J0 o' (.cx B) ↔ J0 o (.cx B)
  rootSucc : ∀ o ∈ S, ∀ o' i, J0 o' (.cn (nom o) (.f i)) →
    ∀ B, J0 o' (.cn B (.f i)) ↔ J0 o (.cx B)
  ctx : ∀ o ∈ S, ∀ u, T u → ∀ J, Good (st := st) (ord := ord) u J → ∀ i,
    J (.cn (nom o) (.f i)) → ∀ B, J (.cn B (.f i)) ↔ J0 o (.cx B)

section Forest

variable {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
  {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} {rk : Ctx → LA F Con Rol → ℕ}
  {s0 : Ind → F → Option Ctx} {J0 : Ind → LA F Con Rol → Prop}
  {RI : Rol → Ind → Ind → Prop} {T : Ctx → Prop} {nom : Ind → Con} {S : List Ind}

/-- Every element of the forest in `nom o` has the names of `o`. -/
theorem forest_names (hok : ForestOK O st ord rk s0 J0 RI T) (hs : SyncOK st ord J0 T nom S)
    {o : Ind} (ho : o ∈ S) (d : DomF st rk s0 J0)
    (hd : (forest st rk s0 J0 RI).conc (nom o) d) (B : Con) :
    (forest st rk s0 J0 RI).conc B d ↔ J0 o (.cx B) := by
  classical
  obtain ⟨⟨o', w⟩, hal⟩ := d
  obtain ⟨u, J, hnode⟩ := aliveF_iff.1 hal
  change JofF st rk s0 J0 (o', w) (.cx (nom o)) at hd
  change JofF st rk s0 J0 (o', w) (.cx B) ↔ _
  rw [JofF_iff (p := (o', w)) hnode] at hd ⊢
  cases w with
  | nil =>
    rw [nodeF_nil] at hnode
    simp only [Option.some.injEq, Prod.mk.injEq] at hnode
    obtain ⟨-, rfl⟩ := hnode
    exact hs.root o ho o' hd B
  | cons i w =>
    obtain ⟨u0, Jp, v, hw, -, -, -, -⟩ := nodeF_cons_eq hnode
    have hc : ∀ C : Con, J (.cx C) ↔ Jp (.cn C (.f i)) :=
      fun C => childF_iff hw hnode (a := .cx C) rfl
    rw [hc] at hd ⊢
    cases u0 with
    | none =>
      obtain ⟨-, rfl⟩ := nodeF_none_iff hw
      exact hs.rootSucc o ho o' i hd B
    | some v' =>
      obtain ⟨hT, hgood⟩ := (nodeF_good hok o' w (some v') Jp hw).2 v' rfl
      exact hs.ctx o ho v' hT Jp hgood i hd B

/-- **The forest model is name-uniform.** -/
theorem forest_aUni (hok : ForestOK O st ord rk s0 J0 RI T) (hs : SyncOK st ord J0 T nom S) :
    AUniC nom S (forest st rk s0 J0 RI) := by
  intro o ho d e hd he B
  rw [forest_names hok hs ho d hd B, forest_names hok hs ho e he B]

end Forest

/-! ## A syntactic sufficient condition for the ordinary contexts -/

/-- The sync clauses of context `u` for the root model `J0`. -/
def SyncCl (st : CState F Con Rol Ctx) (J0 : Ind → LA F Con Rol → Prop) (nom : Ind → Con)
    (S : List Ind) (u : Ctx) : Prop :=
  ∀ o ∈ S, ∀ i (B : Con),
    (J0 o (.cx B) → Subsumed ⟨{.cn (nom o) (.f i)}, {.cn B (.f i)}⟩ (st.S u)) ∧
    (¬ J0 o (.cx B) → Subsumed ⟨{.cn (nom o) (.f i), .cn B (.f i)}, ∅⟩ (st.S u))

theorem sat_of_subsumed {c : PClause (LA F Con Rol)} {Sc : Finset (PClause (LA F Con Rol))}
    {J : LA F Con Rol → Prop} (hJ : ∀ d ∈ Sc, d.sat J) (h : Subsumed c Sc) : c.sat J := by
  obtain ⟨d, hd, hn, hp⟩ := h
  intro hb
  obtain ⟨x, hx, hJx⟩ := hJ d hd (fun b hb' => hb b (hn hb'))
  exact ⟨x, hp hx, hJx⟩

/-- Sync clauses in every context give `SyncOK.ctx`. -/
theorem sync_ctx_of_clauses {st : CState F Con Rol Ctx}
    {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} {J0 : Ind → LA F Con Rol → Prop}
    {T : Ctx → Prop} {nom : Ind → Con} {S : List Ind} (hcl : ∀ u, T u → SyncCl st J0 nom S u) :
    ∀ o ∈ S, ∀ u, T u → ∀ J, Good (st := st) (ord := ord) u J → ∀ i,
      J (.cn (nom o) (.f i)) → ∀ B, J (.cn B (.f i)) ↔ J0 o (.cx B) := by
  classical
  intro o ho u hT J hgood i hn B
  constructor
  · intro hB
    by_contra hno
    have := sat_of_subsumed hgood.1 ((hcl u hT o ho i B).2 hno)
    obtain ⟨x, hx, -⟩ := this (by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hn
      · exact hB)
    simp at hx
  · intro hB
    obtain ⟨x, hx, hJx⟩ := sat_of_subsumed hgood.1 ((hcl u hT o ho i B).1 hB) (by
      intro b hb
      simp only [Finset.mem_singleton] at hb
      subst hb; exact hn)
    simp only [Finset.mem_singleton] at hx
    subst hx; exact hJx

/-! ## The ground context -/

section Ground

variable [DecidableEq Ind] {O : List (OClause F Con Rol)} {A : List (GA F Con Rol Ind)}
  {st : CState F Con Rol Ctx} {ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop}
  {rk : Ctx → LA F Con Rol → ℕ} {g : GState F Con Rol Ind Ctx}
  {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop} {rkG : GA F Con Rol Ind → ℕ}
  {nom : Ind → Con} {S : List Ind}

/-- **Completeness with name-uniformity.**  A closed ground state without
the empty clause, whose candidate models are synchronised on the nominals,
has a name-uniform model of the clauses and the facts. -/
theorem ground_complete_uni (hcl : ClosedGr O A st ordC g ordG) (hsh : ShapeGr g ordG rkG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hg : ∀ oc ∈ O, oc.Guarded) (hA : ∀ a ∈ A, IndAtom a)
    (hs : SyncOK st ordC (viewG (Jr g rkG)) T nom S) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A ∧ AUniC nom S I := by
  classical
  have hok := forestOK_of hcl hsh hclo hT tgt0
  refine ⟨_, forest st rk g.succ (viewG (Jr g rkG)) (riG (Jr g rkG)),
    rootF st rk g.succ (viewG (Jr g rkG)), ⟨forest_model hok hg ?_, ?_⟩, forest_aUni hok hs⟩
  · intro o oc hoc σ hbody
    obtain ⟨x, hx, hJx⟩ := jr_inst hcl hsh o oc hoc (gsub o σ) (by
      intro x hx
      simp only [instBodyG, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact (rval_viewG _ o σ a).1 (hbody a ha))
    simp only [instHeadG, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, (rval_viewG _ o σ a).2 hJx⟩
  · intro a ha
    have hJ := jr_unit hsh (hcl.abox a ha)
    have hI := hA a ha
    rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
    · rcases t with o | ⟨k, o⟩
      · exact (forest_conc_root o B).2 hJ
      · exact hI.elim
    · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
      · exact (forest_role_root R o o').2 hJ
      · exact hI.elim
      · exact hI.elim
      · exact hI.elim

end Ground

/-! ## The source with positive nominals -/

section Source

open Front FrontABox NomNeg PosNomMerge PosNomShallow

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
  {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {Ab : ABox CN RN Ind} {nom : Ind → CN} {S : List Ind}

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)
local notation "GAt" => GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind
local notation "LAt" => LA (FSym CN RN) (CSym CN RN) (RSym RN)

/-- A name-uniform model of KM's clauses without DL8 and its facts (DL7
included) is a name-uniform model of the source without DL8. -/
theorem model8A_of_clauses (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    {D : Type} {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelA J ind (trT intro O rs Ab) (trAN nom S Ab))
    (hu : AUniC (fun o => (Sum.inl (nom o) : CSym CN RN)) S J) :
    Model8 nom S (red J) ind O Ab [] ∧ AUniform nom S (red J) := by
  have hJ0 : ModelA J ind (trT intro O rs Ab) (trA Ab) :=
    ⟨hJ.1, fun a h => hJ.2 a (List.mem_append_left _ h)⟩
  refine ⟨⟨red_modelA hcov hneg hab hJ0, fun o ho =>
    hJ.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨o, ho, rfl⟩)), fun p hp => by simp at hp⟩,
    fun o ho d e hd he A' => hu o ho d e hd he (.inl A')⟩

/-- A model of the source with its nominals is a model of the clauses. -/
theorem clauses_of_N {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : DModelN nom S I ind O Ab []) :
    ModelA (sk I) ind (trT intro O rs Ab) (trAN nom S Ab) := by
  have h0 := sk_modelA (intro := intro) (rs := rs) hI.1
  refine ⟨h0.1, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with h | h
  · exact h0.2 a h
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    exact (hI.2.1 o ho (ind o)).2 rfl

/-- A ground clause holds in the Skolem expansion of every model of the
source with its nominals.  This is weaker than `ValidG` for the DL8-free
clauses (`validN_of_validG`): it admits the clauses the engine derives with
the nominal semantics (Eq on `f(x) ≈ o`, r-Succ hypotheses, r-Pred, Join). -/
def ValidN (nom : Ind → CN) (S : List Ind) (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind)
    (c : GC (FSym CN RN) (CSym CN RN) (RSym RN) Ind) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelN nom S I ind O Ab [] →
    c.sat (holdsG (sk I) ind)

theorem validN_of_validG {c : GC (FSym CN RN) (CSym CN RN) (RSym RN) Ind}
    (h : ValidG (trT intro O rs Ab) (trAN nom S Ab) c) : ValidN nom S O Ab c :=
  fun D I ind hI => h D (sk I) ind (clauses_of_N (intro := intro) (rs := rs) hI)

/-- **Positive nominals, consistency, from a ground run.**  For shallow
axioms and `UpC` class assertions, the source with nominals of any polarity
is consistent iff the closed ground context does not hold the empty clause,
provided the candidate models are synchronised on the nominals (`SyncOK`). -/
theorem posnom_ground_consistent_iff {Ctx : Type} (hcov : Covers O rs)
    (hneg : NegCover intro O) (hab : ABoxOK rs Ab) (hsh : ∀ ax ∈ O, ShallowAx ax)
    (hup : ∀ p ∈ Ab.cas, UpC p.1)
    {st : CState (FSym CN RN) (CSym CN RN) (RSym RN) Ctx} {ordC : Ctx → LAt → LAt → Prop}
    {rk : Ctx → LAt → ℕ} {g : GState (FSym CN RN) (CSym CN RN) (RSym RN) Ind Ctx}
    {ordG : GAt → GAt → Prop} {rkG : GAt → ℕ}
    (hcl : ClosedGr (trT intro O rs Ab) (trAN nom S Ab) st ordC g ordG)
    (hclo : ClosedG (trT intro O rs Ab) st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidN nom S O Ab c)
    (hs : SyncOK st ordC (viewG (Jr g rkG)) T (fun o => (Sum.inl (nom o) : CSym CN RN)) S) :
    DConsistentN nom S O Ab [] ↔ PClause.bot ∉ g.S := by
  constructor
  · rintro ⟨D, I, ind, hI⟩ hbot
    exact PClause.not_sat_bot _ (hval _ hbot D I ind hI)
  · intro hnb
    obtain ⟨D, J, ind, hM, hu⟩ := ground_complete_uni hcl ⟨hbody, hnb, hirr, hinj, hord⟩ hclo hT
      tgt0 (trT_guarded O rs Ab) (trAN_ind Ab) hs
    obtain ⟨h8, hu8⟩ := model8A_of_clauses hcov hneg hab hM hu
    exact (posnomS_consistent_iff hsh hup (by simp)).2 ⟨D, red J, ind, h8, hu8⟩

/-! ### Subsumption through a fresh individual -/

/-- The ABox with `(A ⊓ ¬B)(q)` added. -/
def addQ (Ab : ABox CN RN Ind) (q : Ind) (A B : CN) : ABox CN RN Ind :=
  ⟨(.and (.atom A) (.not (.atom B)), q) :: Ab.cas, Ab.ras⟩

/-- `q` occurs nowhere in the source. -/
def Fresh (S : List Ind) (Ab : ABox CN RN Ind) (q : Ind) : Prop :=
  q ∉ S ∧ (∀ p ∈ Ab.cas, p.2 ≠ q) ∧ ∀ p ∈ Ab.ras, p.2.1 ≠ q ∧ p.2.2 ≠ q

/-- **Subsumption is inconsistency with a fresh witness.** -/
theorem entailsN_iff_fresh {q : Ind} (hq : Fresh S Ab q) (A B : CN) :
    DEntailsN nom S O Ab [] A B ↔ ¬ DConsistentN nom S O (addQ Ab q A B) [] := by
  classical
  constructor
  · rintro h ⟨D, I, ind, ⟨⟨hm, hcas, hras⟩, hN, -⟩⟩
    have hq' := hcas _ (List.mem_cons_self ..)
    exact hq'.2 (h D I ind ⟨⟨hm, fun p hp => hcas p (List.mem_cons_of_mem _ hp), hras⟩, hN,
      fun p hp => by simp at hp⟩ _ hq'.1)
  · intro h
    by_contra hne
    simp only [DEntailsN, not_forall] at hne
    obtain ⟨D, I, ind, ⟨⟨hm, hcas, hras⟩, hN, -⟩, d, hA, hB⟩ := hne
    refine h ⟨D, I, Function.update ind q d, ⟨⟨hm, fun p hp => ?_, fun p hp => ?_⟩,
      fun o ho e => ?_, fun p hp => by simp at hp⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp only [Function.update_self]; exact ⟨hA, hB⟩
      · rw [Function.update_of_ne (hq.2.1 p hp)]; exact hcas p hp
    · rw [Function.update_of_ne (hq.2.2 p hp).1, Function.update_of_ne (hq.2.2 p hp).2]
      exact hras p hp
    · rw [Function.update_of_ne (fun h : o = q => hq.1 (h ▸ ho))]; exact hN o ho e

theorem upC_addQ (hup : ∀ p ∈ Ab.cas, UpC p.1) (q : Ind) (A B : CN) :
    ∀ p ∈ (addQ Ab q A B).cas, UpC p.1 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨trivial, trivial⟩
  · exact hup p hp

theorem aboxOK_addQ (hab : ABoxOK rs Ab) (q : Ind) (A B : CN) : ABoxOK rs (addQ Ab q A B) := by
  refine ⟨fun p hp => ?_, hab.2⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨trivial, trivial⟩
  · exact hab.1 p hp

/-- **Positive nominals, subsumption, from a ground run** on the source
extended by a fresh witness `(A ⊓ ¬B)(q)`. -/
theorem posnom_ground_entails_iff {Ctx : Type} (hcov : Covers O rs)
    (hneg : NegCover intro O) (hab : ABoxOK rs Ab) (hsh : ∀ ax ∈ O, ShallowAx ax)
    (hup : ∀ p ∈ Ab.cas, UpC p.1) {q : Ind} (hq : Fresh S Ab q) (A B : CN)
    {st : CState (FSym CN RN) (CSym CN RN) (RSym RN) Ctx} {ordC : Ctx → LAt → LAt → Prop}
    {rk : Ctx → LAt → ℕ} {g : GState (FSym CN RN) (CSym CN RN) (RSym RN) Ind Ctx}
    {ordG : GAt → GAt → Prop} {rkG : GAt → ℕ}
    (hcl : ClosedGr (trT intro O rs (addQ Ab q A B)) (trAN nom S (addQ Ab q A B)) st ordC g ordG)
    (hclo : ClosedG (trT intro O rs (addQ Ab q A B)) st ordC) {T : Ctx → Prop}
    (hT : ShapeT st ordC rk T) (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidN nom S O (addQ Ab q A B) c)
    (hs : SyncOK st ordC (viewG (Jr g rkG)) T (fun o => (Sum.inl (nom o) : CSym CN RN)) S) :
    DEntailsN nom S O Ab [] A B ↔ PClause.bot ∈ g.S := by
  rw [entailsN_iff_fresh hq, posnom_ground_consistent_iff hcov hneg (aboxOK_addQ hab q A B) hsh
    (upC_addQ hup q A B) hcl hclo hT tgt0 hbody hirr hinj hord hval hs, not_not]

end Source

end ContextCalculus.CBAlg.PosNomForest
