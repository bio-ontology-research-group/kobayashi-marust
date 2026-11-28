import ContextCalculus.CBAlg.FrontQEnd

/-!
# The engine's literal order with equality, and the readout of every `B` from one run

`engLt` is the strict part of calc.rs `lteq` (since 171324c2, default mode:
same-term concepts incomparable in every context, no nominals) on the
literals of a context clause with equality, with every atom over the
predecessor variable `y` a predecessor trigger (the bottom of the order):

* term-major on the larger term (`lvl`);
* for one larger term `s`: equations by their smaller side, then
  inequations by their smaller side, then the predicate atoms over `s`;
* predicate atoms over one term: concepts mutually incomparable, below the
  role atoms, role atoms by the key (source, target, iri id);
* atoms over `y` mutually incomparable.

(On literals of the shapes that occur, equations with a Skolem term as
larger side, this is `lteq`'s strict part; calc.rs compares an equation
with a role atom `R(x,y)` by the atom's larger term `x`, which differs only
for an equation with larger side `x`, which never occurs.)

`EMx` and `EMxl` are the engine's maximality of a head atom and of a
literal in this order.  For every concept `B`, `rlr B` is a literal rank
that extends `engLt` (`rlr_ext`), meets the order conditions of the
completeness proof (`rlr_ordOK`) and puts `B(x)` below every other concept
atom over `x` (`rlr_least`).  So every run whose premises include those
maximal for the engine is closed for every `rlr B` at once
(`rlr_compat`), and the answers of one run are exact for all `B`
simultaneously (`kmE_entails_iff_eng`).

`rustSetupE` is the run with the engine's order and the central strategy;
`rustSetupE_wf` proves it meets the procedure's conditions for every
guarded ontology and injective term ids.  `km_q_rust_entails_iff` (and the
unsatisfiability and consistency analogues): for every ALCHI ontology with
cardinality axioms in KM's normal form, one saturation of this run gives
exactly the DL answers for every pair `A`, `B`.
-/

namespace ContextCalculus.CBAlg.EqRust

open ContextCalculus.PropRes ContextCalculus.CBAlg.EqPred ContextCalculus.CBAlg.EqGlobal
  ContextCalculus.CBAlg.EqProc

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

section Order

variable (fr : F → ℕ) (rid : Rol → ℕ)

/-- The larger term of an atom. -/
def lvl : GA F Con Rol → ℕ
  | .e s _ => trk fr s
  | .p _ u => trk fr u

/-- calc.rs role key (source, target, iri) of a role atom over `u`
(`.o R` over `u` is `R(x,u)`, `.i R` over `u` is `R(u,x)`). -/
def rkey : PS Con Rol → EqGlobal.LT F → ℕ × ℕ × ℕ
  | .o R, u => (1, trk fr u, rid R)
  | .i R, u => (trk fr u, 1, rid R)
  | .c _, _ => (0, 0, 0)

def lex3 (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- Predicate atoms over one term. -/
def ppLt : PS Con Rol → PS Con Rol → EqGlobal.LT F → Prop
  | .c _, .c _, _ => False
  | .c _, _, _ => True
  | _, .c _, _ => False
  | q, q', u => lex3 (rkey fr rid q u) (rkey fr rid q' u)

/-- Literals with the same larger term. -/
def sameLt : Bool × GA F Con Rol → Bool × GA F Con Rol → Prop
  | (b, .e _ t), (b', .e _ t') => (b = b' ∧ trk fr t < trk fr t') ∨ (b = true ∧ b' = false)
  | (_, .e _ _), (_, .p _ _) => True
  | (_, .p _ _), (_, .e _ _) => False
  | (_, .p q u), (_, .p q' _) => u ≠ some .y ∧ ppLt fr rid q q' u

/-- The engine's strict literal order (calc.rs `lteq`). -/
def engLt (l l' : Bool × GA F Con Rol) : Prop :=
  lvl fr l.2 < lvl fr l'.2 ∨ (lvl fr l.2 = lvl fr l'.2 ∧ sameLt fr rid l l')

/-- The engine's maximality of a head atom (Hyper, Succ and Pred premises):
no other head atom and no head inequation lies above it. -/
def EMx (c : GC F Con Rol) (a : GA F Con Rol) : Prop :=
  a ∈ c.pos ∧ (∀ b ∈ c.pos, ¬ engLt fr rid (true, a) (true, b)) ∧
    ∀ s t, MA.e s t ∈ c.neg → ¬ engLt fr rid (true, a) (false, .e s t)

/-- The engine's maximality of a literal (Eq and Factor premises): no head
literal (head atom or head inequation) lies above it. -/
def EMxl (c : GC F Con Rol) (l : Bool × GA F Con Rol) : Prop :=
  l ∈ mlits c ∧ ∀ l' ∈ mlits c, (l'.1 = true ∨ ∃ s t, l'.2 = .e s t) → ¬ engLt fr rid l l'

end Order

/-! ## A rank extending the engine's order with `B(x)` least -/

section Rank

variable [Fintype F] [Fintype Con] [Fintype Rol] (fr : F → ℕ) (rid : Rol → ℕ)

/-- A bound on the term ranks. -/
def tM : ℕ := Finset.univ.sup (trk fr) + 1

/-- A bound on the iri ids. -/
def rB : ℕ := Finset.univ.sup rid + 1

theorem trk_lt_tM (t : EqGlobal.LT F) : trk fr t < tM fr :=
  Nat.lt_succ_of_le (Finset.le_sup (f := trk fr) (Finset.mem_univ t))

theorem rid_lt_rB (R : Rol) : rid R < rB rid :=
  Nat.lt_succ_of_le (Finset.le_sup (f := rid) (Finset.mem_univ R))

/-- Slots of the predicate atoms over one term: `B` first, the other
concepts, then the roles in calc.rs key order. -/
noncomputable def slot (B : Option Con) : PS Con Rol → EqGlobal.LT F → ℕ
  | .c C, _ => if some C = B then 0 else 1 + (Fintype.equivFin Con C : ℕ)
  | .o R, u => Fintype.card Con + 1 + (if u = none then 2 * rid R else rid R)
  | .i R, u => Fintype.card Con + 1 + (if u = none then 2 * rid R + 1 else rB rid + rid R)

/-- The width of one term's block. -/
def tW (C : Type) [Fintype C] : ℕ := 2 * tM fr + (Fintype.card C + 1 + 2 * rB rid)

/-- Position of a literal inside the block of its larger term. -/
noncomputable def rem (B : Option Con) : Bool × GA F Con Rol → ℕ
  | (b, .e _ t) => (if b then 0 else tM fr) + trk fr t
  | (_, .p q u) => 2 * tM fr + slot rid B q u

/-- The rank: term-major, then the position in the block. -/
noncomputable def rlr (B : Option Con) (l : Bool × GA F Con Rol) : ℕ :=
  tW fr rid Con * lvl fr l.2 + rem fr rid B l

theorem slot_lt (B : Option Con) (q : PS Con Rol) (u : EqGlobal.LT F) :
    slot rid B q u < Fintype.card Con + 1 + 2 * rB rid := by
  cases q with
  | c C =>
    have := (Fintype.equivFin Con C).isLt
    simp only [slot]; split_ifs <;> omega
  | o R =>
    have := rid_lt_rB rid R
    simp only [slot]; split_ifs <;> omega
  | i R =>
    have := rid_lt_rB rid R
    simp only [slot]; split_ifs <;> omega

theorem rem_lt (B : Option Con) (l : Bool × GA F Con Rol) : rem fr rid B l < tW fr rid Con := by
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩
  · have := trk_lt_tM fr t
    simp only [rem, tW]; split_ifs <;> omega
  · have := slot_lt rid B q u
    simp only [rem, tW]; omega

theorem lexW {W a a' r r' : ℕ} (hr : r < W) (h : a < a') : W * a + r < W * a' + r' := by
  have h1 : W * (a + 1) ≤ W * a' := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  have h2 : W * (a + 1) = W * a + W := Nat.mul_succ W a
  omega

theorem lexW_iff {W a a' r r' : ℕ} (hr : r < W) (hr' : r' < W) :
    W * a + r < W * a' + r' ↔ a < a' ∨ (a = a' ∧ r < r') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exact absurd (lexW (r' := r) hr' h1) (by omega)
  · rintro (h | ⟨rfl, h⟩)
    · exact lexW hr h
    · omega

theorem lexW_inj {W a a' r r' : ℕ} (hr : r < W) (hr' : r' < W) (h : W * a + r = W * a' + r') :
    a = a' ∧ r = r' := by
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact absurd (lexW (r' := r') hr h1) (by omega)
  · exact ⟨rfl, by omega⟩
  · exact absurd (lexW (r' := r) hr' h1) (by omega)

variable {fr rid}

theorem trk_one {u : EqGlobal.LT F} : trk fr u = 1 ↔ u = none := by
  rcases u with _ | _ | i <;> simp [trk]

theorem trk_pos {u : EqGlobal.LT F} (h : u ≠ some NT.y) : 1 ≤ trk fr u := by
  rcases u with _ | _ | i
  · simp [trk]
  · exact absurd rfl h
  · simp [trk]

theorem slot_inj (hrid : Function.Injective rid) (B : Option Con) {q q' : PS Con Rol} {u : EqGlobal.LT F}
    (h : slot rid B q u = slot rid B q' u) : q = q' := by
  have hc := fun C => (Fintype.equivFin Con C).isLt
  cases q with
  | c C =>
    cases q' with
    | c C' =>
      simp only [slot] at h
      split_ifs at h with h1 h2 h2
      · rw [← h2] at h1; exact congrArg _ (Option.some.inj h1)
      · omega
      · omega
      · exact congrArg _ ((Fintype.equivFin Con).injective (Fin.ext (by omega)))
    | o R => have := hc C; simp only [slot] at h; split_ifs at h <;> omega
    | i R => have := hc C; simp only [slot] at h; split_ifs at h <;> omega
  | o R =>
    cases q' with
    | c C => have := hc C; simp only [slot] at h; split_ifs at h <;> omega
    | o R' =>
      simp only [slot] at h; split_ifs at h <;> exact congrArg _ (hrid (by omega))
    | i R' =>
      have := rid_lt_rB rid R; simp only [slot] at h; split_ifs at h <;> omega
  | i R =>
    cases q' with
    | c C => have := hc C; simp only [slot] at h; split_ifs at h <;> omega
    | o R' =>
      have := rid_lt_rB rid R'; simp only [slot] at h; split_ifs at h <;> omega
    | i R' =>
      simp only [slot] at h; split_ifs at h <;> exact congrArg _ (hrid (by omega))

theorem rlr_def (B : Option Con) (l : Bool × GA F Con Rol) :
    rlr fr rid B l = tW fr rid Con * lvl fr l.2 + rem fr rid B l := rfl

/-- **The rank extends the engine's order.** -/
theorem rlr_ext (hfr : Function.Injective fr) (B : Option Con) {l l' : Bool × GA F Con Rol}
    (h : engLt fr rid l l') : rlr fr rid B l < rlr fr rid B l' := by
  rw [rlr_def, rlr_def, lexW_iff (rem_lt fr rid B l) (rem_lt fr rid B l')]
  rcases h with h | ⟨hl, h⟩
  · exact Or.inl h
  refine Or.inr ⟨hl, ?_⟩
  rcases l with ⟨b, ⟨s, t⟩ | ⟨q, u⟩⟩ <;> rcases l' with ⟨b', ⟨s', t'⟩ | ⟨q', u'⟩⟩
  · have := trk_lt_tM fr t; have := trk_lt_tM fr t'
    simp only [sameLt] at h
    simp only [rem]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · split_ifs <;> omega
    · simp only [if_true, Bool.false_eq_true, if_false]; omega
  · have := trk_lt_tM fr t
    simp only [rem]; split_ifs <;> omega
  · simp [sameLt] at h
  · have huu : u = u' := trk_inj hfr (by simpa [lvl] using hl)
    subst huu
    obtain ⟨hy, h⟩ := h
    simp only [rem]
    suffices slot rid B q u < slot rid B q' u by omega
    have hc := fun C => (Fintype.equivFin Con C).isLt
    have h1 := trk_pos (fr := fr) hy
    cases q with
    | c C =>
      cases q' with
      | c C' => exact absurd h (by simp [ppLt])
      | o R => have := hc C; simp only [slot]; split_ifs <;> omega
      | i R => have := hc C; simp only [slot]; split_ifs <;> omega
    | o R =>
      cases q' with
      | c C => exact absurd h (by simp [ppLt])
      | o R' =>
        simp only [ppLt, lex3, rkey] at h
        simp only [slot]; split_ifs <;> omega
      | i R' =>
        simp only [ppLt, lex3, rkey] at h
        have := rid_lt_rB rid R
        by_cases hu : u = none
        · subst hu; simp only [trk] at h; simp only [slot, if_true]; omega
        · have : trk fr u ≠ 1 := fun e => hu (trk_one.1 e)
          simp only [slot, if_neg hu]; omega
    | i R =>
      cases q' with
      | c C => exact absurd h (by simp [ppLt])
      | o R' =>
        simp only [ppLt, lex3, rkey] at h
        by_cases hu : u = none
        · subst hu; simp only [trk] at h; simp only [slot, if_true]; omega
        · have : trk fr u ≠ 1 := fun e => hu (trk_one.1 e)
          exfalso; omega
      | i R' =>
        simp only [ppLt, lex3, rkey] at h
        simp only [slot]; split_ifs <;> omega

theorem engLt_irrefl (hfr : Function.Injective fr) (l : Bool × GA F Con Rol) :
    ¬ engLt fr rid l l := fun h => lt_irrefl _ (rlr_ext (rid := rid) hfr none h)

/-- **The rank meets the order conditions of the completeness proof.** -/
theorem rlr_ordOK (hfr : Function.Injective fr) (hrid : Function.Injective rid) (B : Option Con) :
    OrdOK (trk fr) (rlr fr rid B) := by
  have hW := fun l => rem_lt (F := F) (Con := Con) fr rid B l
  refine ⟨⟨trk_inj hfr, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, s, t⟩ ⟨b', s', t'⟩ h
    simp only [flr, rlr_def] at h
    obtain ⟨h1, h2⟩ := lexW_inj (hW _) (hW _) h
    simp only [lvl] at h1
    have hs := trk_inj hfr h1
    have := trk_lt_tM fr t; have := trk_lt_tM fr t'
    simp only [rem] at h2
    have hb : b = b' := by cases b <;> cases b' <;> simp at h2 ⊢ <;> omega
    subst hb hs
    have ht : trk fr t = trk fr t' := by cases b <;> simp at h2 <;> omega
    rw [trk_inj hfr ht]
  · rintro σ τ ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [flr, rlr_def]
    exact lexW (hW _) (by simpa [lvl] using h)
  · intro s t u
    simp only [flr, rlr_def, lvl]
    rw [lexW_iff (hW _) (hW _)]
    have := trk_lt_tM fr t
    exact Or.inr ⟨rfl, by simp [rem]; omega⟩
  · intro b b' q q' u u' h
    simp only [rlr_def] at h
    obtain ⟨h1, h2⟩ := lexW_inj (hW _) (hW _) h
    simp only [lvl] at h1
    have hu := trk_inj hfr h1
    subst hu
    simp only [rem] at h2
    exact ⟨slot_inj hrid B (u := u) (by omega), rfl⟩
  · intro b b' a c q u h
    simp only [rlr_def, lvl]
    rw [lexW_iff (hW _) (hW _)]
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · have := trk_lt_tM fr c
      exact Or.inr ⟨h, by simp only [rem]; split_ifs <;> omega⟩
  · intro b b' a c q u h
    simp only [rlr_def, lvl]
    exact lexW (hW _) h
  · intro b b' q q' u u' h
    simp only [rlr_def, lvl]
    exact lexW (hW _) h

/-- **`B(x)` is least among the concept atoms over `x`.** -/
theorem rlr_least (B : Con) (C : Con) (hC : C ≠ B) (b b' : Bool) :
    rlr fr rid (some B) (b, .p (.c B) none) < rlr fr rid (some B) (b', .p (.c C) none) := by
  simp only [rlr_def, lvl, rem, slot, Option.some.injEq, if_neg hC, ↓reduceIte]
  omega

/-- **Every run whose maximality contains the engine's is closed for every
`rlr B`.** -/
theorem rlr_compat {Ctx : Type} (hfr : Function.Injective fr) {P : SetupE F Con Rol Ctx}
    (hmx : ∀ v c a, EMx fr rid c a → P.mx v c a)
    (hmxl : ∀ v c l, EMxl fr rid c l → P.mxl v c l) (B : Option Con) :
    Compat P (fun _ => rlr fr rid B) := by
  refine ⟨fun v c a h => hmx v c a ⟨h.1, fun b hb hlt => ?_, fun s t hst hlt => ?_⟩,
    fun v c l h => hmxl v c l ⟨h.1, fun l' hl' _ hlt => ?_⟩⟩
  · by_cases hba : b = a
    · subst hba; exact engLt_irrefl hfr _ hlt
    · exact absurd (h.2.1 b hb hba) (not_lt.2 (le_of_lt (rlr_ext hfr B hlt)))
  · exact absurd (h.2.2 s t hst) (not_lt.2 (le_of_lt (rlr_ext hfr B hlt)))
  · exact absurd (h.2 l' hl') (not_le.2 (rlr_ext hfr B hlt))

end Rank

/-! ## One run, every `B` -/

section Readout

variable [Fintype F] [Fintype Con] [Fintype Rol] {Ctx : Type} [Fintype Ctx]
variable {P : SetupE F Con Rol Ctx} {rid : Rol → ℕ}

/-- **Subsumption for every `B` from one run.** For a run whose premises
include those maximal in the engine's order (`EMx`, `EMxl`, with iri ids
`rid`), `A ⊑ B` iff the saturated query context of `A` holds the empty
clause or `→ B(x)`, for every `B` simultaneously. -/
theorem kmE_entails_iff_eng (hwf : P.WF) (hrid : Function.Injective rid)
    (hmx : ∀ v c a, EMx P.fr rid c a → P.mx v c a)
    (hmxl : ∀ v c l, EMxl P.fr rid c l → P.mxl v c l)
    (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q) {A : Con}
    (hcore : P.core q = {.p (.c A) none}) (B : Con) :
    EntailsE P.O A B ↔
      PClause.bot ∈ saturateE P q ∨ unitG (.p (.c B) none) ∈ saturateE P q :=
  kmE_entails_iff hwf (rlr_compat hwf.frInj hmx hmxl (some B))
    (fun _ => rlr_ordOK hwf.frInj hrid (some B)) hineq hq hcore
    (fun C hC => rlr_least B C hC true true)

theorem kmE_unsat_iff_eng (hwf : P.WF) (hrid : Function.Injective rid)
    (hmx : ∀ v c a, EMx P.fr rid c a → P.mx v c a)
    (hmxl : ∀ v c l, EMxl P.fr rid c l → P.mxl v c l)
    (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q) {A : Con}
    (hcore : P.core q = {.p (.c A) none}) :
    UnsatE P.O A ↔ PClause.bot ∈ saturateE P q :=
  kmE_unsat_iff hwf (rlr_compat hwf.frInj hmx hmxl none)
    (fun _ => rlr_ordOK hwf.frInj hrid none) hineq hq hcore

theorem kmE_consistent_iff_eng (hwf : P.WF) (hrid : Function.Injective rid)
    (hmx : ∀ v c a, EMx P.fr rid c a → P.mx v c a)
    (hmxl : ∀ v c l, EMxl P.fr rid c l → P.mxl v c l)
    (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q) (hcore : P.core q = ∅) :
    ConsistentE P.O ↔ PClause.bot ∉ saturateE P q :=
  kmE_consistent_iff hwf (rlr_compat hwf.frInj hmx hmxl none)
    (fun _ => rlr_ordOK hwf.frInj hrid none) hineq hq hcore

end Readout

/-! ## The Rust instance: the engine's order and the central strategy -/

section Rust

/-- Admissible core atoms: interface atoms other than `R(x,x)`. -/
def CoreOKE (a : GA F Con Rol) : Prop := IsI a ∧ ∀ q' t, a = .p q' t → ¬ SelfP q' t

/-- Successor keys: a core of admissible atoms and the conditional triggers. -/
def EKey (F Con Rol : Type) [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] :=
  {p : Finset (GA F Con Rol) × Finset (GA F Con Rol) // ∀ a ∈ p.1, CoreOKE a}

/-- Contexts: query contexts (`none` = `⊤`) and successor contexts. -/
abbrev ECtx (F Con Rol : Type) [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] :=
  Option Con ⊕ EKey F Con Rol

open Classical in
noncomputable instance [Fintype F] [Fintype Con] [Fintype Rol] : Fintype (EKey F Con Rol) := by
  unfold EKey; infer_instance

def eCore : ECtx F Con Rol → Finset (GA F Con Rol)
  | .inl (some A) => {.p (.c A) none}
  | .inl none => ∅
  | .inr k => k.1.1

open Classical in
/-- The central strategy (engine.rs, default): the successor's core is the
admissible fact triggers, its key extra the remaining triggers. -/
noncomputable def eStrat (_u : ECtx F Con Rol) (_i : F) (K T : Finset (GA F Con Rol)) :
    ECtx F Con Rol :=
  .inr ⟨(K.filter CoreOKE, T \ K), fun a ha => (Finset.mem_filter.1 ha).2⟩

open Classical in
/-- The run of the engine: its order (`EMx`, `EMxl`), the central strategy. -/
noncomputable def rustSetupE (O : List (OClauseE F Con Rol)) (fr : F → ℕ) (rid : Rol → ℕ) :
    SetupE F Con Rol (ECtx F Con Rol) :=
  ⟨O, fr, fun _ c a => EMx fr rid c a, fun _ c l => EMxl fr rid c l, eCore,
    fun v => v.isLeft = true, eStrat⟩

/-- **The Rust instance meets the procedure's conditions** for every guarded
ontology and injective term ids. -/
theorem rustSetupE_wf {O : List (OClauseE F Con Rol)} (hg : ∀ oc ∈ O, GuardedE oc)
    {fr : F → ℕ} (hfr : Function.Injective fr) (rid : Rol → ℕ) : (rustSetupE O fr rid).WF := by
  classical
  refine ⟨hg, hfr, fun _ _ _ h => h.1, fun _ _ _ h => h.1, fun v a ha => ?_, fun v hv a ha => ?_,
    fun u i K T a ha => ?_, fun u i K T => by simp [rustSetupE, eStrat]⟩
  · rcases v with (_ | A) | k
    · simp [rustSetupE, eCore] at ha
    · simp only [rustSetupE, eCore, Finset.mem_singleton] at ha; subst ha
      exact ⟨trivial, fun q' t h => by
        simp only [MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SelfP]⟩
    · exact k.2 a ha
  · rcases v with (_ | A) | k
    · simp [rustSetupE, eCore] at ha
    · simp only [rustSetupE, eCore, Finset.mem_singleton] at ha; subst ha; simp [MentionsY]
    · simp [rustSetupE] at hv
  · simp only [rustSetupE, eStrat, eCore] at ha
    exact (Finset.mem_filter.1 ha).1

theorem rustSetupE_mx {O : List (OClauseE F Con Rol)} {fr : F → ℕ} {rid : Rol → ℕ} :
    ∀ v c a, EMx (rustSetupE O fr rid).fr rid c a → (rustSetupE O fr rid).mx v c a :=
  fun _ _ _ h => h

theorem rustSetupE_mxl {O : List (OClauseE F Con Rol)} {fr : F → ℕ} {rid : Rol → ℕ} :
    ∀ v c l, EMxl (rustSetupE O fr rid).fr rid c l → (rustSetupE O fr rid).mxl v c l :=
  fun _ _ _ h => h

end Rust

/-! ## End to end: one run of the Rust instance, every pair `A`, `B` -/

section EndToEnd

open ContextCalculus.CBAlg Front FrontQ

attribute [local irreducible] saturateE runE

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Front.Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAx CN RN)}
variable {fr : QF intro O rs X → ℕ} {rid : QR intro O rs X → ℕ}

local notation "RP" => rustSetupE (kmClausesQ intro O rs X) fr rid

/-- **End to end, the Rust instance, subsumption for every pair.** For an
ontology of ALCHI axioms and cardinality axioms in KM's normal form, and any
injective term ids and iri ids, one saturation of the engine's run (its
literal order, the central strategy) gives `A ⊑ B` exactly, for all `A`, `B`. -/
theorem km_q_rust_entails_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    (PClause.bot ∈ saturateE RP (.inl (some (cname intro O rs X A))) ∨
      unitG (.p (.c (cname intro O rs X B)) none) ∈
        saturateE RP (.inl (some (cname intro O rs X A)))) ↔ QEntails O X A B :=
  km_q_entails_iff rfl (rustSetupE_wf kmClausesQ_guarded hfr rid)
    (rlr_compat hfr rustSetupE_mx rustSetupE_mxl (some (cname intro O rs X B)))
    (fun _ => rlr_ordOK hfr hrid _) hcov hneg (by rfl) A B (by rfl)
    (fun C hC => rlr_least _ C hC true true)

theorem km_q_rust_unsat_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O) (A : CN) :
    PClause.bot ∈ saturateE RP (.inl (some (cname intro O rs X A))) ↔ QUnsat O X A :=
  km_q_unsat_iff rfl (rustSetupE_wf kmClausesQ_guarded hfr rid)
    (rlr_compat hfr rustSetupE_mx rustSetupE_mxl none)
    (fun _ => rlr_ordOK hfr hrid _) hcov hneg (by rfl) A (by rfl)

theorem km_q_rust_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O) :
    PClause.bot ∉ saturateE RP (.inl none) ↔ QConsistent O X :=
  km_q_consistent_iff rfl (rustSetupE_wf kmClausesQ_guarded hfr rid)
    (rlr_compat hfr rustSetupE_mx rustSetupE_mxl none)
    (fun _ => rlr_ordOK hfr hrid _) hcov hneg (by rfl) (by rfl)

end EndToEnd

end ContextCalculus.CBAlg.EqRust
