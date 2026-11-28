import ContextCalculus.CBAlg.Procedure

/-!
# Soundness, completeness and classification exactness of the saturated state

For a query context `r` with core `{A(x)}` (engine.rs: a root context with
`query = A`), the engine publishes `A ⊑ ⊥` when `r` holds the empty clause and
`A ⊑ B` when `r` holds the unit `→ B(x)` (engine.rs `subsumptions`).  The
empty-core root context answers consistency (engine.rs `inconsistent`).

The theorems below state that these readouts are exact on the saturated state
of the procedure, for every ontology of guarded equality-free, nominal-free
clauses, every strategy meeting `Setup.WF`, and every family of per-context
orders that are strict partial orders keeping the interface atoms downward
closed; for the subsumption readout, `B(x)` must be minimal among the atoms
without `y` in the root's order (true for every concept in KM's default
incomparable regime, and for every named concept in the Sequoia regime, see
`RustOrder.lean`).
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol]

variable {P : Setup F Con Rol Ctx}

/-! ## Validity invariant -/

/-- Every clause is valid for the core of its context. -/
def ValidInv (P : Setup F Con Rol Ctx) (S : Ctx → Finset (PClause (LA F Con Rol))) : Prop :=
  ∀ v, ∀ c ∈ S v, Valid P.O (P.core v) c

theorem hyp_valid (O : List (OClause F Con Rol)) (K : Finset (LA F Con Rol)) (a : LA F Con Rol) :
    Valid O K (hyp a) := by
  intro D I _ p d _ h
  exact ⟨a, Finset.mem_singleton_self a, h a (Finset.mem_singleton_self a)⟩

theorem unit_valid (O : List (OClause F Con Rol)) {K : Finset (LA F Con Rol)} {a : LA F Con Rol}
    (ha : a ∈ K) : Valid O K (unitC a) := by
  intro D I _ p d hK _
  exact ⟨a, Finset.mem_singleton_self a, hK a ha⟩

theorem validInv_round (hwf : P.WF) {S : Ctx → Finset (PClause (LA F Con Rol))}
    (hS : ValidInv P S) : ValidInv P (round P S) := by
  classical
  intro v c hc
  rcases Finset.mem_union.1 hc with hc | hc
  · exact hS v c hc
  · rcases (Finset.mem_filter.1 hc).2 with ⟨b, hb, rfl⟩ | ⟨oc, hoc, σ, prem, hprem, rfl⟩ |
        ⟨u, c', -, i, b, -, -, -, rfl⟩ | ⟨-, u, c', -, B, -, i, -, rfl⟩ |
        ⟨i, w, -, c', hc', hneg, hpos, prem, hprem, rfl⟩
    · exact unit_valid _ hb
    · exact hyper_valid hoc σ prem (fun a ha => hS v _ (hprem a ha).1)
    · exact hyp_valid _ _ _
    · exact hyp_valid _ _ _
    · exact pred_valid i (hS w c' hc') hneg hpos (hwf.coreV w) prem
        (fun a ha => hS v _ (hprem a ha).1)

theorem validInv_run (hwf : P.WF) (n : ℕ) : ValidInv P (run P n) := by
  induction n with
  | zero => intro v c hc; simp [run] at hc
  | succ n ih => rw [run_succ]; exact validInv_round hwf ih

/-! ## Soundness of the readouts -/

variable [Fintype Ctx]

/-- **Soundness, unsatisfiability.** -/
theorem sound_unsat (hwf : P.WF) {r : Ctx} {A : Con} (hcore : P.core r = {.cx A})
    (hbot : PClause.bot ∈ saturate P r) : Unsat P.O A := by
  intro D I hm d hA
  have := validInv_run hwf _ r _ hbot D I hm d d (by
    rw [hcore]; intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hA)
  obtain ⟨x, hx, -⟩ := this (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

/-- **Soundness, subsumption.** -/
theorem sound_sub (hwf : P.WF) {r : Ctx} {A B : Con} (hcore : P.core r = {.cx A})
    (hunit : unitC (.cx B) ∈ saturate P r) : Entails P.O A B := by
  intro D I hm d hA
  have := validInv_run hwf _ r _ hunit D I hm d d (by
    rw [hcore]; intro a ha; rw [Finset.mem_singleton] at ha; subst ha; exact hA)
  obtain ⟨x, hx, hxt⟩ := this (fun b hb => by simp [unitC] at hb)
  simp only [unitC, Finset.mem_singleton] at hx
  subst hx
  exact hxt

/-- **Soundness, inconsistency.** -/
theorem sound_inconsistent (hwf : P.WF) {r : Ctx} (hcore : P.core r = ∅)
    (hbot : PClause.bot ∈ saturate P r) : ¬ Consistent P.O := by
  rintro ⟨D, I, ⟨d⟩, hm⟩
  have := validInv_run hwf _ r _ hbot D I hm d d (by rw [hcore]; simp)
  obtain ⟨x, hx, -⟩ := this (fun b hb => by simp [PClause.bot] at hb)
  simp [PClause.bot] at hx

/-! ## Completeness of the readouts -/

/-- Order conditions: each context order is a strict partial order in which
the interface atoms are downward closed. -/
structure OrdSpec (P : Setup F Con Rol Ctx) : Prop where
  irrefl : ∀ v a, ¬ P.ord v a a
  trans : ∀ v a b c, P.ord v a b → P.ord v b c → P.ord v a c
  down : ∀ v a b, P.ord v a b → b.isV = true → a.isV = true

open Classical in
/-- A rank for a successor context: extends the order, interface first. -/
noncomputable def rankV (ho : OrdSpec P) (v : Ctx) : LA F Con Rol → ℕ :=
  Classical.choose (exists_rank_extending_lower (P.ord v) (ho.irrefl v) (ho.trans v)
    (fun a => a.isV = true) (fun a b h hb => ho.down v a b h hb))

theorem rankV_spec (ho : OrdSpec P) (v : Ctx) :
    Function.Injective (rankV ho v) ∧ Extends (P.ord v) (rankV ho v) ∧
      LowerSet (rankV ho v) (fun a => a.isV = true) := by
  classical
  unfold rankV
  exact Classical.choose_spec (exists_rank_extending_lower (P.ord v) (ho.irrefl v) (ho.trans v)
    (fun a => a.isV = true) (fun a b h hb => ho.down v a b h hb))

/-- The root order restricted to atoms without `y`. -/
def rootLt (P : Setup F Con Rol Ctx) (r : Ctx) (a b : LA F Con Rol) : Prop :=
  P.ord r a b ∧ a.isY = false ∧ b.isY = false

theorem exists_root_rank (ho : OrdSpec P) (r : Ctx) (W : LA F Con Rol → Prop)
    (hW : ∀ a b, rootLt P r a b → W b → W a) :
    ∃ rk : LA F Con Rol → ℕ, Function.Injective rk ∧ Extends (rootLt P r) rk ∧ LowerSet rk W := by
  classical
  exact exists_rank_extending_lower (rootLt P r) (fun a h => ho.irrefl r a h.1)
    (fun a b c h1 h2 => ⟨ho.trans r a b c h1.1 h2.1, h1.2.1, h2.2.2⟩) W hW

/-- The offer may be off only when the ontology has no backward role atom
(engine.rs `clause_enables_rsucc`) and no core holds `R(x,y)`. -/
def OfferOK (P : Setup F Con Rol Ctx) : Prop := P.offer = false → NoOfferOK P

/-- The saturated state's model, for a root `r` and a set `W` of root atoms
that is downward closed for the root order. -/
theorem saturate_model (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r)
    (hbot : PClause.bot ∉ saturate P r) (W : LA F Con Rol → Prop)
    (hW : ∀ a b, rootLt P r a b → W b → W a) :
    ∃ rkr : LA F Con Rol → ℕ, Function.Injective rkr ∧ LowerSet rkr W ∧
      ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I P.O ∧
        (∀ A, LA.cx A ∈ P.core r → I.conc A d) ∧
        ∀ B, (∀ c ∈ saturate P r, ∀ a ∈ c.pos, a ≠ .cx B → rkr (.cx B) < rkr a) →
          unitC (.cx B) ∉ saturate P r → ¬ I.conc B d := by
  classical
  obtain ⟨rkr, hinj, hext, hlow⟩ := exists_root_rank ho r W hW
  refine ⟨rkr, hinj, hlow, ?_⟩
  let S := saturate P
  have hfix := saturate_fixed P
  have hsh := shapeInv_run hwf (P := P) (bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx))
  let rk : Ctx → LA F Con Rol → ℕ := fun v => if v = r then rkr else rankV ho v
  have hshape : Shape (stateOf P S) P.ord rk r := by
    refine ⟨?_, ?_, hbot, ?_, ?_, ho.irrefl, ?_, ?_, ?_⟩
    · intro u i h
      exact succS_not_root hwf h hr
    · intro c hc; exact (hsh.2 r hr c hc).1
    · intro v _ c hc a ha
      by_cases hvr : P.isRoot v
      · have := (hsh.2 v hvr c hc).1
        simp [stateOf] at hc
        rw [this] at ha; simp at ha
      · exact hsh.1 v hvr c hc a ha
    · intro v _ a ha; exact hwf.coreV v a ha
    · intro v
      by_cases hvr : v = r
      · simp only [rk, hvr, if_true]; exact hinj
      · simp only [rk, hvr, if_false]; exact (rankV_spec ho v).1
    · intro v c hc a ha b hb hab
      by_cases hvr : v = r
      · subst hvr
        simp only [rk, if_true]
        have hy := (hsh.2 v hr c hc).2
        exact hext a b ⟨hab, hy a ha, hy b hb⟩
      · simp only [rk, hvr, if_false]
        exact (rankV_spec ho v).2.1 a b hab
    · intro v hvr
      simp only [rk, hvr, if_false]
      exact (rankV_spec ho v).2.2
  obtain ⟨D, I, d, hm, hcore, hread⟩ : ∃ (D : Type) (I : Interp F Con Rol D) (d : D),
      Model I P.O ∧ (∀ A, LA.cx A ∈ (stateOf P S).core r → I.conc A d) ∧
      ∀ B, (∀ c ∈ (stateOf P S).S r, ∀ a ∈ c.pos, a ≠ .cx B → rk r (.cx B) < rk r a) →
        unitC (.cx B) ∉ (stateOf P S).S r → ¬ I.conc B d := by
    by_cases hoff : P.offer = true
    · exact completeness (closed_of_fixed hwf hoff hfix).toG hshape hwf.guarded
    · have hoff' : P.offer = false := by simpa using hoff
      have hinv := noOfferInv_run hwf hoff' (hok hoff')
        (bound (F := F) (Con := Con) (Rol := Rol) (Ctx := Ctx))
      exact completeness0 (closed0_of_fixed hwf hfix).toG hshape
        ⟨fun v c hc a ha => (hinv v c hc a ha).1, fun v c hc a ha => (hinv v c hc a ha).2⟩
        hwf.guarded (hok hoff').1
  refine ⟨D, I, d, hm, hcore, fun B hmin hunit => hread B ?_ hunit⟩
  intro c hc a ha hne
  have : rk r = rkr := by simp [rk]
  rw [this]
  exact hmin c hc a ha hne

/-- **Completeness, unsatisfiability.** -/
theorem complete_unsat (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r) {A : Con}
    (hcore : P.core r = {.cx A}) (hU : Unsat P.O A) : PClause.bot ∈ saturate P r := by
  by_contra hbot
  obtain ⟨-, -, -, D, I, d, hm, hc, -⟩ :=
    saturate_model hwf ho hok hr hbot (fun _ => False) (fun _ _ _ h => h)
  exact hU D I hm d (hc A (by rw [hcore]; exact Finset.mem_singleton_self _))

/-- **Completeness, consistency.** -/
theorem complete_consistent (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r)
    (hbot : PClause.bot ∉ saturate P r) : Consistent P.O := by
  obtain ⟨-, -, -, D, I, d, hm, -, -⟩ :=
    saturate_model hwf ho hok hr hbot (fun _ => False) (fun _ _ _ h => h)
  exact ⟨D, I, ⟨d⟩, hm⟩

/-- **Completeness, subsumption**, for a concept that is minimal among the
root atoms without `y`. -/
theorem complete_sub (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r) {A B : Con}
    (hcore : P.core r = {.cx A})
    (hmin : ∀ a, a.isY = false → ¬ P.ord r a (.cx B))
    (hE : Entails P.O A B) :
    PClause.bot ∈ saturate P r ∨ unitC (.cx B) ∈ saturate P r := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hbot, hunit⟩ := hno
  obtain ⟨rkr, hinj, hlow, D, I, d, hm, hc, hread⟩ :=
    saturate_model hwf ho hok hr hbot (fun a => a = .cx B)
      (fun a b h hb => by
        subst hb
        exact absurd h.1 (hmin a h.2.1))
  have hA : I.conc A d := hc A (by rw [hcore]; exact Finset.mem_singleton_self _)
  refine hread B (fun c _ a _ hne => ?_) hunit (hE D I hm d hA)
  rcases lt_trichotomy (rkr (.cx B)) (rkr a) with h | h | h
  · exact h
  · exact absurd (hinj h).symm hne
  · exact absurd (hlow _ _ rfl h) hne

/-! ## Classification exactness -/

/-- **Exact unsatisfiability readout.** -/
theorem unsat_iff (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r) {A : Con}
    (hcore : P.core r = {.cx A}) : PClause.bot ∈ saturate P r ↔ Unsat P.O A :=
  ⟨sound_unsat hwf hcore, complete_unsat hwf ho hok hr hcore⟩

/-- **Exact subsumption readout.** -/
theorem entails_iff (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r) {A B : Con}
    (hcore : P.core r = {.cx A}) (hmin : ∀ a, a.isY = false → ¬ P.ord r a (.cx B)) :
    (PClause.bot ∈ saturate P r ∨ unitC (.cx B) ∈ saturate P r) ↔ Entails P.O A B := by
  constructor
  · rintro (h | h)
    · intro D I hm d hA
      exact absurd hA (sound_unsat hwf hcore h D I hm d)
    · exact sound_sub hwf hcore h
  · exact complete_sub hwf ho hok hr hcore hmin

/-- **Exact consistency readout.** -/
theorem consistent_iff (hwf : P.WF) (ho : OrdSpec P) (hok : OfferOK P) {r : Ctx} (hr : P.isRoot r)
    (hcore : P.core r = ∅) : PClause.bot ∉ saturate P r ↔ Consistent P.O :=
  ⟨complete_consistent hwf ho hok hr, fun hc hbot => sound_inconsistent hwf hcore hbot hc⟩

end ContextCalculus.CBAlg
