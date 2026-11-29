import ContextCalculus.CBAlg.Deviations
import ContextCalculus.CBAlg.NoOffer
import ContextCalculus.CBAlg.RustInstances

/-!
# Readouts from a checked run state (docs/CB-RUST-REFINEMENT.md)

`completeness` and `completeness0` take a context structure together with
per-context ranks.  A per-run certificate gives the structure (the Rust
engine's terminal snapshot) and the engine's order, not ranks.  This file
states what a checker has to establish about one state and one order
(`StateOK`) and derives, for every root context, the three countermodel
readouts: a root without the empty clause makes its core satisfiable and the
ontology consistent, and a concept whose unit is missing is not entailed.

Nothing here refers to how the state was produced: whatever program built it,
if `StateOK` holds, the readouts below hold for it.
-/

namespace ContextCalculus.CBAlg.Cert

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol]

/-- What a checker establishes about one state and one order.  `isRoot`
marks the root contexts (query contexts and the `⊤` context). -/
structure StateOK (O : List (OClause F Con Rol)) (st : CState F Con Rol Ctx)
    (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) (isRoot : Ctx → Prop) : Prop where
  irrefl : ∀ v a, ¬ ord v a a
  trans : ∀ v a b c, ord v a b → ord v b c → ord v a c
  down : ∀ v a b, ord v a b → b.isV = true → a.isV = true
  closed : ClosedG O st ord ∨ (Closed0G O st ord ∧ NoOfferShape st ∧ ∀ oc ∈ O, oc.NoInn)
  guarded : ∀ oc ∈ O, oc.Guarded
  notTarget : ∀ q, isRoot q → ∀ u i, st.succ u i ≠ some q
  rootBody : ∀ q, isRoot q → ∀ c ∈ st.S q, c.neg = ∅
  rootNoY : ∀ q, isRoot q → ∀ c ∈ st.S q, ∀ a ∈ c.pos, a.isY = false
  bodyV : ∀ v, ¬ isRoot v → ∀ c ∈ st.S v, ∀ a ∈ c.neg, a.isV = true
  coreV : ∀ v, ∀ a ∈ st.core v, a.isV = true

variable {O : List (OClause F Con Rol)} {st : CState F Con Rol Ctx}
  {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop} {isRoot : Ctx → Prop}

open Classical in
/-- A rank for a non-root context: extends the order, interface first. -/
noncomputable def rankC (h : StateOK O st ord isRoot) (v : Ctx) : LA F Con Rol → ℕ :=
  Classical.choose (exists_rank_extending_lower (ord v) (h.irrefl v) (h.trans v)
    (fun a => a.isV = true) (fun a b hab hb => h.down v a b hab hb))

theorem rankC_spec (h : StateOK O st ord isRoot) (v : Ctx) :
    Function.Injective (rankC h v) ∧ Extends (ord v) (rankC h v) ∧
      LowerSet (rankC h v) (fun a => a.isV = true) := by
  classical
  unfold rankC
  exact Classical.choose_spec (exists_rank_extending_lower (ord v) (h.irrefl v) (h.trans v)
    (fun a => a.isV = true) (fun a b hab hb => h.down v a b hab hb))

/-- The root order restricted to atoms without `y`. -/
def rootLtC (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop) (q : Ctx) (a b : LA F Con Rol) :
    Prop :=
  ord q a b ∧ a.isY = false ∧ b.isY = false

/-- **The countermodel of a checked root.**  For a root `q` without the empty
clause and a set `W` of root atoms that is downward closed in the root order,
there is a rank of the root with `W` first and a model of `O` with an element
at which the core of `q` holds and every concept whose atom is rank-least
among the root's head atoms and whose unit is missing fails. -/
theorem cert_model (h : StateOK O st ord isRoot) {q : Ctx} (hq : isRoot q)
    (hbot : PClause.bot ∉ st.S q) (W : LA F Con Rol → Prop)
    (hW : ∀ a b, rootLtC ord q a b → W b → W a) :
    ∃ rkr : LA F Con Rol → ℕ, Function.Injective rkr ∧ LowerSet rkr W ∧
      ∃ (D : Type) (I : Interp F Con Rol D) (d : D), Model I O ∧
        (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
        ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rkr (.cx B) < rkr a) →
          unitC (.cx B) ∉ st.S q → ¬ I.conc B d := by
  classical
  obtain ⟨rkr, hinj, hext, hlow⟩ := exists_rank_extending_lower (rootLtC ord q)
    (fun a ha => h.irrefl q a ha.1)
    (fun a b c h1 h2 => ⟨h.trans q a b c h1.1 h2.1, h1.2.1, h2.2.2⟩) W hW
  refine ⟨rkr, hinj, hlow, ?_⟩
  let rk : Ctx → LA F Con Rol → ℕ := fun v => if v = q then rkr else rankC h v
  have hshape : Shape st ord rk q := by
    refine ⟨h.notTarget q hq, h.rootBody q hq, hbot, ?_, ?_, h.irrefl, ?_, ?_, ?_⟩
    · intro v _ c hc a ha
      by_cases hv : isRoot v
      · rw [h.rootBody v hv c hc] at ha; simp at ha
      · exact h.bodyV v hv c hc a ha
    · intro v _ a ha; exact h.coreV v a ha
    · intro v
      by_cases hvq : v = q
      · simp only [rk, hvq, if_true]; exact hinj
      · simp only [rk, hvq, if_false]; exact (rankC_spec h v).1
    · intro v c hc a ha b hb hab
      by_cases hvq : v = q
      · subst hvq
        simp only [rk, if_true]
        exact hext a b ⟨hab, h.rootNoY v hq c hc a ha, h.rootNoY v hq c hc b hb⟩
      · simp only [rk, hvq, if_false]
        exact (rankC_spec h v).2.1 a b hab
    · intro v hvq
      simp only [rk, hvq, if_false]
      exact (rankC_spec h v).2.2
  have hro : rk q = rkr := by simp [rk]
  obtain ⟨D, I, d, hm, hcore, hread⟩ : ∃ (D : Type) (I : Interp F Con Rol D) (d : D),
      Model I O ∧ (∀ A, LA.cx A ∈ st.core q → I.conc A d) ∧
      ∀ B, (∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx B → rk q (.cx B) < rk q a) →
        unitC (.cx B) ∉ st.S q → ¬ I.conc B d := by
    rcases h.closed with hcl | ⟨hcl, hno, hni⟩
    · exact completeness hcl hshape h.guarded
    · exact completeness0 hcl hshape hno h.guarded hni
  refine ⟨D, I, d, hm, hcore, fun B hmin hunit => hread B ?_ hunit⟩
  rw [hro]; exact hmin

/-- **A checked root without the empty clause has a satisfiable core.** -/
theorem cert_sat (h : StateOK O st ord isRoot) {q : Ctx} (hq : isRoot q)
    (hbot : PClause.bot ∉ st.S q) {A : Con} (hA : LA.cx A ∈ st.core q) : ¬ Unsat O A := by
  obtain ⟨-, -, -, D, I, d, hm, hc, -⟩ := cert_model h hq hbot (fun _ => False) (fun _ _ _ h => h)
  exact fun hU => hU D I hm d (hc A hA)

/-- **A checked root without the empty clause makes the ontology
consistent.** -/
theorem cert_consistent (h : StateOK O st ord isRoot) {q : Ctx} (hq : isRoot q)
    (hbot : PClause.bot ∉ st.S q) : Consistent O := by
  obtain ⟨-, -, -, D, I, d, hm, -, -⟩ := cert_model h hq hbot (fun _ => False) (fun _ _ _ h => h)
  exact ⟨D, I, ⟨d⟩, hm⟩

/-- **A missing unit is a missing entailment**, for a concept that no atom
without `y` lies below in the root order. -/
theorem cert_not_entails (h : StateOK O st ord isRoot) {q : Ctx} (hq : isRoot q)
    (hbot : PClause.bot ∉ st.S q) {A B : Con} (hA : LA.cx A ∈ st.core q)
    (hmin : ∀ a, a.isY = false → ¬ ord q a (.cx B)) (hunit : unitC (.cx B) ∉ st.S q) :
    ¬ Entails O A B := by
  classical
  obtain ⟨rkr, hinj, hlow, D, I, d, hm, hc, hread⟩ :=
    cert_model h hq hbot (fun a => a = .cx B)
      (fun a b hab hb => by subst hb; exact absurd hab.1 (hmin a hab.2.1))
  intro hE
  refine hread B (fun c _ a _ hne => ?_) hunit (hE D I hm d (hc A hA))
  rcases lt_trichotomy (rkr (.cx B)) (rkr a) with hl | hl | hl
  · exact hl
  · exact absurd (hinj hl).symm hne
  · exact absurd (hlow _ _ rfl hl) hne

/-! ## KM's order -/

/-- KM's literal order since `f09e6252` (every atom over `y` at the bottom),
default regime (concepts over one term incomparable): `rustLt` with every
role's trigger bits set, term ranks by Skolem index, role ranks by iri. -/
def kmOrd (fr : F → ℕ) (rr : Rol → ℕ) : LA F Con Rol → LA F Con Rol → Prop :=
  rustLt fr rr (fun _ => true) (fun _ => true) incomparable

theorem kmOrd_irrefl (fr : F → ℕ) (rr : Rol → ℕ) (a : LA F Con Rol) : ¬ kmOrd fr rr a a :=
  rustLt_irrefl (fun _ h => h) a

theorem kmOrd_trans (fr : F → ℕ) (rr : Rol → ℕ) {a b c : LA F Con Rol}
    (h1 : kmOrd fr rr a b) (h2 : kmOrd fr rr b c) : kmOrd fr rr a c :=
  rustLt_trans (fun _ _ _ h _ => h) h1 h2

theorem kmOrd_down (fr : F → ℕ) (rr : Rol → ℕ) {a b : LA F Con Rol} (h : kmOrd fr rr a b)
    (hb : b.isV = true) : a.isV = true :=
  rustLt_down h hb

theorem kmOrd_min (fr : F → ℕ) (rr : Rol → ℕ) (B : Con) (a : LA F Con Rol)
    (ha : a.isY = false) : ¬ kmOrd fr rr a (.cx B) :=
  rust_readout_min (fun _ h => h) a ha

/-- KM's literal order with a tie between concepts on one term given as a
Boolean function: `incomparable` (`ct = fun _ _ => false`, the default
regime) or the Sequoia regime (`seqB`). -/
def kmOrdT (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool) : LA F Con Rol → LA F Con Rol → Prop :=
  rustLt fr rr (fun _ => true) (fun _ => true) (fun A B => ct A B = true)

section OrdT

variable (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)

theorem kmOrdT_irrefl (hirr : ∀ A, ct A A = false) (a : LA F Con Rol) : ¬ kmOrdT fr rr ct a a :=
  rustLt_irrefl (fun A h => by rw [hirr A] at h; exact Bool.noConfusion h) a

theorem kmOrdT_trans (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    {a b c : LA F Con Rol}
    (h1 : kmOrdT fr rr ct a b) (h2 : kmOrdT fr rr ct b c) : kmOrdT fr rr ct a c :=
  rustLt_trans htr h1 h2

theorem kmOrdT_down {a b : LA F Con Rol} (h : kmOrdT fr rr ct a b)
    (hb : b.isV = true) : a.isV = true :=
  rustLt_down h hb

theorem kmOrdT_min {B : Con} (hB : ∀ A, ct A B = false) (a : LA F Con Rol)
    (ha : a.isY = false) : ¬ kmOrdT fr rr ct a (.cx B) :=
  rust_readout_min (fun A h => by rw [hB A] at h; exact Bool.noConfusion h) a ha

end OrdT

/-- The Sequoia tie (`KM_SEQ_ORDER`, calc.rs `pred_lteq_base`): internal
definers ordered by iri id above named concepts, named concepts
incomparable. -/
def seqB (internal : Con → Bool) (cr : Con → ℕ) (A B : Con) : Bool :=
  (internal A && internal B && decide (cr A < cr B)) || (!internal A && internal B)

theorem seqB_irrefl (internal : Con → Bool) (cr : Con → ℕ) (A : Con) :
    seqB internal cr A A = false := by
  cases h : internal A <;> simp [seqB, h]

theorem seqB_trans (internal : Con → Bool) (cr : Con → ℕ) (A B C : Con)
    (h1 : seqB internal cr A B = true) (h2 : seqB internal cr B C = true) :
    seqB internal cr A C = true := by
  cases ha : internal A <;> cases hb : internal B <;> cases hc : internal C <;>
    simp_all [seqB] <;> omega

theorem seqB_named_min (internal : Con → Bool) (cr : Con → ℕ) {B : Con} (hB : internal B = false)
    (A : Con) : seqB internal cr A B = false := by
  simp [seqB, hB]

end ContextCalculus.CBAlg.Cert
