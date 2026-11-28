import ContextCalculus.CBAlg.GroundSRI
import ContextCalculus.CBAlg.Deviations

/-!
# The raw chain and transitivity clauses change no readout

With `KM_NOMINALS` and a non-empty ABox, preprocess.rs keeps the raw clauses
of every chain `S₁ ∘ S₂ ⊑ R` and transitive role, written x-centred as
`S₂(x, z) ∧ S₁(y, x) → R(y, z)` (`km ofn` on probe `nn10`:
`r(x,z1) ∧ r(y,x) → r(y,z1)`), next to the marker families.  Their head joins
two neighbours, so they are outside the Lean clause language (`OA` atoms
touch `x`).  The engine fires them; on individuals they give ground role
atoms (`rawG_valid`).

What the readouts need from the engine's final state is (a) closure under the
rules for the Lean clause set (a state closed for a larger clause set is
closed for each of its clauses; for the atoms outside the Lean language,
project the state to the clauses without them: every Lean rule instance with
premises in the projection has its conclusion, or a subsuming clause, in the
state, and a clause subsuming a projected one is projected), and (b) that
every clause is true in every model of the clauses *that satisfies the RBox*
(`ValidGP`, `ValidP` with `P = RModel`): the raw clauses hold in such
models, and so do all conclusions of sound rules from them.  This module
proves that (a) and (b) give the exact readouts, for any property `P` such
that every model of the clauses has a `P`-model with the same concepts
(`PClosure`), and instantiates `P` with the RBox: KM's clause sets of
`GroundSRI` and `NomSRI` have that closure (`closeS_model`).

* `stateP_entails_iff`, `stateP_unsat_iff`: the query-context readouts of a
  closed state whose clauses are `P`-valid.
* `groundP_consistent_iff`, `groundP_entailsA_iff`: consistency and every
  subsumption with an ABox, from a closed state with `P`-valid clauses.
* `rbox_closure`, `rawG_valid`: the RBox closure is a `PClosure`, and a raw
  chain clause fired on `P`-valid ground role units gives a `P`-valid unit.
-/

namespace ContextCalculus.CBAlg.RawChains

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground FrontRIA FrontSRIQ

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- A property of interpretations with individuals (the RBox, below). -/
abbrev IProp (F Con Rol Ind : Type) := ∀ {D : Type}, Interp F Con Rol D → (Ind → D) → Prop

variable (P : IProp F Con Rol Ind) (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind))

/-- A ground clause true in every `P`-model of the clauses and the facts. -/
def ValidGP (c : GC F Con Rol Ind) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A → P I ind →
    c.sat (holdsG I ind)

/-- A context clause true in every `P`-model of the clauses. -/
def ValidP (K : Finset (LA F Con Rol)) (c : PClause (LA F Con Rol)) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), Model I O → P I ind →
    ∀ p d : D, (∀ a ∈ K, holdsL I p d a) → c.sat (holdsL I p d)

/-- Every model of the clauses (with the facts) has a `P`-model with the same
concepts. -/
def PClosure : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), Model I O →
    ∃ I' : Interp F Con Rol D, Model I' O ∧ P I' ind ∧ I'.conc = I.conc ∧
      ((∀ a ∈ A, holdsG I ind a) → ∀ a ∈ A, holdsG I' ind a)

variable {P O A}

theorem pclosure_A (hP : PClosure P O A) {D : Type} {I : Interp F Con Rol D} {ind : Ind → D}
    (hm : ModelA I ind O A) :
    ∃ I' : Interp F Con Rol D, ModelA I' ind O A ∧ P I' ind ∧ I'.conc = I.conc := by
  obtain ⟨I', h1, h2, h3, h4⟩ := hP D I ind hm.1
  exact ⟨I', ⟨h1, h4 hm.2⟩, h2, h3⟩

section TBox

variable {st : CState F Con Rol Ctx} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
  {rk : Ctx → LA F Con Rol → ℕ} {q : Ctx}

/-- **Subsumption readout of a closed state with `P`-valid clauses.** -/
theorem stateP_entails_iff (hP : PClosure P O A) (hcl : ClosedG O st ord)
    (hsh : PClause.bot ∉ st.S q → Shape st ord rk q) (hg : ∀ oc ∈ O, oc.Guarded)
    (hsound : ∀ c ∈ st.S q, ValidP P O (st.core q) c) {B C : Con}
    (hcore : st.core q = {.cx B})
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx C → rk q (.cx C) < rk q a) :
    (PClause.bot ∈ st.S q ∨ unitC (.cx C) ∈ st.S q) ↔ Entails O B C := by
  constructor
  · intro h D I hm d hB
    obtain ⟨I', hm', hP', hc, -⟩ := hP D I (fun _ => d) hm
    have hK : ∀ a ∈ st.core q, holdsL I' d d a := by
      intro a ha; rw [hcore, Finset.mem_singleton] at ha; subst ha
      change I'.conc B d; rw [hc]; exact hB
    rcases h with hbot | hunit
    · obtain ⟨x, hx, -⟩ := hsound _ hbot D I' _ hm' hP' d d hK
        (fun b hb => by simp [PClause.bot] at hb)
      simp [PClause.bot] at hx
    · obtain ⟨x, hx, hxt⟩ := hsound _ hunit D I' _ hm' hP' d d hK
        (fun b hb => by simp [unitC] at hb)
      simp only [unitC, Finset.mem_singleton] at hx
      subst hx
      change I'.conc C d at hxt; rw [hc] at hxt; exact hxt
  · intro hE
    by_contra hno
    push Not at hno
    obtain ⟨D, I, d, hm, hc, hread⟩ := completeness hcl (hsh hno.1) hg
    exact hread C hmin hno.2
      (hE D I hm d (hc B (by rw [hcore]; exact Finset.mem_singleton_self _)))

/-- **Unsatisfiability readout of a closed state with `P`-valid clauses.** -/
theorem stateP_unsat_iff (hP : PClosure P O A) (hcl : ClosedG O st ord)
    (hsh : PClause.bot ∉ st.S q → Shape st ord rk q) (hg : ∀ oc ∈ O, oc.Guarded)
    (hsound : ∀ c ∈ st.S q, ValidP P O (st.core q) c) {B : Con}
    (hcore : st.core q = {.cx B}) : PClause.bot ∈ st.S q ↔ Unsat O B := by
  constructor
  · intro hbot D I hm d hB
    obtain ⟨I', hm', hP', hc, -⟩ := hP D I (fun _ => d) hm
    obtain ⟨x, hx, -⟩ := hsound _ hbot D I' _ hm' hP' d d (by
      intro a ha; rw [hcore, Finset.mem_singleton] at ha; subst ha
      change I'.conc B d; rw [hc]; exact hB)
      (fun b hb => by simp [PClause.bot] at hb)
    simp [PClause.bot] at hx
  · intro hU
    by_contra hbot
    obtain ⟨D, I, d, hm, hc, -⟩ := completeness hcl (hsh hbot) hg
    exact hU D I hm d (hc B (by rw [hcore]; exact Finset.mem_singleton_self _))

end TBox

section Ground

variable {st : CState F Con Rol Ctx} {ordC : Ctx → LA F Con Rol → LA F Con Rol → Prop}
  {g : GState F Con Rol Ind Ctx} {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop}
  {rk : Ctx → LA F Con Rol → ℕ} {rkG : GA F Con Rol Ind → ℕ}

/-- **Consistency readout of a closed state with `P`-valid ground clauses.** -/
theorem groundP_consistent_iff (hP : PClosure P O A) (hcl : ClosedGr O A st ordC g ordG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hg : ∀ oc ∈ O, oc.Guarded) (hA : ∀ a ∈ A, IndAtom a)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidGP P O A c) :
    ConsistentA O A ↔ PClause.bot ∉ g.S := by
  constructor
  · rintro ⟨D, I, ind, hM⟩ hbot
    obtain ⟨I', hM', hP', -⟩ := pclosure_A hP hM
    exact PClause.not_sat_bot _ (hval _ hbot D I' ind hM' hP')
  · intro hnb
    exact ground_complete hcl ⟨hbody, hnb, hirr, hinj, hord⟩ hclo hT tgt0 hg hA

/-- **Subsumption with an ABox from a closed state with `P`-valid clauses**:
`B ⊑ C` holds with the ABox iff the ground context holds the empty clause or
the query context of `B` holds the empty clause or `→ C(x)`. -/
theorem groundP_entailsA_iff (hP : PClosure P O A) (hcl : ClosedGr O A st ordC g ordG)
    (hclo : ClosedG O st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hg : ∀ oc ∈ O, oc.Guarded) (hA : ∀ a ∈ A, IndAtom a)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidGP P O A c)
    {q : Ctx} {rkq : Ctx → LA F Con Rol → ℕ}
    (hsh : PClause.bot ∉ st.S q → Shape st ordC rkq q)
    (hsound : ∀ c ∈ st.S q, ValidP P O (st.core q) c) {B C : Con}
    (hcore : st.core q = {.cx B})
    (hmin : ∀ c ∈ st.S q, ∀ a ∈ c.pos, a ≠ .cx C → rkq q (.cx C) < rkq q a) :
    EntailsA O A B C ↔
      (PClause.bot ∈ g.S ∨ PClause.bot ∈ st.S q ∨ unitC (.cx C) ∈ st.S q) := by
  rw [entailsA_iff hg, groundP_consistent_iff hP hcl hclo hT tgt0 hg hA hbody hirr hinj hord hval,
    ← stateP_entails_iff hP hclo hsh hg hsound hcore hmin, not_not]

end Ground

/-! ## The RBox as `P` -/

section RBox

variable {Rb : RBox Rol}

/-- The RBox holds. -/
def PR (Rb : RBox Rol) : IProp F Con Rol Ind := fun I _ => RModel I Rb

theorem holdsG_closeR {D : Type} (I : Interp F Con Rol D) (ind : Ind → D)
    (a : GA F Con Rol Ind) (h : holdsG I ind a) : holdsG (closeR Rb I) ind a := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · exact h
  · exact ⟨[R], Gen.base R, _, h, rfl⟩

/-- **The RBox closure is a `PClosure`** for every clause set the marker
encoding admits (`AdmS`, the told inclusions present): `closeR` keeps every
concept, adds role pairs only, and satisfies the RBox (`closeS_model`). -/
theorem rbox_closure {iv : Rol → Rol} (hadm : ∀ oc ∈ O, AdmS iv Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) : PClosure (PR (Ind := Ind) Rb) O A := by
  intro D I ind hm
  obtain ⟨h1, h2, h3⟩ := closeS_model hadm hsubO hm
  exact ⟨closeR Rb I, h1, h2, h3, fun hA a ha => holdsG_closeR I ind a (hA a ha)⟩

/-- **The raw clause of a chain on individuals.**  `S₂(x, z) ∧ S₁(y, x) →
R(y, z)` at `x = b`, `y = a`, `z = c`: from `P`-valid units `S₁(a, b)`,
`S₂(b, c)` the unit `R(a, c)` is `P`-valid (transitivity is the chain
`(R, R, R)`). -/
theorem rawG_valid {S₁ S₂ R : Rol} (hch : (S₁, S₂, R) ∈ Rb.chain) {a b c : GT F Ind}
    (h₁ : ValidGP (PR Rb) O A (unitG (.r S₁ a b))) (h₂ : ValidGP (PR Rb) O A (unitG (.r S₂ b c))) :
    ValidGP (PR Rb) O A (unitG (.r R a c)) := by
  intro D I ind hm hP _
  obtain ⟨x, hx, hx1⟩ := h₁ D I ind hm hP (fun _ h => by simp [unitG] at h)
  obtain ⟨y, hy, hy1⟩ := h₂ D I ind hm hP (fun _ h => by simp [unitG] at h)
  simp only [unitG, Finset.mem_singleton] at hx hy
  subst hx hy
  exact ⟨_, Finset.mem_singleton_self _, hP.2 _ hch _ _ _ hx1 hy1⟩

/-- A clause valid for all models is `P`-valid (the Lean rules' conclusions). -/
theorem validGP_of {P : IProp F Con Rol Ind} {c : GC F Con Rol Ind} (h : ValidG O A c) :
    ValidGP P O A c := fun D I ind hm _ => h D I ind hm

theorem validP_of {P : IProp F Con Rol Ind} {K : Finset (LA F Con Rol)} {c : PClause (LA F Con Rol)}
    (h : Valid O K c) : ValidP P O K c := fun D I _ hm _ => h D I hm

end RBox

end ContextCalculus.CBAlg.RawChains
