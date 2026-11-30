import ContextCalculus.CBAlg.Basic

/-!
# Per-run check of the frontend: the clause set is KM's encoding of the source

The CB checkers (`CertCheck`, `CertHist`) prove that a run's published
answer is exact for the clause set the engine saturated (`source_ontology`
of the snapshot).  This file closes the step from that clause set to the DL
source the frontend clausified, per run and without modelling the
clausifier: `frontOK` checks, for the source axioms `S` (concepts with
negation, conjunction, disjunction, `∃R.C`, `∀R.C`, roles with inverses,
role inclusions) and the clause list `O`,

* **soundness of every clause** (`model_of_dmodel`): with every definer `Q`
  read as a DL concept `psi Q` (untrusted table, normally the frontend's
  `definers`) and every Skolem function `f` read as a witness function of an
  owner `Q` with `psi Q = ∃R.G`, each clause of `O` holds in every model of
  `S`.  A clause over `x` and at most one neighbour joined by one role atom
  is turned into the equivalent DL formula at `x` (`form`) and decided by
  `ent` against at most a few source axioms; a Skolem clause `Q → R(x,f(x))`
  or `Q → P(f(x))` is checked against the owner of `f`; a role clause
  `R(x,z) → S(x,z)` (or `S(z,x)`) against a source role inclusion.
* **completeness for every source axiom** (`dmodel_of_model`): every model
  of `O` is a model of `S`.  Each concept axiom must follow by `ent` from
  facts read off `O` (`factOf`: clauses as formulas, and Skolem groups
  `Q → R(x,f(x))`, `Q → Pᵢ(f(x))` as `Q → ∃R.(P₁ ⊓ …)`); each role inclusion
  must be a clause.

`ent` is a sound and incomplete test of DL validity under global axioms:
truth tables over the formula's atoms (names, `∃R.C`, `∀R.C`) with the
monotonicity and duality laws of `∃`/`∀` between atom pairs decided
recursively (`ent_sound`).

Main results: **`front_entails`**, **`front_unsat`**, **`front_consistent`**:
if `frontOK` accepts, the clause set and the source have the same named
subsumptions, the same unsatisfiable names, and are consistent together.
Hints (which axioms to try for a clause, which facts for an axiom, `psi`,
the Skolem owners) are untrusted: every theorem holds for any hints.
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg

set_option linter.unusedSectionVars false

/-! ## The DL source -/

inductive DR (Rol : Type) where
  | nm : Rol → DR Rol
  | iv : Rol → DR Rol
deriving DecidableEq

def DR.inv {Rol : Type} : DR Rol → DR Rol
  | .nm r => .iv r
  | .iv r => .nm r

/-- Concepts in negation normal form. -/
inductive DC (Con Rol : Type) where
  | top : DC Con Rol
  | bot : DC Con Rol
  | atom : Con → DC Con Rol
  | natom : Con → DC Con Rol
  | and : DC Con Rol → DC Con Rol → DC Con Rol
  | or : DC Con Rol → DC Con Rol → DC Con Rol
  | ex : DR Rol → DC Con Rol → DC Con Rol
  | all : DR Rol → DC Con Rol → DC Con Rol
deriving DecidableEq

/-- Source concepts with general negation. -/
inductive GC (Con Rol : Type) where
  | top : GC Con Rol
  | bot : GC Con Rol
  | atom : Con → GC Con Rol
  | not : GC Con Rol → GC Con Rol
  | and : GC Con Rol → GC Con Rol → GC Con Rol
  | or : GC Con Rol → GC Con Rol → GC Con Rol
  | ex : DR Rol → GC Con Rol → GC Con Rol
  | all : DR Rol → GC Con Rol → GC Con Rol

/-- Source axioms: concept inclusions and role inclusions. -/
inductive GAx (Con Rol : Type) where
  | sub : GC Con Rol → GC Con Rol → GAx Con Rol
  | rsub : DR Rol → DR Rol → GAx Con Rol

structure DI (Con Rol D : Type) where
  conc : Con → D → Prop
  role : Rol → D → D → Prop

variable {F Con Rol : Type}

section Sem

variable {D : Type} (I : DI Con Rol D)

def evalR : DR Rol → D → D → Prop
  | .nm r, d, e => I.role r d e
  | .iv r, d, e => I.role r e d

theorem evalR_inv (R : DR Rol) (d e : D) : evalR I R.inv d e ↔ evalR I R e d := by
  cases R <;> rfl

def ext : DC Con Rol → D → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom a, d => I.conc a d
  | .natom a, d => ¬ I.conc a d
  | .and c e, d => ext c d ∧ ext e d
  | .or c e, d => ext c d ∨ ext e d
  | .ex R c, d => ∃ e, evalR I R d e ∧ ext c e
  | .all R c, d => ∀ e, evalR I R d e → ext c e

def gext : GC Con Rol → D → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom a, d => I.conc a d
  | .not c, d => ¬ gext c d
  | .and c e, d => gext c d ∧ gext e d
  | .or c e, d => gext c d ∨ gext e d
  | .ex R c, d => ∃ e, evalR I R d e ∧ gext c e
  | .all R c, d => ∀ e, evalR I R d e → gext c e

def DModel (S : List (GAx Con Rol)) : Prop :=
  ∀ ax ∈ S, match ax with
    | .sub c e => ∀ d, gext I c d → gext I e d
    | .rsub R T => ∀ d e, evalR I R d e → evalR I T d e

end Sem

def DEntails (S : List (GAx Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel I S → ∀ d, I.conc A d → I.conc B d

def DUnsat (S : List (GAx Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel I S → ∀ d, ¬ I.conc A d

def DConsistent (S : List (GAx Con Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModel I S

/-! ## Negation and negation normal form -/

def neg : DC Con Rol → DC Con Rol
  | .top => .bot
  | .bot => .top
  | .atom a => .natom a
  | .natom a => .atom a
  | .and c e => .or (neg c) (neg e)
  | .or c e => .and (neg c) (neg e)
  | .ex R c => .all R (neg c)
  | .all R c => .ex R (neg c)

theorem ext_neg {D : Type} (I : DI Con Rol D) (c : DC Con Rol) :
    ∀ d, ext I (neg c) d ↔ ¬ ext I c d := by
  induction c with
  | top => intro d; simp [neg, ext]
  | bot => intro d; simp [neg, ext]
  | atom a => intro d; simp [neg, ext]
  | natom a => intro d; simp [neg, ext]
  | and c e ih1 ih2 => intro d; simp only [neg, ext, ih1, ih2]; tauto
  | or c e ih1 ih2 => intro d; simp only [neg, ext, ih1, ih2]; tauto
  | ex R c ih => intro d; simp only [neg, ext, ih]; constructor
                 · rintro h ⟨e, he, hc⟩; exact h e he hc
                 · intro h e he hc; exact h ⟨e, he, hc⟩
  | all R c ih => intro d; simp only [neg, ext, ih]; constructor
                  · rintro ⟨e, he, hc⟩ h; exact hc (h e he)
                  · intro h; by_contra hn
                    exact h (fun e he => by_contra fun hc => hn ⟨e, he, hc⟩)

def nnf : Bool → GC Con Rol → DC Con Rol
  | true, .top => .top
  | false, .top => .bot
  | true, .bot => .bot
  | false, .bot => .top
  | true, .atom a => .atom a
  | false, .atom a => .natom a
  | p, .not c => nnf (!p) c
  | true, .and c e => .and (nnf true c) (nnf true e)
  | false, .and c e => .or (nnf false c) (nnf false e)
  | true, .or c e => .or (nnf true c) (nnf true e)
  | false, .or c e => .and (nnf false c) (nnf false e)
  | true, .ex R c => .ex R (nnf true c)
  | false, .ex R c => .all R (nnf false c)
  | true, .all R c => .all R (nnf true c)
  | false, .all R c => .ex R (nnf false c)

theorem ext_nnf {D : Type} (I : DI Con Rol D) (c : GC Con Rol) :
    ∀ (p : Bool) (d : D), ext I (nnf p c) d ↔ (if p then gext I c d else ¬ gext I c d) := by
  classical
  induction c with
  | top => intro p d; cases p <;> simp [nnf, ext, gext]
  | bot => intro p d; cases p <;> simp [nnf, ext, gext]
  | atom A => intro p d; cases p <;> simp [nnf, ext, gext]
  | not c ih => intro p d; cases p <;> simp [nnf, gext, ih]
  | and c e ih1 ih2 => intro p d; cases p <;> simp [nnf, ext, gext, ih1, ih2] <;> tauto
  | or c e ih1 ih2 => intro p d; cases p <;> simp [nnf, ext, gext, ih1, ih2, not_or]
  | ex R c ih => intro p d; cases p <;> simp [nnf, ext, gext, ih]
  | all R c ih => intro p d; cases p <;> simp [nnf, ext, gext, ih, not_forall]

/-- The formula of a concept axiom, true at every element of a model. -/
def axForm (c e : GC Con Rol) : DC Con Rol := .or (nnf false c) (nnf true e)

theorem axForm_iff {D : Type} (I : DI Con Rol D) (c e : GC Con Rol) :
    (∀ d, ext I (axForm c e) d) ↔ ∀ d, gext I c d → gext I e d := by
  classical
  simp only [axForm, ext, ext_nnf]
  constructor
  · intro h d hc; exact (h d).resolve_left (not_not.2 hc)
  · intro h d; by_cases hc : gext I c d
    · exact Or.inr (h d hc)
    · exact Or.inl hc

/-! ## A sound test of validity: truth tables over atoms -/

/-- The propositional atoms of a formula (names, `∃`, `∀`). -/
def atomsOf : DC Con Rol → List (DC Con Rol)
  | .top => []
  | .bot => []
  | .atom a => [.atom a]
  | .natom a => [.atom a]
  | .and c e => atomsOf c ++ atomsOf e
  | .or c e => atomsOf c ++ atomsOf e
  | .ex R c => [.ex R c]
  | .all R c => [.ex R (neg c)]

/-- Propositional value under an assignment of the atoms (`∀R.C` read as
`¬∃R.¬C`). -/
def pv (σ : DC Con Rol → Bool) : DC Con Rol → Bool
  | .top => true
  | .bot => false
  | .atom a => σ (.atom a)
  | .natom a => !σ (.atom a)
  | .and c e => pv σ c && pv σ e
  | .or c e => pv σ c || pv σ e
  | .ex R c => σ (.ex R c)
  | .all R c => !σ (.ex R (neg c))

theorem pv_congr (σ τ : DC Con Rol → Bool) (c : DC Con Rol) (h : ∀ m ∈ atomsOf c, σ m = τ m) :
    pv σ c = pv τ c := by
  induction c with
  | top => rfl
  | bot => rfl
  | atom a => exact h _ (by simp [atomsOf])
  | natom a => simp only [pv]; rw [h _ (by simp [atomsOf])]
  | and c e ih1 ih2 =>
    simp only [pv]
    rw [ih1 (fun m hm => h m (by simp [atomsOf, hm])), ih2 (fun m hm => h m (by simp [atomsOf, hm]))]
  | or c e ih1 ih2 =>
    simp only [pv]
    rw [ih1 (fun m hm => h m (by simp [atomsOf, hm])), ih2 (fun m hm => h m (by simp [atomsOf, hm]))]
  | ex R c => exact h _ (by simp [atomsOf])
  | all R c => simp only [pv]; rw [h _ (by simp [atomsOf])]

/-- The real assignment at an element. -/
noncomputable def rv {D : Type} (I : DI Con Rol D) (d : D) (m : DC Con Rol) : Bool := by
  classical exact decide (ext I m d)

theorem pv_rv {D : Type} (I : DI Con Rol D) (d : D) (c : DC Con Rol) :
    pv (rv I d) c = true ↔ ext I c d := by
  classical
  induction c with
  | top => simp [pv, ext]
  | bot => simp [pv, ext]
  | atom a => simp [pv, rv, ext]
  | natom a => simp [pv, rv, ext]
  | and c e ih1 ih2 => simp [pv, ext, ih1, ih2]
  | or c e ih1 ih2 => simp [pv, ext, ih1, ih2]
  | ex R c => simp [pv, rv]
  | all R c =>
    simp only [pv, rv, ext, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, ext_neg]
    constructor
    · intro h e he; by_contra hc; exact h ⟨e, he, hc⟩
    · rintro h ⟨e, he, hc⟩; exact hc (h e he)

/-- A clause of signed atoms. -/
abbrev PCl (Con Rol : Type) := List (Bool × DC Con Rol)

def pcl (σ : DC Con Rol → Bool) (c : PCl Con Rol) : Bool := c.any (fun p => σ p.2 == p.1)

variable [DecidableEq Con] [DecidableEq Rol]

def upd (σ : DC Con Rol → Bool) (m : DC Con Rol) (b : Bool) : DC Con Rol → Bool :=
  fun x => if x = m then b else σ x

/-- All assignments of the listed atoms (the others as in `σ`). -/
def allA : List (DC Con Rol) → (DC Con Rol → Bool) → ((DC Con Rol → Bool) → Bool) → Bool
  | [], σ, f => f σ
  | m :: L, σ, f => allA L (upd σ m true) f && allA L (upd σ m false) f

theorem allA_sound (f : (DC Con Rol → Bool) → Bool) :
    ∀ (L : List (DC Con Rol)) (σ : DC Con Rol → Bool), allA L σ f = true →
      ∀ τ, (∀ m, m ∉ L → τ m = σ m) → f τ = true := by
  intro L
  induction L with
  | nil =>
    intro σ h τ hτ
    have : τ = σ := funext fun m => hτ m (by simp)
    subst this; exact h
  | cons m L ih =>
    intro σ h τ hτ
    simp only [allA, Bool.and_eq_true] at h
    have key : ∀ b, τ m = b → allA L (upd σ m b) f = true → f τ = true := by
      intro b hb hA
      refine ih _ hA τ (fun x hx => ?_)
      by_cases hxm : x = m
      · subst hxm; simp [upd, hb]
      · simp only [upd, hxm, if_false]; exact hτ x (by simp [hxm, hx])
    cases hm : τ m
    · exact key false hm h.2
    · exact key true hm h.1

/-- Monotonicity of `∃` between two atoms, given a validity test for fillers
(`∀` is read through `∃`, so this covers the duality laws as well). -/
def pairCons (ent : DC Con Rol → Bool) (m1 m2 : DC Con Rol) : List (PCl Con Rol) :=
  match m1, m2 with
  | .ex R c, .ex T e =>
    if R = T ∧ c ≠ e ∧ ent (.or (neg c) e) = true then [[(false, m1), (true, m2)]] else []
  | _, _ => []

def oneCons (ent : DC Con Rol → Bool) (m : DC Con Rol) : List (PCl Con Rol) :=
  match m with
  | .ex _ c => if ent (neg c) = true then [[(false, m)]] else []
  | _ => []

/-- The laws among the atoms `L`; pairs only where one atom is a focus atom. -/
def modalCons (ent : DC Con Rol → Bool) (Fo L : List (DC Con Rol)) : List (PCl Con Rol) :=
  L.flatMap fun m1 => oneCons ent m1 ++
    (L.filter fun m2 => Fo.contains m1 || Fo.contains m2).flatMap fun m2 => pairCons ent m1 m2


section PclLemmas
variable {D : Type} (I : DI Con Rol D) (d : D) (m1 m2 : DC Con Rol)

theorem pcl_ft : pcl (rv I d) [(false, m1), (true, m2)] = true ↔ (ext I m1 d → ext I m2 d) := by
  classical
  simp only [pcl, rv, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, decide_eq_true_eq]
  tauto

theorem pcl_ff : pcl (rv I d) [(false, m1), (false, m2)] = true ↔ ¬ (ext I m1 d ∧ ext I m2 d) := by
  classical
  simp only [pcl, rv, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    decide_eq_false_iff_not]
  tauto

theorem pcl_tt : pcl (rv I d) [(true, m1), (true, m2)] = true ↔ (ext I m1 d ∨ ext I m2 d) := by
  classical
  simp only [pcl, rv, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]

theorem pcl_f : pcl (rv I d) [(false, m1)] = true ↔ ¬ ext I m1 d := by
  classical
  simp only [pcl, rv, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq,
    decide_eq_false_iff_not]

theorem pcl_t : pcl (rv I d) [(true, m1)] = true ↔ ext I m1 d := by
  classical
  simp only [pcl, rv, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq,
    decide_eq_true_eq]

end PclLemmas

theorem pairCons_mem {ent : DC Con Rol → Bool} {m1 m2 : DC Con Rol} {c : PCl Con Rol}
    (hc : c ∈ pairCons ent m1 m2) :
    ∃ R a b, m1 = .ex R a ∧ m2 = .ex R b ∧ ent (.or (neg a) b) = true ∧
        c = [(false, m1), (true, m2)] := by
  unfold pairCons at hc
  split at hc
  · split_ifs at hc with h
    · simp only [List.mem_singleton] at hc; subst hc
      obtain ⟨rfl, -, h3⟩ := h
      exact ⟨_, _, _, rfl, rfl, h3, rfl⟩
    · simp at hc
  · simp at hc

theorem oneCons_mem {ent : DC Con Rol → Bool} {m : DC Con Rol} {c : PCl Con Rol}
    (hc : c ∈ oneCons ent m) : ∃ R a, m = .ex R a ∧ ent (neg a) = true ∧ c = [(false, m)] := by
  unfold oneCons at hc
  split at hc
  · split_ifs at hc with h
    · simp only [List.mem_singleton] at hc; exact ⟨_, _, rfl, h, hc⟩
    · simp at hc
  · simp at hc

theorem modalCons_sound {D : Type} (I : DI Con Rol D) (d : D) {ent : DC Con Rol → Bool}
    (hv : ∀ ψ, ent ψ = true → ∀ d, ext I ψ d) (Fo L : List (DC Con Rol)) :
    ∀ c ∈ modalCons ent Fo L, pcl (rv I d) c = true ∧ ∀ p ∈ c, p.2 ∈ L := by
  intro c hc
  simp only [modalCons, List.mem_flatMap, List.mem_append] at hc
  obtain ⟨m1, hm1, hc⟩ := hc
  rcases hc with hc | ⟨m2, hm2, hc⟩
  swap
  · replace hm2 := List.mem_of_mem_filter hm2
    obtain ⟨R, a, b, rfl, rfl, he, rfl⟩ := pairCons_mem hc
    refine ⟨(pcl_ft I d _ _).2 ?_, fun p hp => ?_⟩
    · rintro ⟨e, hr, ha⟩
      exact ⟨e, hr, ((hv _ he e).resolve_left (by rw [ext_neg]; exact not_not.2 ha))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
  · obtain ⟨R, a, rfl, he, rfl⟩ := oneCons_mem hc
    refine ⟨(pcl_f I d _).2 ?_, by simp [hm1]⟩
    rintro ⟨e, -, ha⟩; exact (ext_neg I a e).1 (hv _ he e) ha

/-- The largest number of atoms of one truth table. -/
def maxAtoms : ℕ := 18

/-- Signed atoms of a disjunction of literals (`none` for other formulas). -/
def lits : DC Con Rol → Option (List (Bool × DC Con Rol))
  | .bot => some []
  | .atom a => some [(true, .atom a)]
  | .natom a => some [(false, .atom a)]
  | .ex R c => some [(true, .ex R c)]
  | .all R c => some [(false, .ex R (neg c))]
  | .or c e => do return (← lits c) ++ (← lits e)
  | _ => none

/-- Drop facts with a pure literal on an atom outside `φ` (any sublist of
the facts is sound; this one keeps the truth tables small). -/
def pruneRound (Γ : List (DC Con Rol)) (φ : DC Con Rol) : List (DC Con Rol) :=
  let fa := atomsOf φ
  let all := Γ.filterMap lits
  -- a literal is matched by an opposite occurrence; for `∃` atoms, by any
  -- positive `∃` over the same role (monotonicity) or in `φ`
  let posEx : List (DR Rol) := (fa ++ all.flatten.filterMap (fun (b, m) => if b then some m else none)).filterMap
    fun m => match m with
      | .ex R _ => some R
      | _ => none
  Γ.filter fun γ =>
    match lits γ with
    | none => true
    | some ls => ls.all fun (b, m) => fa.contains m || all.any (fun l => l.contains (!b, m)) ||
        match b, m with
        | true, .ex _ _ => true
        | false, .ex R _ => posEx.contains R
        | _, _ => false

/-- Pure-literal rounds until nothing changes (at most `|Γ|` rounds). -/
def pruneIt (φ : DC Con Rol) : ℕ → List (DC Con Rol) → List (DC Con Rol)
  | 0, Γ => Γ
  | n + 1, Γ =>
    let Γ' := pruneRound Γ φ
    if Γ'.length = Γ.length then Γ' else pruneIt φ n Γ'

def pruneG (Γ : List (DC Con Rol)) (φ : DC Con Rol) : List (DC Con Rol) := pruneIt φ Γ.length Γ

theorem mem_pruneIt {φ : DC Con Rol} : ∀ (n : ℕ) {Γ : List (DC Con Rol)} {γ : DC Con Rol},
    γ ∈ pruneIt φ n Γ → γ ∈ Γ
  | 0, _, _, h => h
  | n + 1, Γ, γ, h => by
    simp only [pruneIt] at h
    split_ifs at h
    · exact List.mem_of_mem_filter h
    · exact List.mem_of_mem_filter (mem_pruneIt n h)

theorem mem_pruneG {Γ : List (DC Con Rol)} {φ γ : DC Con Rol} (h : γ ∈ pruneG Γ φ) : γ ∈ Γ :=
  mem_pruneIt _ h

/-- Validity of `φ` at every element of every interpretation where all of
`Γ` holds everywhere (sound, incomplete; `n` bounds the nesting). -/
def ent : ℕ → List (DC Con Rol) → DC Con Rol → Bool
  | 0, _, _ => false
  | n + 1, Γ, φ =>
    let G := pruneG Γ φ
    let L := (G.flatMap atomsOf ++ atomsOf φ).dedup
    if L.length > maxAtoms then false
    else
      let cons := modalCons (ent n Γ) (atomsOf φ) L
      allA L (fun _ => false) (fun σ => !(G.all (pv σ) && cons.all (pcl σ)) || pv σ φ)

theorem ent_sound : ∀ (n : ℕ) (Γ : List (DC Con Rol)) (φ : DC Con Rol), ent n Γ φ = true →
    ∀ (D : Type) (I : DI Con Rol D), (∀ γ ∈ Γ, ∀ d, ext I γ d) → ∀ d, ext I φ d := by
  intro n
  induction n with
  | zero => intro Γ φ h; simp [ent] at h
  | succ n ih =>
    intro Γ φ h D I hΓ d
    classical
    simp only [ent] at h
    split_ifs at h with hlen
    set G := pruneG Γ φ with hGdef
    have hGΓ : ∀ γ ∈ G, ∀ d, ext I γ d := fun γ hγ => hΓ γ (mem_pruneG hγ)
    set L := (G.flatMap atomsOf ++ atomsOf φ).dedup with hL
    set cons := modalCons (ent n Γ) (atomsOf φ) L
    -- the recursive test is valid
    have hv : ∀ ψ, ent n Γ ψ = true → ∀ d, ext I ψ d := fun ψ hψ => ih Γ ψ hψ D I hΓ
    have hms := modalCons_sound I d hv (atomsOf φ) L
    have hcons : ∀ c ∈ cons, pcl (rv I d) c = true := fun c hc => (hms c hc).1
    have hf := allA_sound _ L (fun _ => false) h
      (fun m => if m ∈ L then rv I d m else false) (fun m hm => by simp [hm])
    set τ := fun m => if m ∈ L then rv I d m else false
    have hτ : ∀ m ∈ L, τ m = rv I d m := fun m hm => by simp [τ, hm]
    have hpv : ∀ c, (∀ m ∈ atomsOf c, m ∈ L) → pv τ c = pv (rv I d) c :=
      fun c hc => pv_congr _ _ c (fun m hm => hτ m (hc m hm))
    have hΓL : ∀ γ ∈ G, ∀ m ∈ atomsOf γ, m ∈ L := fun γ hγ m hm =>
      List.mem_dedup.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨γ, hγ, hm⟩))
    have hφL : ∀ m ∈ atomsOf φ, m ∈ L := fun m hm =>
      List.mem_dedup.2 (List.mem_append_right _ hm)
    have hconsL : ∀ c ∈ cons, ∀ p ∈ c, p.2 ∈ L := fun c hc => (hms c hc).2
    have hG : (G.all (pv τ) && cons.all (pcl τ)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun γ hγ => ?_, fun c hc => ?_⟩
      · rw [hpv γ (hΓL γ hγ)]; exact (pv_rv I d γ).2 (hGΓ γ hγ d)
      · have := hcons c hc
        simp only [pcl, List.any_eq_true] at this ⊢
        obtain ⟨p, hp, hq⟩ := this
        exact ⟨p, hp, by rw [hτ _ (hconsL c hc p hp)]; exact hq⟩
    simp only [hG, Bool.not_true, Bool.false_or] at hf
    rw [hpv φ hφL] at hf
    exact (pv_rv I d φ).1 hf

/-! ## Clauses as formulas at `x` -/

def disj : List (DC Con Rol) → DC Con Rol
  | [] => .bot
  | [c] => c
  | c :: cs => .or c (disj cs)

def conj : List (DC Con Rol) → DC Con Rol
  | [] => .top
  | [c] => c
  | c :: cs => .and c (conj cs)

theorem ext_disj {D : Type} (I : DI Con Rol D) (d : D) :
    ∀ L : List (DC Con Rol), ext I (disj L) d ↔ ∃ c ∈ L, ext I c d
  | [] => by simp [disj, ext]
  | [c] => by simp [disj]
  | c :: c' :: cs => by
    have := ext_disj I d (c' :: cs)
    simp only [disj] at this ⊢
    simp only [ext, this, List.mem_cons, exists_eq_or_imp]

theorem ext_conj {D : Type} (I : DI Con Rol D) (d : D) :
    ∀ L : List (DC Con Rol), ext I (conj L) d ↔ ∀ c ∈ L, ext I c d
  | [] => by simp [conj, ext]
  | [c] => by simp [conj]
  | c :: c' :: cs => by
    have := ext_conj I d (c' :: cs)
    simp only [conj] at this ⊢
    simp only [ext, this, List.mem_cons, forall_eq_or_imp]

def cxOf : OA F Con Rol → Option Con
  | .cx s => some s
  | _ => none

def cnZ (j : ℕ) : OA F Con Rol → Option Con
  | .cn s (.z k) => if k = j then some s else none
  | _ => none

def roleOf : OA F Con Rol → Option (DR Rol × OT F)
  | .out r t => some (.nm r, t)
  | .inn r t => some (.iv r, t)
  | _ => none

/-- The DL reading of a clause interpretation. -/
def dI {D : Type} (J : Interp F Con Rol D) : DI Con Rol D := ⟨J.conc, J.role⟩

theorem holds_role {D : Type} (J : Interp F Con Rol D) (d : D) (e : ℕ → D) {a : OA F Con Rol}
    {R : DR Rol} {t : OT F} (h : roleOf a = some (R, t)) :
    holdsO J d e a ↔ evalR (dI J) R d (evalO J d e t) := by
  cases a with
  | out r t' => simp only [roleOf, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | inn r t' => simp only [roleOf, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cx _ => simp [roleOf] at h
  | cn _ _ => simp [roleOf] at h

/-- A clause over `x` and at most one neighbour `z_j` joined by one role atom. -/
structure Shape (Con Rol : Type) where
  bx : List Con
  hx : List Con
  g : Option (DR Rol × ℕ × List Con × List Con)

def isCx (a : OA F Con Rol) : Bool := (cxOf a).isSome

def shapeOf (oc : OClause F Con Rol) : Option (Shape Con Rol) :=
  if oc.body.all isCx && oc.head.all isCx then
    some ⟨oc.body.filterMap cxOf, oc.head.filterMap cxOf, none⟩
  else
    match oc.body.filterMap roleOf with
    | [(R, .z j)] =>
      if oc.body.all (fun a => isCx a || (roleOf a).isSome || (cnZ j a).isSome) &&
          oc.head.all (fun a => isCx a || (cnZ j a).isSome) then
        some ⟨oc.body.filterMap cxOf, oc.head.filterMap cxOf,
          some (R, j, oc.body.filterMap (cnZ j), oc.head.filterMap (cnZ j))⟩
      else none
    | _ => none

/-- The formula at `x` of a clause, definers read by `κ`. -/
def form (κ : Con → DC Con Rol) (x : Shape Con Rol) : DC Con Rol :=
  disj (x.bx.map (fun s => neg (κ s)) ++ x.hx.map κ ++
    match x.g with
    | none => []
    | some (R, _, bz, hz) => [.all R (disj (bz.map (fun s => neg (κ s)) ++ hz.map κ))])

section ShapeSem

variable {D : Type} (J : Interp F Con Rol D) (I : DI Con Rol D) (κ : Con → DC Con Rol)

theorem holds_cx {d : D} {e : ℕ → D} {a : OA F Con Rol} {s : Con} (h : cxOf a = some s) :
    holdsO J d e a ↔ J.conc s d := by
  cases a <;> simp [cxOf] at h; subst h; rfl

theorem holds_cnZ {d : D} {e : ℕ → D} {j : ℕ} {a : OA F Con Rol} {s : Con} (h : cnZ j a = some s) :
    holdsO J d e a ↔ J.conc s (e j) := by
  cases a with
  | cn s' t =>
    cases t with
    | z k => simp only [cnZ] at h; split_ifs at h with hk; simp at h; subst h; subst hk; rfl
    | f _ => simp [cnZ] at h
  | _ => simp [cnZ] at h

theorem body_all_x {d : D} {e : ℕ → D} (L : List (OA F Con Rol)) (hL : L.all isCx = true) :
    (∀ a ∈ L, holdsO J d e a) ↔ ∀ s ∈ L.filterMap cxOf, J.conc s d := by
  simp only [List.all_eq_true] at hL
  constructor
  · intro h s hs
    obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
    exact (holds_cx J has).1 (h a ha)
  · intro h a ha
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hL a ha)
    exact (holds_cx J hs).2 (h s (List.mem_filterMap.2 ⟨a, ha, hs⟩))

theorem head_any_x {d : D} {e : ℕ → D} (L : List (OA F Con Rol)) (hL : L.all isCx = true) :
    (∃ a ∈ L, holdsO J d e a) ↔ ∃ s ∈ L.filterMap cxOf, J.conc s d := by
  simp only [List.all_eq_true] at hL
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hL a ha)
    exact ⟨s, List.mem_filterMap.2 ⟨a, ha, hs⟩, (holds_cx J hs).1 h⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
    exact ⟨a, ha, (holds_cx J has).2 h⟩

theorem body_all_g {d : D} {e : ℕ → D} {j : ℕ} {R : DR Rol} (L : List (OA F Con Rol))
    (hr : L.filterMap roleOf = [(R, .z j)])
    (hL : L.all (fun a => isCx a || (roleOf a).isSome || (cnZ j a).isSome) = true) :
    (∀ a ∈ L, holdsO J d e a) ↔ (∀ s ∈ L.filterMap cxOf, J.conc s d) ∧
      evalR (dI J) R d (e j) ∧ ∀ s ∈ L.filterMap (cnZ j), J.conc s (e j) := by
  simp only [List.all_eq_true, Bool.or_eq_true] at hL
  have hmemr : ∀ a ∈ L, ∀ p, roleOf a = some p → p = (R, .z j) := by
    intro a ha p hp
    have : p ∈ L.filterMap roleOf := List.mem_filterMap.2 ⟨a, ha, hp⟩
    rw [hr] at this; simpa using this
  constructor
  · intro h
    refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
    · obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
      exact (holds_cx J has).1 (h a ha)
    · have : (R, OT.z j) ∈ L.filterMap roleOf := by rw [hr]; simp
      obtain ⟨a, ha, har⟩ := List.mem_filterMap.1 this
      exact (holds_role J d e har).1 (h a ha)
    · obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
      exact (holds_cnZ J has).1 (h a ha)
  · rintro ⟨h1, h2, h3⟩ a ha
    rcases hL a ha with (h | h) | h
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
      exact (holds_cx J hs).2 (h1 s (List.mem_filterMap.2 ⟨a, ha, hs⟩))
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
      have := hmemr a ha p hp; subst this
      exact (holds_role J d e hp).2 h2
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
      exact (holds_cnZ J hs).2 (h3 s (List.mem_filterMap.2 ⟨a, ha, hs⟩))

theorem head_any_g {d : D} {e : ℕ → D} {j : ℕ} (L : List (OA F Con Rol))
    (hL : L.all (fun a => isCx a || (cnZ j a).isSome) = true) :
    (∃ a ∈ L, holdsO J d e a) ↔ (∃ s ∈ L.filterMap cxOf, J.conc s d) ∨
      ∃ s ∈ L.filterMap (cnZ j), J.conc s (e j) := by
  simp only [List.all_eq_true, Bool.or_eq_true] at hL
  constructor
  · rintro ⟨a, ha, h⟩
    rcases hL a ha with h' | h'
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h'
      exact Or.inl ⟨s, List.mem_filterMap.2 ⟨a, ha, hs⟩, (holds_cx J hs).1 h⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h'
      exact Or.inr ⟨s, List.mem_filterMap.2 ⟨a, ha, hs⟩, (holds_cnZ J hs).1 h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
      exact ⟨a, ha, (holds_cx J has).2 h⟩
    · obtain ⟨a, ha, has⟩ := List.mem_filterMap.1 hs
      exact ⟨a, ha, (holds_cnZ J has).2 h⟩

/-- A clause of a recognised shape holds iff its formula holds everywhere. -/
theorem shape_iff {oc : OClause F Con Rol} {x : Shape Con Rol} (hx : shapeOf oc = some x)
    (hJ : ∀ s d, J.conc s d ↔ ext I (κ s) d) (hR : J.role = I.role) :
    (∀ (d : D) (e : ℕ → D), (∀ a ∈ oc.body, holdsO J d e a) → ∃ a ∈ oc.head, holdsO J d e a) ↔
      ∀ d, ext I (form κ x) d := by
  classical
  have hev : ∀ R d e, evalR (dI J) R d e ↔ evalR I R d e := by
    intro R d e; cases R <;> simp [evalR, dI, hR]
  unfold shapeOf at hx
  split_ifs at hx with h0
  · simp only [Option.some.injEq] at hx; subst hx
    simp only [Bool.and_eq_true] at h0
    simp only [form, List.append_nil, ext_disj, List.mem_append, List.mem_map]
    constructor
    · intro h d
      by_contra hn
      push Not at hn
      have hb : ∀ s ∈ oc.body.filterMap cxOf, J.conc s d := fun s hs =>
        (hJ s d).2 (by
          have := hn _ (Or.inl ⟨s, hs, rfl⟩); rw [ext_neg] at this; exact not_not.1 this)
      obtain ⟨s, hs, hh⟩ := (head_any_x J oc.head h0.2 (e := fun _ => d)).1
        (h d (fun _ => d) ((body_all_x J oc.body h0.1).2 hb))
      exact hn _ (Or.inr ⟨s, hs, rfl⟩) ((hJ s d).1 hh)
    · intro h d e hb
      have hb' := (body_all_x J oc.body h0.1 (e := e)).1 hb
      obtain ⟨c, hc, hcd⟩ := h d
      refine (head_any_x J oc.head h0.2).2 ?_
      rcases hc with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact absurd ((hJ s d).1 (hb' s hs)) ((ext_neg I _ d).1 hcd)
      · exact ⟨s, hs, (hJ s d).2 hcd⟩
  · split at hx
    · rename_i R j hr
      split_ifs at hx with h1
      · simp only [Option.some.injEq] at hx; subst hx
        simp only [Bool.and_eq_true] at h1
        simp only [form, ext_disj, List.mem_append, List.mem_map, List.mem_singleton]
        constructor
        · intro h d
          by_contra hn
          push Not at hn
          have hb : ∀ s ∈ oc.body.filterMap cxOf, J.conc s d := fun s hs =>
            (hJ s d).2 (by
              have := hn _ (Or.inl (Or.inl ⟨s, hs, rfl⟩)); rw [ext_neg] at this
              exact not_not.1 this)
          have hall := hn _ (Or.inr rfl)
          simp only [ext, ext_disj, List.mem_append, List.mem_map, not_forall] at hall
          obtain ⟨e', hre, hall⟩ := hall
          push Not at hall
          have hbz : ∀ s ∈ oc.body.filterMap (cnZ j), J.conc s e' := fun s hs =>
            (hJ s e').2 (by
              have := hall _ (Or.inl ⟨s, hs, rfl⟩); rw [ext_neg] at this; exact not_not.1 this)
          replace hre := (hev _ _ _).2 hre
          rcases (head_any_g J oc.head h1.2 (e := fun _ => e')).1
            (h d (fun _ => e') ((body_all_g J oc.body hr h1.1).2 ⟨hb, hre, hbz⟩)) with
            ⟨s, hs, hh⟩ | ⟨s, hs, hh⟩
          · exact hn _ (Or.inl (Or.inr ⟨s, hs, rfl⟩)) ((hJ s d).1 hh)
          · exact hall _ (Or.inr ⟨s, hs, rfl⟩) ((hJ s e').1 hh)
        · intro h d e hb
          obtain ⟨hb1, hb2, hb3⟩ := (body_all_g J oc.body hr h1.1 (e := e)).1 hb
          refine (head_any_g J oc.head h1.2).2 ?_
          obtain ⟨c, hc, hcd⟩ := h d
          rcases hc with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | rfl
          · exact absurd ((hJ s d).1 (hb1 s hs)) ((ext_neg I _ d).1 hcd)
          · exact Or.inl ⟨s, hs, (hJ s d).2 hcd⟩
          · replace hb2 := (hev _ _ _).1 hb2
            have := hcd (e j) hb2
            rw [ext_disj] at this
            obtain ⟨c, hc, hce⟩ := this
            simp only [List.mem_append, List.mem_map] at hc
            rcases hc with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact absurd ((hJ s _).1 (hb3 s hs)) ((ext_neg I _ _).1 hce)
            · exact Or.inr ⟨s, hs, (hJ s _).2 hce⟩
    · simp at hx

end ShapeSem

/-! ## Skolem clauses, role clauses, facts -/

/-- `Q(x) → R(x, f(x))`. -/
def skHead (oc : OClause F Con Rol) : Option (Con × DR Rol × F) :=
  match oc.body, oc.head with
  | [.cx s], [a] =>
    match roleOf a with
    | some (R, .f g) => some (s, R, g)
    | _ => none
  | _, _ => none

/-- `Q(x) → P(f(x))`. -/
def skConc (oc : OClause F Con Rol) : Option (Con × Con × F) :=
  match oc.body, oc.head with
  | [.cx s], [.cn P (.f g)] => some (s, P, g)
  | _, _ => none

/-- `R(x, z_j) → T(x, z_j)` (either role atom may be an inverse). -/
def rinc (oc : OClause F Con Rol) : Option (DR Rol × DR Rol) :=
  match oc.body, oc.head with
  | [a], [b] =>
    match roleOf a, roleOf b with
    | some (R, .z j), some (T, .z k) => if j = k then some (R, T) else none
    | _, _ => none
  | _, _ => none

theorem skHead_spec {oc : OClause F Con Rol} {s : Con} {R : DR Rol} {g : F}
    (h : skHead oc = some (s, R, g)) :
    ∃ a, oc.body = [.cx s] ∧ oc.head = [a] ∧ roleOf a = some (R, .f g) := by
  unfold skHead at h
  split at h
  · rename_i s' a hb hh
    split at h
    · rename_i R' g' hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a, hb, hh, hr⟩
    · simp at h
  · simp at h

theorem skConc_spec {oc : OClause F Con Rol} {s P : Con} {g : F}
    (h : skConc oc = some (s, P, g)) : oc.body = [.cx s] ∧ oc.head = [.cn P (.f g)] := by
  unfold skConc at h
  split at h
  · rename_i s' P' g' hb hh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hb, hh⟩
  · simp at h

theorem rinc_spec {oc : OClause F Con Rol} {R T : DR Rol} (h : rinc oc = some (R, T)) :
    ∃ a b j, oc.body = [a] ∧ oc.head = [b] ∧ roleOf a = some (R, .z j) ∧
      roleOf b = some (T, .z j) := by
  unfold rinc at h
  split at h
  · rename_i a b hb hh
    split at h
    · rename_i R' j T' k hra hrb
      split_ifs at h with hjk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hjk
      exact ⟨a, b, j, hb, hh, hra, hrb⟩
    · simp at h
  · simp at h

/-- Where a fact for the completeness check comes from. -/
inductive FSrc where
  | cl : ℕ → FSrc
  | sk : ℕ → List ℕ → FSrc
  /-- an earlier derived lemma -/
  | lem : ℕ → FSrc

variable [DecidableEq F]

def skPs (O : Array (OClause F Con Rol)) (s : Con) (g : F) (js : List ℕ) : List Con :=
  js.filterMap fun j =>
    match O[j]? >>= skConc with
    | some (s', P, g') => if s' = s ∧ g' = g then some P else none
    | none => none

/-- A formula true at every element of every model of `O`. -/
def factOf (O : Array (OClause F Con Rol)) : FSrc → Option (DC Con Rol)
  | .cl i =>
    match O[i]? with
    | some oc => (shapeOf oc).map (form .atom)
    | none => none
  | .sk i js =>
    match O[i]? >>= skHead with
    | some (s, R, g) => some (.or (.natom s) (.ex R (conj ((skPs O s g js).map .atom))))
    | none => none
  | .lem _ => none

theorem model_mem {D : Type} {J : Interp F Con Rol D} {O : Array (OClause F Con Rol)}
    (hJ : Model J O.toList) {i : ℕ} {oc : OClause F Con Rol} (h : O[i]? = some oc) :
    ∀ (d : D) (e : ℕ → D), (∀ a ∈ oc.body, holdsO J d e a) → ∃ a ∈ oc.head, holdsO J d e a :=
  hJ oc (by
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
    exact Array.mem_toList_iff.2 (Array.getElem_mem hi))

theorem factOf_sound {D : Type} {J : Interp F Con Rol D} {O : Array (OClause F Con Rol)}
    (hJ : Model J O.toList) {src : FSrc} {φ : DC Con Rol} (h : factOf O src = some φ) :
    ∀ d, ext (dI J) φ d := by
  cases src with
  | cl i =>
    simp only [factOf] at h
    split at h
    · rename_i oc hoc
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (shape_iff J (dI J) .atom hx (fun s d => Iff.rfl) rfl).1 (model_mem hJ hoc)
    · simp at h
  | sk i js =>
    simp only [factOf] at h
    split at h
    · rename_i s R g hsk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨oc, hoc, hsk⟩ := Option.bind_eq_some_iff.1 hsk
      obtain ⟨a, hb, hh, hr⟩ := skHead_spec hsk
      intro d
      by_cases hs : J.conc s d
      · right
        refine ⟨J.fn g d, ?_, ?_⟩
        · obtain ⟨a', ha', hh'⟩ := model_mem hJ hoc d (fun _ => d) (by rw [hb]; simpa [holdsO] using hs)
          rw [hh, List.mem_singleton] at ha'; subst ha'
          exact (holds_role J d _ hr).1 hh'
        · rw [ext_conj]
          intro c hc
          obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
          obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hP
          split at hj
          · rename_i s' P' g' hj'
            split_ifs at hj with hsg
            simp only [Option.some.injEq] at hj; subst hj
            obtain ⟨rfl, rfl⟩ := hsg
            obtain ⟨oc', hoc', hc'⟩ := Option.bind_eq_some_iff.1 hj'
            obtain ⟨hb', hh'⟩ := skConc_spec hc'
            obtain ⟨a', ha', hh''⟩ := model_mem hJ hoc' d (fun _ => d)
              (by rw [hb']; simpa [holdsO] using hs)
            rw [hh', List.mem_singleton] at ha'; subst ha'
            exact hh''
          · simp at hj
      · left; exact hs
    · simp at h
  | lem _ => simp [factOf] at h

/-! ## The check -/

/-- The DL reading of a symbol: a definer's concept, a name itself. -/
def psiC (psi : Con → Option (DC Con Rol)) (s : Con) : DC Con Rol := (psi s).getD (.atom s)

def axF (S : Array (GAx Con Rol)) (ks : List ℕ) : List (DC Con Rol) :=
  ks.filterMap fun k =>
    match S[k]? with
    | some (GAx.sub c e) => some (axForm c e)
    | _ => none

def roleMatch (R T R' T' : DR Rol) : Bool := (R' = R ∧ T' = T) || (R' = R.inv ∧ T' = T.inv)

def rsubIn (S : Array (GAx Con Rol)) (ks : List ℕ) (R T : DR Rol) : Bool :=
  ks.any fun k =>
    match S[k]? with
    | some (GAx.rsub R' T') => roleMatch R T R' T'
    | _ => false

/-- Input of the frontend check: source, clauses, and untrusted hints. -/
structure FIn (F Con Rol : Type) where
  S : Array (GAx Con Rol)
  O : Array (OClause F Con Rol)
  /-- the DL concept of each definer -/
  psi : Con → Option (DC Con Rol)
  /-- the owner `Q`, role `R` and filler `G` of each Skolem function -/
  owner : F → Option (Con × DR Rol × DC Con Rol)
  /-- per clause: the source axioms that justify it -/
  shint : Array (List ℕ)
  /-- per source axiom: the facts that entail it -/
  chint : Array (List FSrc)
  fuel : ℕ
  /-- role pairs `(s, r)` whose missing inverse bridge `r(x,y) → s(y,x)` is
  restored by enlarging `s` with the converse of `r` (pruned dead bridges) -/
  pru : List (Rol × Rol) := []
  /-- per clause and per axiom: the nesting bound of `ent` (default `fuel`) -/
  sfuel : Array ℕ := #[]
  cfuel : Array ℕ := #[]
  /-- derived lemmas: formula, sources (facts and earlier lemmas), bound -/
  lem : Array (DC Con Rol × List FSrc × ℕ) := #[]

variable (fi : FIn F Con Rol)

def ownerOK (s : Con) (R : DR Rol) (g : F) : Option (DC Con Rol) :=
  match fi.owner g with
  | some (s', R', G) =>
    if s' = s ∧ R' = R ∧ ent fi.fuel [] (.or (neg (psiC fi.psi s)) (.ex R G)) = true then some G
    else none
  | none => none

def clauseOK (i : ℕ) (oc : OClause F Con Rol) : Bool :=
  let ks := fi.shint[i]?.getD []
  match shapeOf oc with
  | some x => ent (fi.sfuel[i]?.getD fi.fuel) (axF fi.S ks) (form (psiC fi.psi) x)
  | none =>
    match skHead oc with
    | some (s, R, g) => (ownerOK fi s R g).isSome
    | none =>
      match skConc oc with
      | some (s, P, g) =>
        match fi.owner g with
        | some (_, R, _) =>
          match ownerOK fi s R g with
          | some G => ent fi.fuel [] (.or (neg G) (psiC fi.psi P))
          | none => false
        | none => false
      | none =>
        match rinc oc with
        | some (R, T) => rsubIn fi.S ks R T
        | none => false

/-- Facts and lemmas. -/
def factL (src : FSrc) : Option (DC Con Rol) :=
  match src with
  | .lem j => (fi.lem[j]?).map (·.1)
  | src => factOf fi.O src

/-- Every lemma follows from facts and earlier lemmas. -/
def lemOK : Bool :=
  (List.range fi.lem.size).all fun j =>
    match fi.lem[j]? with
    | some (φ, srcs, n) =>
      srcs.all (fun s => match s with | .lem j' => decide (j' < j) | _ => true) &&
        ent n (srcs.filterMap (factL fi)) φ
    | none => false

def DR.sym : DR Rol → Rol
  | .nm r => r
  | .iv r => r

def axiomOK (k : ℕ) (ax : GAx Con Rol) : Bool :=
  let hs := fi.chint[k]?.getD []
  match ax with
  | .sub c e => ent (fi.cfuel[k]?.getD fi.fuel) (hs.filterMap (factL fi)) (axForm c e)
  | .rsub R T => (hs.any fun h =>
      match h with
      | .cl i =>
        match fi.O[i]? >>= rinc with
        | some (R', T') => roleMatch R T R' T'
        | none => false
      | .sk _ _ => false
      | .lem _ => false) ||
    fi.pru.any fun p => roleMatch R T (.nm p.2) (.iv p.1)

/-- An inclusion `a ⊑ c` between two enlarged roles whose partners are
included too (the clause itself for symmetric roles, enlarged with their own
converse). -/
def incPru (a c : Rol) : Bool :=
  fi.pru.any fun p => p.1 == a && fi.pru.any fun q => q.1 == c &&
    ((p.2 == a && q.2 == c) || fi.O.toList.any (fun o => rinc o == some (.nm p.2, .nm q.2)))

/-- A clause that reads an enlarged role is a bridge into its partner, or an
inclusion into an enlarged role whose partner includes the reader's partner. -/
def bridgeOK (oc : OClause F Con Rol) : Bool :=
  match rinc oc with
  | some (R, T) => (fi.pru.any fun p =>
      (R = .nm p.1 ∧ T = .iv p.2) || (R = .iv p.1 ∧ T = .nm p.2)) ||
    (match R, T with
      | .nm a, .nm c => incPru fi a c
      | _, _ => false)
  | none => false

def readsPru (oc : OClause F Con Rol) : Bool :=
  oc.body.any fun a =>
    match roleOf a with
    | some (R, _) => fi.pru.any (·.1 = R.sym)
    | none => false

/-- Each enlarged role has one partner, consistent in both directions, and
only bridges into the partner read it. -/
def pruOK : Bool :=
  (fi.pru.all fun p => fi.pru.all fun q =>
    (q.1 ≠ p.1 || q.2 = p.2) && (q.1 ≠ p.2 || q.2 = p.1)) &&
  fi.O.toList.all fun oc => !readsPru fi oc || bridgeOK fi oc

def frontOK : Bool :=
  (List.range fi.O.size).all (fun i => match fi.O[i]? with
    | some oc => clauseOK fi i oc
    | none => false) &&
  (List.range fi.S.size).all (fun k => match fi.S[k]? with
    | some ax => axiomOK fi k ax
    | none => false) &&
  pruOK fi && lemOK fi

theorem frontOK_clauses (h : frontOK fi = true) {oc : OClause F Con Rol} (hoc : oc ∈ fi.O.toList) :
    ∃ i, clauseOK fi i oc = true := by
  simp only [frontOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hoc
  simp only [Array.length_toList] at hi
  have := h.1.1.1 i hi
  rw [show fi.O[i]? = some oc by rw [Array.getElem?_eq_getElem hi]; simp [← hget]] at this
  exact ⟨i, this⟩

theorem frontOK_axioms (h : frontOK fi = true) {ax : GAx Con Rol} (hax : ax ∈ fi.S.toList) :
    ∃ k, axiomOK fi k ax = true := by
  simp only [frontOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hax
  simp only [Array.length_toList] at hk
  have := h.1.1.2 k hk
  rw [show fi.S[k]? = some ax by rw [Array.getElem?_eq_getElem hk]; simp [← hget]] at this
  exact ⟨k, this⟩

/-! ## Completeness: a model of the clauses is a model of the source -/

/-- The clause interpretation with the enlarged roles. -/
def enl {D : Type} (pru : List (Rol × Rol)) (J : Interp F Con Rol D) : Interp F Con Rol D :=
  ⟨J.conc, fun ρ d e => J.role ρ d e ∨ ∃ r, (ρ, r) ∈ pru ∧ J.role r e d, J.fn⟩

theorem holds_mono {D : Type} (pru : List (Rol × Rol)) (J : Interp F Con Rol D) {d : D} {e : ℕ → D}
    (a : OA F Con Rol) (h : holdsO J d e a) : holdsO (enl pru J) d e a := by
  cases a <;> simp only [holdsO, enl, evalO] at h ⊢ <;> first | exact h | exact Or.inl h

theorem holds_same {D : Type} (pru : List (Rol × Rol)) (J : Interp F Con Rol D) {d : D} {e : ℕ → D}
    (a : OA F Con Rol) (h : ∀ p, roleOf a = some p → ∀ q ∈ pru, q.1 ≠ p.1.sym) :
    holdsO (enl pru J) d e a ↔ holdsO J d e a := by
  cases a with
  | cx _ => rfl
  | cn _ _ => rfl
  | out r t =>
    have := h _ rfl
    simp only [holdsO, enl, evalO]
    constructor
    · rintro (h' | ⟨r', hr', -⟩)
      · exact h'
      · exact absurd rfl (this _ hr')
    · exact Or.inl
  | inn r t =>
    have := h _ rfl
    simp only [holdsO, enl, evalO]
    constructor
    · rintro (h' | ⟨r', hr', -⟩)
      · exact h'
      · exact absurd rfl (this _ hr')
    · exact Or.inl

theorem pru_unique (h : pruOK fi = true) {p q : Rol × Rol} (hp : p ∈ fi.pru) (hq : q ∈ fi.pru) :
    (q.1 = p.1 → q.2 = p.2) ∧ (q.1 = p.2 → q.2 = p.1) := by
  simp only [pruOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have := h.1 p hp q hq
  exact ⟨fun h1 => this.1.resolve_left (not_not.2 h1), fun h1 => this.2.resolve_left (not_not.2 h1)⟩

theorem rinc_apply {D : Type} {J : Interp F Con Rol D} (hJ : Model J fi.O.toList) {o : OClause F Con Rol}
    (ho : o ∈ fi.O.toList) {R T : Rol} (h : rinc o = some (.nm R, .nm T)) {d e : D} (hR : J.role R d e) :
    J.role T d e := by
  obtain ⟨a, b, j, hbd, hhd, hra, hrb⟩ := rinc_spec h
  obtain ⟨b', hb', hh'⟩ := hJ o ho d (fun _ => e) (by
    rw [hbd, List.forall_mem_singleton, holds_role J d _ hra]; exact hR)
  rw [hhd, List.mem_singleton] at hb'; subst hb'
  exact (holds_role J d _ hrb).1 hh'

theorem model_enl (h : pruOK fi = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : Model J fi.O.toList) : Model (enl fi.pru J) fi.O.toList := by
  intro oc hoc d e hb
  have hcl := hJ oc hoc d e
  have hall : (!readsPru fi oc || bridgeOK fi oc) = true := by
    simp only [pruOK, Bool.and_eq_true, List.all_eq_true] at h
    exact h.2 oc hoc
  by_cases hr : readsPru fi oc = true
  · simp only [hr, Bool.not_true, Bool.false_or] at hall
    simp only [bridgeOK] at hall
    split at hall
    · rename_i R T hri
      obtain ⟨a, b, j, hbd, hhd, hra, hrb⟩ := rinc_spec hri
      rcases Bool.or_eq_true_iff.1 hall with hall | hinc
      swap
      · -- an inclusion between enlarged roles
        split at hinc
        · rename_i ra rc
          simp only [incPru, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hinc
          obtain ⟨p, hp, rfl, q, hq, rfl, hpq⟩ := hinc
          rw [hbd, List.forall_mem_singleton] at hb
          rw [hhd]
          refine ⟨b, List.mem_singleton_self _, ?_⟩
          have hbody := (holds_role (enl fi.pru J) d e hra).1 hb
          rw [holds_role (enl fi.pru J) d e hrb]
          simp only [evalR, dI, enl, evalO] at hbody ⊢
          rcases hbody with h1 | ⟨r', hr', h2⟩
          · obtain ⟨b', hb', hh'⟩ := hcl (by rw [hbd, List.forall_mem_singleton]; exact (holds_role J d e hra).2 h1)
            rw [hhd, List.mem_singleton] at hb'; subst hb'
            exact Or.inl ((holds_role J d e hrb).1 hh')
          · have := (pru_unique fi h hp hr').1 rfl
            simp only at this; subst this
            refine Or.inr ⟨q.2, hq, ?_⟩
            rcases hpq with ⟨h3, h4⟩ | hO
            · -- the clause itself, read at the other end
              rw [h3] at h2
              rw [h4]
              obtain ⟨b', hb', hh'⟩ := hJ oc hoc (e j) (fun _ => d) (by
                rw [hbd, List.forall_mem_singleton, holds_role J _ _ hra]; exact h2)
              rw [hhd, List.mem_singleton] at hb'; subst hb'
              exact (holds_role J _ _ hrb).1 hh'
            · obtain ⟨o, ho, hro⟩ := hO
              exact rinc_apply fi hJ ho hro h2
        · cases hinc
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hall
      rw [hbd, List.forall_mem_singleton] at hb
      rw [hhd]
      refine ⟨b, List.mem_singleton_self _, ?_⟩
      have hbody := (holds_role (enl fi.pru J) d e hra).1 hb
      rw [holds_role (enl fi.pru J) d e hrb]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hpe
      rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [evalR, dI, enl, evalO] at hbody ⊢
        rcases hbody with h1 | ⟨r', hr', h2⟩
        · obtain ⟨b', hb', hh'⟩ := hcl (by rw [hbd, List.forall_mem_singleton]; exact (holds_role J d e hra).2 h1)
          rw [hhd, List.mem_singleton] at hb'; subst hb'
          have := (holds_role J d e hrb).1 hh'
          exact Or.inl this
        · have := (pru_unique fi h hp hr').1 rfl
          simp only at this; subst this
          exact Or.inl h2
      · simp only [evalR, dI, enl, evalO] at hbody ⊢
        rcases hbody with h1 | ⟨r', hr', h2⟩
        · obtain ⟨b', hb', hh'⟩ := hcl (by rw [hbd, List.forall_mem_singleton]; exact (holds_role J d e hra).2 h1)
          rw [hhd, List.mem_singleton] at hb'; subst hb'
          have := (holds_role J d e hrb).1 hh'
          exact Or.inl this
        · have := (pru_unique fi h hp hr').1 rfl
          simp only at this; subst this
          exact Or.inl h2
    · simp at hall
  · have hsame : ∀ a ∈ oc.body, holdsO (enl fi.pru J) d e a ↔ holdsO J d e a := by
      intro a ha
      refine holds_same fi.pru J a (fun p hp q hq hqe => hr ?_)
      simp only [readsPru, List.any_eq_true]
      exact ⟨a, ha, by rw [hp]; exact List.any_eq_true.2 ⟨q, hq, by simp [hqe]⟩⟩
    obtain ⟨a, ha, hh⟩ := hcl (fun a ha => (hsame a ha).1 (hb a ha))
    exact ⟨a, ha, holds_mono fi.pru J a hh⟩

theorem lem_valid (hl : lemOK fi = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : Model J fi.O.toList) :
    ∀ (j : ℕ) (φ : DC Con Rol) (srcs : List FSrc) (n : ℕ), fi.lem[j]? = some (φ, srcs, n) →
      ∀ d, ext (dI J) φ d := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro φ srcs n hj
    simp only [lemOK, List.all_eq_true, List.mem_range] at hl
    have hjlt : j < fi.lem.size := (Array.getElem?_eq_some_iff.1 hj).1
    have := hl j hjlt
    rw [hj] at this
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨hord, he⟩ := this
    refine ent_sound _ _ _ he D _ ?_
    intro γ hγ
    obtain ⟨src, hsrc, hs⟩ := List.mem_filterMap.1 hγ
    cases src with
    | lem j' =>
      have hlt : j' < j := by simpa using hord _ hsrc
      simp only [factL] at hs
      obtain ⟨⟨φ', srcs', n'⟩, hj', rfl⟩ := Option.map_eq_some_iff.1 hs
      exact ih j' hlt φ' srcs' n' hj'
    | cl i => exact factOf_sound hJ (by simpa [factL] using hs)
    | sk i js => exact factOf_sound hJ (by simpa [factL] using hs)

theorem factL_sound (hl : lemOK fi = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : Model J fi.O.toList) {src : FSrc} {φ : DC Con Rol} (h : factL fi src = some φ) :
    ∀ d, ext (dI J) φ d := by
  cases src with
  | lem j =>
    simp only [factL] at h
    obtain ⟨⟨φ', srcs', n'⟩, hj', rfl⟩ := Option.map_eq_some_iff.1 h
    exact lem_valid fi hl hJ j φ' srcs' n' hj'
  | cl i => exact factOf_sound hJ (by simpa [factL] using h)
  | sk i js => exact factOf_sound hJ (by simpa [factL] using h)

theorem dmodel_of_model (h : frontOK fi = true) {D : Type} {J : Interp F Con Rol D}
    (hJ0 : Model J fi.O.toList) : DModel (dI (enl fi.pru J)) fi.S.toList := by
  have hpru : pruOK fi = true := by
    simp only [frontOK, Bool.and_eq_true] at h; exact h.1.2
  have hlem : lemOK fi = true := by
    simp only [frontOK, Bool.and_eq_true] at h; exact h.2
  have hJ := model_enl fi hpru hJ0
  intro ax hax
  obtain ⟨k, hk⟩ := frontOK_axioms fi h hax
  cases ax with
  | sub c e =>
    simp only [axiomOK] at hk
    refine (axForm_iff _ c e).1 (ent_sound _ _ _ hk D _ ?_)
    intro γ hγ
    obtain ⟨src, -, hs⟩ := List.mem_filterMap.1 hγ
    exact factL_sound fi hlem hJ hs
  | rsub R T =>
    simp only [axiomOK, Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · simp only [List.any_eq_true] at hk
      obtain ⟨src, -, hsrc⟩ := hk
      cases src with
      | sk _ _ => simp at hsrc
      | lem _ => simp at hsrc
      | cl i =>
        simp only at hsrc
        split at hsrc
        · rename_i R' T' hr
          obtain ⟨oc, hoc, hri⟩ := Option.bind_eq_some_iff.1 hr
          obtain ⟨a, b, j, hb, hh, hra, hrb⟩ := rinc_spec hri
          have hcl : ∀ x y, evalR (dI (enl fi.pru J)) R' x y → evalR (dI (enl fi.pru J)) T' x y := by
            intro x y hxy
            obtain ⟨b', hb', hh'⟩ := model_mem hJ hoc x (fun _ => y)
              (by rw [hb, List.forall_mem_singleton]; exact (holds_role _ x _ hra).2 hxy)
            rw [hh, List.mem_singleton] at hb'; subst hb'
            exact (holds_role _ x _ hrb).1 hh'
          simp only [roleMatch, Bool.or_eq_true, decide_eq_true_eq] at hsrc
          rcases hsrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcl
          · intro x y hxy
            have := hcl y x ((evalR_inv _ R y x).2 hxy)
            exact (evalR_inv _ T y x).1 this
        · simp at hsrc
    · obtain ⟨p, hp, hm⟩ := List.any_eq_true.1 hk
      -- `r(d,e)` gives `s(e,d)` in the enlarged interpretation
      have key : ∀ x y, (enl fi.pru J).role p.2 x y → (enl fi.pru J).role p.1 y x := by
        intro x y hxy
        rcases hxy with h1 | ⟨q, hq, h2⟩
        · exact Or.inr ⟨p.2, hp, h1⟩
        · have := (pru_unique fi hpru hp (q := (p.2, q)) hq).2 rfl
          simp only at this; subst this
          exact Or.inl h2
      simp only [roleMatch, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        intro x y hxy; exact key x y hxy
      · cases R with
        | nm _ => simp [DR.inv] at h1
        | iv r =>
          cases T with
          | iv _ => simp [DR.inv] at h2
          | nm s' =>
            simp only [DR.inv, DR.nm.injEq, DR.iv.injEq] at h1 h2
            subst h1; subst h2
            intro x y hxy; exact key y x hxy

/-! ## Soundness: a model of the source gives a model of the clauses -/

/-- Skolem functions as witness functions of their owners. -/
noncomputable def skf {D : Type} (I : DI Con Rol D) (owner : F → Option (Con × DR Rol × DC Con Rol))
    (g : F) (d : D) : D := by
  classical
  exact match owner g with
  | some (_, R, G) => if h : ∃ e, evalR I R d e ∧ ext I G e then h.choose else d
  | none => d

theorem skf_spec {D : Type} (I : DI Con Rol D) {owner : F → Option (Con × DR Rol × DC Con Rol)}
    {g : F} {s : Con} {R : DR Rol} {G : DC Con Rol} (ho : owner g = some (s, R, G)) {d : D}
    (h : ∃ e, evalR I R d e ∧ ext I G e) : evalR I R d (skf I owner g d) ∧ ext I G (skf I owner g d) := by
  classical
  unfold skf
  simp only [ho, dif_pos h]
  exact h.choose_spec

noncomputable def jOf {D : Type} (I : DI Con Rol D) : Interp F Con Rol D :=
  ⟨fun s d => ext I (psiC fi.psi s) d, I.role, skf I fi.owner⟩

theorem ownerOK_spec {D : Type} (I : DI Con Rol D) {s : Con} {R : DR Rol} {g : F} {G : DC Con Rol}
    (h : ownerOK fi s R g = some G) {d : D} (hs : ext I (psiC fi.psi s) d) :
    evalR I R d (skf I fi.owner g d) ∧ ext I G (skf I fi.owner g d) := by
  unfold ownerOK at h
  split at h
  · rename_i s' R' G' ho
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨rfl, rfl, he⟩ := hc
    have := ent_sound _ _ _ he D I (by simp) d
    simp only [ext] at this
    have hex := this.resolve_left (fun hn => (ext_neg I _ d).1 hn hs)
    exact skf_spec I ho hex
  · simp at h

theorem model_of_dmodel (h : frontOK fi = true) {D : Type} {I : DI Con Rol D}
    (hI : DModel I fi.S.toList) : Model (jOf fi I) fi.O.toList := by
  intro oc hoc
  obtain ⟨i, hi⟩ := frontOK_clauses fi h hoc
  have hJ : ∀ s d, (jOf fi I).conc s d ↔ ext I (psiC fi.psi s) d := fun _ _ => Iff.rfl
  have hev : ∀ R d e, evalR (dI (jOf fi I)) R d e ↔ evalR I R d e := by
    intro R d e; cases R <;> rfl
  simp only [clauseOK] at hi
  split at hi
  · rename_i x hx
    refine (shape_iff (jOf fi I) I (psiC fi.psi) hx hJ rfl).2 (ent_sound _ _ _ hi D I ?_)
    intro γ hγ
    obtain ⟨k, hk, hγ⟩ := List.mem_filterMap.1 hγ
    split at hγ
    · rename_i c e hS
      simp only [Option.some.injEq] at hγ; subst hγ
      have hmem : GAx.sub c e ∈ fi.S.toList := by
        obtain ⟨hk', h'⟩ := Array.getElem?_eq_some_iff.1 hS
        rw [← h']; exact Array.mem_toList_iff.2 (Array.getElem_mem hk')
      exact (axForm_iff I c e).2 (hI _ hmem)
    · simp at hγ
  · split at hi
    · rename_i s R g hsk
      obtain ⟨a, hb, hh, hr⟩ := skHead_spec hsk
      obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hi
      intro d e hbody
      rw [hb, List.forall_mem_singleton] at hbody
      have := (ownerOK_spec fi I hG hbody).1
      rw [hh]
      exact ⟨a, List.mem_singleton_self _, (holds_role _ d e hr).2 ((hev _ _ _).2 this)⟩
    · split at hi
      · rename_i s P g hsc
        obtain ⟨hb, hh⟩ := skConc_spec hsc
        split at hi
        · rename_i s0 R G0 ho
          split at hi
          · rename_i G hG
            intro d e hbody
            rw [hb, List.forall_mem_singleton] at hbody
            have hw := (ownerOK_spec fi I hG hbody).2
            have := ent_sound _ _ _ hi D I (by simp) (skf I fi.owner g d)
            simp only [ext] at this
            rw [hh]
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            exact this.resolve_left (fun hn => (ext_neg I G _).1 hn hw)
          · simp at hi
        · simp at hi
      · split at hi
        · rename_i R T hri
          obtain ⟨a, b, j, hb, hh, hra, hrb⟩ := rinc_spec hri
          simp only [rsubIn, List.any_eq_true] at hi
          obtain ⟨k, -, hk⟩ := hi
          split at hk
          · rename_i R' T' hS
            have hmem : GAx.rsub R' T' ∈ fi.S.toList := by
              obtain ⟨hk', h'⟩ := Array.getElem?_eq_some_iff.1 hS
              rw [← h']; exact Array.mem_toList_iff.2 (Array.getElem_mem hk')
            have hrs := hI _ hmem
            simp only at hrs
            intro d e hbody
            rw [hb, List.forall_mem_singleton] at hbody
            have hR := (hev _ _ _).1 ((holds_role _ d e hra).1 hbody)
            have hT : evalR I T d (e j) := by
              simp only [roleMatch, Bool.or_eq_true, decide_eq_true_eq] at hk
              rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hrs _ _ hR
              · exact (evalR_inv I T _ _).1 (hrs _ _ ((evalR_inv I R _ _).2 hR))
            rw [hh]
            exact ⟨b, List.mem_singleton_self _, (holds_role _ d e hrb).2 ((hev _ _ _).2 hT)⟩
          · simp at hk
        · simp at hi

/-! ## The readouts -/

theorem jOf_name {D : Type} (I : DI Con Rol D) {A : Con} (hA : fi.psi A = none) (d : D) :
    (jOf fi I).conc A d ↔ I.conc A d := by
  simp [jOf, psiC, hA, ext]

/-- **Named subsumption agrees between the clauses and the source.** -/
theorem front_entails (h : frontOK fi = true) {A B : Con} (hA : fi.psi A = none)
    (hB : fi.psi B = none) : Entails fi.O.toList A B ↔ DEntails fi.S.toList A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOf fi I) (model_of_dmodel fi h hI) d ((jOf_name fi I hA d).2 hAd)
    exact (jOf_name fi I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D (dI (enl fi.pru J)) (dmodel_of_model fi h hJ) d hAd

/-- **Unsatisfiable names agree.** -/
theorem front_unsat (h : frontOK fi = true) {A : Con} (hA : fi.psi A = none) :
    Unsat fi.O.toList A ↔ DUnsat fi.S.toList A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOf fi I) (model_of_dmodel fi h hI) d ((jOf_name fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D (dI (enl fi.pru J)) (dmodel_of_model fi h hJ) d hAd

/-- **Consistency agrees.** -/
theorem front_consistent (h : frontOK fi = true) :
    Consistent fi.O.toList ↔ DConsistent fi.S.toList := by
  constructor
  · rintro ⟨D, J, hne, hJ⟩
    exact ⟨D, dI (enl fi.pru J), hne, dmodel_of_model fi h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOf fi I, hne, model_of_dmodel fi h hI⟩

end ContextCalculus.CBAlg.FrontCheck
