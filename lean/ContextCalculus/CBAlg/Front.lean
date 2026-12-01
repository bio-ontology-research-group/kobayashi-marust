import ContextCalculus.CBAlg.Basic

/-!
# KM's structural transformation for ALCHI, and its correctness

A model of the default clausification of `engine/src/frontend/normalise.rs`
(`Clausifier::define`, `q`, `subclass_clauses`, `link_inverse`) for ALCHI
concepts in negation normal form, with KM's default options (no
`KM_ABSORB`, no `KM_TRIGGER_ABSORB`):

* every non-name subconcept `C` gets a definer `Q_C` (`q`), shared between
  occurrences (`reified`);
* `⊤`: `→ Q`; `⊥`: `Q → ⊥`; `¬A`: `Q ∧ A → ⊥` and `→ Q ∨ A`;
* `C ⊓ D`: `Q → Q_C`, `Q → Q_D`, `Q_C ∧ Q_D → Q`;
* `C ⊔ D`: `Q → Q_C ∨ Q_D`, `Q_C → Q`, `Q_D → Q`;
* `∃R.C`: `Q → R(x,f_Q(x))`, `Q → Q_C(f_Q(x))`, `R(x,y) ∧ Q_C(y) → Q`;
* `∀R.C`: `Q ∧ R(x,y) → Q_C(y)`, and, when `∀R.C` occurs negatively
  (`needs_forall_intro`), `→ Q ∨ NQ`, `Q ∧ NQ → ⊥`, `NQ → R(x,g(x))`,
  `NQ → ND(g(x))`, `ND ∧ Q_C → ⊥`;
* `C ⊑ D`: `Q_C → Q_D`; `R ⊑ S`: `R(x,y) → S(x,y)`;
* an inverse role `r⁻` is a fresh role `inv r` with the bridges
  `r(x,y) → inv r(y,x)` and `inv r(x,y) → r(y,x)`.

Conjunctions and disjunctions are binary here (KM's are n-ary).
`nnf` puts arbitrary concepts into negation normal form (`frontend::nnf`).

Main results: `tr_entails_iff`, `tr_unsat_iff`, `tr_consistent_iff`
(translation preserves and reflects subsumption between names,
unsatisfiability of names, and consistency) and `tr_guarded` (every emitted
clause lies in the fragment of the CB proof).
-/

namespace ContextCalculus.CBAlg.Front

open ContextCalculus.CBAlg

/-! ## Syntax and semantics -/

inductive Role (RN : Type) where
  | name : RN → Role RN
  | inv : RN → Role RN
deriving DecidableEq

/-- Concepts in negation normal form. -/
inductive Concept (CN RN : Type) where
  | top : Concept CN RN
  | bot : Concept CN RN
  | atom : CN → Concept CN RN
  | natom : CN → Concept CN RN
  | and : Concept CN RN → Concept CN RN → Concept CN RN
  | or : Concept CN RN → Concept CN RN → Concept CN RN
  | ex : Role RN → Concept CN RN → Concept CN RN
  | all : Role RN → Concept CN RN → Concept CN RN
deriving DecidableEq

/-- Concepts with general negation (OWL class expressions of ALCI). -/
inductive GConcept (CN RN : Type) where
  | top : GConcept CN RN
  | bot : GConcept CN RN
  | atom : CN → GConcept CN RN
  | not : GConcept CN RN → GConcept CN RN
  | and : GConcept CN RN → GConcept CN RN → GConcept CN RN
  | or : GConcept CN RN → GConcept CN RN → GConcept CN RN
  | ex : Role RN → GConcept CN RN → GConcept CN RN
  | all : Role RN → GConcept CN RN → GConcept CN RN

variable {CN RN : Type}

/-- Negation normal form; `p = false` computes the NNF of the negation. -/
def nnf : Bool → GConcept CN RN → Concept CN RN
  | true, .top => .top
  | false, .top => .bot
  | true, .bot => .bot
  | false, .bot => .top
  | true, .atom A => .atom A
  | false, .atom A => .natom A
  | p, .not C => nnf (!p) C
  | true, .and C D => .and (nnf true C) (nnf true D)
  | false, .and C D => .or (nnf false C) (nnf false D)
  | true, .or C D => .or (nnf true C) (nnf true D)
  | false, .or C D => .and (nnf false C) (nnf false D)
  | true, .ex R C => .ex R (nnf true C)
  | false, .ex R C => .all R (nnf false C)
  | true, .all R C => .all R (nnf true C)
  | false, .all R C => .ex R (nnf false C)

/-- An OWL axiom of ALCHI. -/
inductive Axiom (CN RN : Type) where
  | sub : GConcept CN RN → GConcept CN RN → Axiom CN RN
  | rsub : Role RN → Role RN → Axiom CN RN

structure DInterp (CN RN D : Type) where
  conc : CN → D → Prop
  role : RN → D → D → Prop

section DSem

variable {D : Type} (I : DInterp CN RN D)

def evalR : Role RN → D → D → Prop
  | .name r, d, e => I.role r d e
  | .inv r, d, e => I.role r e d

def ext : Concept CN RN → D → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom A, d => I.conc A d
  | .natom A, d => ¬ I.conc A d
  | .and C E, d => ext C d ∧ ext E d
  | .or C E, d => ext C d ∨ ext E d
  | .ex R C, d => ∃ e, evalR I R d e ∧ ext C e
  | .all R C, d => ∀ e, evalR I R d e → ext C e

def gext : GConcept CN RN → D → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom A, d => I.conc A d
  | .not C, d => ¬ gext C d
  | .and C E, d => gext C d ∧ gext E d
  | .or C E, d => gext C d ∨ gext E d
  | .ex R C, d => ∃ e, evalR I R d e ∧ gext C e
  | .all R C, d => ∀ e, evalR I R d e → gext C e

theorem ext_nnf (C : GConcept CN RN) : ∀ (p : Bool) (d : D),
    ext I (nnf p C) d ↔ (if p then gext I C d else ¬ gext I C d) := by
  classical
  induction C with
  | top => intro p d; cases p <;> simp [nnf, ext, gext]
  | bot => intro p d; cases p <;> simp [nnf, ext, gext]
  | atom A => intro p d; cases p <;> simp [nnf, ext, gext]
  | not C ih => intro p d; cases p <;> simp [nnf, gext, ih]
  | and C E ih1 ih2 =>
    intro p d; cases p <;> simp [nnf, ext, gext, ih1, ih2] <;> tauto
  | or C E ih1 ih2 =>
    intro p d; cases p <;> simp [nnf, ext, gext, ih1, ih2, not_or]
  | ex R C ih => intro p d; cases p <;> simp [nnf, ext, gext, ih]
  | all R C ih => intro p d; cases p <;> simp [nnf, ext, gext, ih, not_forall]

def DModel (O : List (Axiom CN RN)) : Prop :=
  ∀ ax ∈ O, match ax with
    | .sub C E => ∀ d, gext I C d → gext I E d
    | .rsub R S => ∀ d e, evalR I R d e → evalR I S d e

end DSem

def DEntails (O : List (Axiom CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), DModel I O → ∀ d, I.conc A d → I.conc B d

def DUnsat (O : List (Axiom CN RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), DModel I O → ∀ d, ¬ I.conc A d

def DConsistent (O : List (Axiom CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ DModel I O

/-! ## The clausification -/

/-- Definer tags: `Q_C`, `NQ_C` and `ND_C` of the `∀` introduction. -/
inductive Tag where
  | q | nq | nd
deriving DecidableEq

/-- Concept symbols of the clauses: names and definers. -/
abbrev CSym (CN RN : Type) := CN ⊕ (Concept CN RN × Tag)
/-- Role symbols: names and their inverse copies (`__inv__r`). -/
abbrev RSym (RN : Type) := RN ⊕ RN
/-- Skolem functions: `f_Q` of `∃R.C` (`false`), `g` of `∀R.C` (`true`). -/
abbrev FSym (CN RN : Type) := Concept CN RN × Bool

/-- The clause symbol of a concept (`q`): names stand for themselves. -/
def qn : Concept CN RN → CSym CN RN
  | .atom A => .inl A
  | C => .inr (C, .q)

/-- A role atom `R(x, t)` after inverse resolution (`resolve_role`). -/
def ratom : Role RN → OT (FSym CN RN) → OA (FSym CN RN) (CSym CN RN) (RSym RN)
  | .name r, t => .out (.inl r) t
  | .inv r, t => .out (.inr r) t

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)

def cx' (c : CSym CN RN) : OA (FSym CN RN) (CSym CN RN) (RSym RN) := .cx c

variable (intro : Concept CN RN → Bool)

/-- Clauses defining every subconcept (`define`). -/
def defs : Concept CN RN → List OC
  | .top => [⟨[], [cx' (qn .top)]⟩]
  | .bot => [⟨[cx' (qn .bot)], []⟩]
  | .atom _ => []
  | .natom A => [⟨[cx' (qn (.natom A)), cx' (.inl A)], []⟩, ⟨[], [cx' (qn (.natom A)), cx' (.inl A)]⟩]
  | .and C E =>
    [⟨[cx' (qn (.and C E))], [cx' (qn C)]⟩, ⟨[cx' (qn (.and C E))], [cx' (qn E)]⟩,
      ⟨[cx' (qn C), cx' (qn E)], [cx' (qn (.and C E))]⟩] ++ defs C ++ defs E
  | .or C E =>
    [⟨[cx' (qn (.or C E))], [cx' (qn C), cx' (qn E)]⟩, ⟨[cx' (qn C)], [cx' (qn (.or C E))]⟩,
      ⟨[cx' (qn E)], [cx' (qn (.or C E))]⟩] ++ defs C ++ defs E
  | .ex R C =>
    [⟨[cx' (qn (.ex R C))], [ratom R (.f (.ex R C, false))]⟩,
      ⟨[cx' (qn (.ex R C))], [.cn (qn C) (.f (.ex R C, false))]⟩,
      ⟨[ratom R (.z 0), .cn (qn C) (.z 0)], [cx' (qn (.ex R C))]⟩] ++ defs C
  | .all R C =>
    [⟨[cx' (qn (.all R C)), ratom R (.z 0)], [.cn (qn C) (.z 0)]⟩] ++
      (if intro (.all R C) then
        [⟨[], [cx' (qn (.all R C)), cx' (.inr (.all R C, .nq))]⟩,
          ⟨[cx' (qn (.all R C)), cx' (.inr (.all R C, .nq))], []⟩,
          ⟨[cx' (.inr (.all R C, .nq))], [ratom R (.f (.all R C, true))]⟩,
          ⟨[cx' (.inr (.all R C, .nq))], [.cn (.inr (.all R C, .nd)) (.f (.all R C, true))]⟩,
          ⟨[cx' (.inr (.all R C, .nd)), cx' (qn C)], []⟩]
      else []) ++ defs C

/-- The two inverse bridges of a role (`link_inverse`). -/
def bridges (r : RN) : List OC :=
  [⟨[.out (.inl r) (.z 0)], [.inn (.inr r) (.z 0)]⟩, ⟨[.out (.inr r) (.z 0)], [.inn (.inl r) (.z 0)]⟩]

/-- The clauses of one axiom. -/
def axClauses : Axiom CN RN → List OC
  | .sub C E => [⟨[cx' (qn (nnf true C))], [cx' (qn (nnf true E))]⟩] ++
      defs intro (nnf true C) ++ defs intro (nnf true E)
  | .rsub R S => [⟨[ratom R (.z 0)], [ratom S (.z 0)]⟩]

/-- The clausification of an ontology; `rs` lists the roles that get
bridges (KM: the roles used inverted). -/
def tr (O : List (Axiom CN RN)) (rs : List RN) : List OC :=
  O.flatMap (axClauses intro) ++ rs.flatMap bridges

/-! ## Side conditions -/

/-- Inverted roles have bridges. -/
def RoleOK (rs : List RN) : Role RN → Prop
  | .name _ => True
  | .inv r => r ∈ rs

def ConOK (rs : List RN) : Concept CN RN → Prop
  | .and C E => ConOK rs C ∧ ConOK rs E
  | .or C E => ConOK rs C ∧ ConOK rs E
  | .ex R C => RoleOK rs R ∧ ConOK rs C
  | .all R C => RoleOK rs R ∧ ConOK rs C
  | _ => True

/-- Every `∀` subconcept has its introduction clauses (KM: at negative
occurrences, `needs_forall_intro`). -/
def NegOK : Concept CN RN → Prop
  | .and C E => NegOK C ∧ NegOK E
  | .or C E => NegOK C ∧ NegOK E
  | .ex _ C => NegOK C
  | .all R C => intro (.all R C) = true ∧ NegOK C
  | _ => True

/-- Bridges for the inverted roles of the ontology. -/
def Covers (O : List (Axiom CN RN)) (rs : List RN) : Prop :=
  ∀ ax ∈ O, match ax with
    | .sub C E => ConOK rs (nnf true C) ∧ ConOK rs (nnf true E)
    | .rsub R S => RoleOK rs R ∧ RoleOK rs S

/-- The `∀` introduction is emitted for every subconcept of a left-hand
side. -/
def NegCover (O : List (Axiom CN RN)) : Prop :=
  ∀ ax ∈ O, match ax with
    | .sub C _ => NegOK intro (nnf true C)
    | .rsub _ _ => True

/-! ## Evaluation helpers -/

def rsym : Role RN → RSym RN
  | .name r => .inl r
  | .inv r => .inr r

section Eval

variable {D : Type} (J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D)

def HoldsC (oc : OC) : Prop :=
  ∀ (d : D) (e : ℕ → D), (∀ a ∈ oc.body, holdsO J d e a) → ∃ a ∈ oc.head, holdsO J d e a

theorem holdsO_ratom (d : D) (e : ℕ → D) (R : Role RN) (t : OT (FSym CN RN)) :
    holdsO J d e (ratom R t) ↔ J.role (rsym R) d (evalO J d e t) := by
  cases R <;> rfl

theorem model_iff (O : List OC) : Model J O ↔ ∀ oc ∈ O, HoldsC J oc := Iff.rfl

end Eval

/-! ## From a Skolem model of the clauses to a model of the axioms -/

section Reduct

variable {D : Type} (J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D)

/-- The reduct: names keep their values. -/
def red : DInterp CN RN D := ⟨fun A => J.conc (.inl A), fun r => J.role (.inl r)⟩

variable {J} {rs : List RN}

theorem evalR_red (hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC J oc) {R : Role RN}
    (hR : RoleOK rs R) (d e : D) : evalR (red J) R d e ↔ J.role (rsym R) d e := by
  cases R with
  | name r => rfl
  | inv r =>
    have h1 := hb r hR ⟨[.out (.inl r) (.z 0)], [.inn (.inr r) (.z 0)]⟩ (by simp [bridges])
    have h2 := hb r hR ⟨[.out (.inr r) (.z 0)], [.inn (.inl r) (.z 0)]⟩ (by simp [bridges])
    show J.role (.inl r) e d ↔ J.role (.inr r) d e
    constructor
    · intro h
      obtain ⟨a, ha, hh⟩ := h1 e (fun _ => d) (by simpa [holdsO, evalO] using h)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    · intro h
      obtain ⟨a, ha, hh⟩ := h2 d (fun _ => e) (by simpa [holdsO, evalO] using h)
      simp only [List.mem_singleton] at ha; subst ha; exact hh

theorem qn_atom (A : CN) : qn (.atom A : Concept CN RN) = .inl A := rfl

/-- Definers imply their concept, and (under `NegOK`) conversely. -/
theorem red_ext (hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC J oc) :
    ∀ C : Concept CN RN, ConOK rs C → (∀ oc ∈ defs intro C, HoldsC J oc) →
      (∀ d, J.conc (qn C) d → ext (red J) C d) ∧
      (NegOK intro C → ∀ d, ext (red J) C d → J.conc (qn C) d) := by
  intro C
  induction C with
  | top =>
    intro _ hd
    refine ⟨fun _ _ => trivial, fun _ d _ => ?_⟩
    obtain ⟨a, ha, hh⟩ := hd ⟨[], [cx' (qn .top)]⟩ (by simp [defs]) d (fun _ => d) (by simp)
    simp only [List.mem_singleton] at ha; subst ha; exact hh
  | bot =>
    intro _ hd
    refine ⟨fun d h => ?_, fun _ _ h => h.elim⟩
    obtain ⟨a, ha, -⟩ := hd ⟨[cx' (qn .bot)], []⟩ (by simp [defs]) d (fun _ => d)
      (by simpa [cx', holdsO] using h)
    simp at ha
  | atom A => intro _ _; exact ⟨fun _ h => h, fun _ _ h => h⟩
  | natom A =>
    intro _ hd
    refine ⟨fun d h hA => ?_, fun _ d h => ?_⟩
    · obtain ⟨a, ha, -⟩ := hd ⟨[cx' (qn (.natom A)), cx' (.inl A)], []⟩ (by simp [defs]) d
        (fun _ => d) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨h, hA⟩)
      simp at ha
    · obtain ⟨a, ha, hh⟩ := hd ⟨[], [cx' (qn (.natom A)), cx' (.inl A)]⟩ (by simp [defs]) d
        (fun _ => d) (by simp)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact hh
      · exact absurd hh h
  | and C E ih1 ih2 =>
    intro hok hd
    have hd1 : ∀ oc ∈ defs intro C, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    have hd2 : ∀ oc ∈ defs intro E, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    obtain ⟨p1, n1⟩ := ih1 hok.1 hd1
    obtain ⟨p2, n2⟩ := ih2 hok.2 hd2
    refine ⟨fun d h => ⟨p1 d ?_, p2 d ?_⟩, fun hn d h => ?_⟩
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn (.and C E))], [cx' (qn C)]⟩ (by simp [defs]) d
        (fun _ => d) (by simpa [cx', holdsO] using h)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn (.and C E))], [cx' (qn E)]⟩ (by simp [defs]) d
        (fun _ => d) (by simpa [cx', holdsO] using h)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn C), cx' (qn E)], [cx' (qn (.and C E))]⟩ (by simp [defs])
        d (fun _ => d) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 hn.1 d h.1, n2 hn.2 d h.2⟩)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
  | or C E ih1 ih2 =>
    intro hok hd
    have hd1 : ∀ oc ∈ defs intro C, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    have hd2 : ∀ oc ∈ defs intro E, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    obtain ⟨p1, n1⟩ := ih1 hok.1 hd1
    obtain ⟨p2, n2⟩ := ih2 hok.2 hd2
    refine ⟨fun d h => ?_, fun hn d h => ?_⟩
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn (.or C E))], [cx' (qn C), cx' (qn E)]⟩ (by simp [defs])
        d (fun _ => d) (by simpa [cx', holdsO] using h)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl (p1 d hh)
      · exact Or.inr (p2 d hh)
    · rcases h with h | h
      · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn C)], [cx' (qn (.or C E))]⟩ (by simp [defs]) d
          (fun _ => d) (by simpa [cx', holdsO] using n1 hn.1 d h)
        simp only [List.mem_singleton] at ha; subst ha; exact hh
      · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn E)], [cx' (qn (.or C E))]⟩ (by simp [defs]) d
          (fun _ => d) (by simpa [cx', holdsO] using n2 hn.2 d h)
        simp only [List.mem_singleton] at ha; subst ha; exact hh
  | ex R C ih =>
    intro hok hd
    have hd1 : ∀ oc ∈ defs intro C, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    obtain ⟨p1, n1⟩ := ih hok.2 hd1
    refine ⟨fun d h => ?_, fun hn d h => ?_⟩
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn (.ex R C))], [ratom R (.f (.ex R C, false))]⟩
        (by simp [defs]) d (fun _ => d) (by simpa [cx', holdsO] using h)
      obtain ⟨a', ha', hh'⟩ := hd ⟨[cx' (qn (.ex R C))], [.cn (qn C) (.f (.ex R C, false))]⟩
        (by simp [defs]) d (fun _ => d) (by simpa [cx', holdsO] using h)
      simp only [List.mem_singleton] at ha ha'; subst ha; subst ha'
      refine ⟨J.fn (.ex R C, false) d, ?_, p1 _ hh'⟩
      rw [evalR_red hb hok.1]
      exact (holdsO_ratom J d _ R _).1 hh
    · obtain ⟨e, he, hC⟩ := h
      obtain ⟨a, ha, hh⟩ := hd ⟨[ratom R (.z 0), .cn (qn C) (.z 0)], [cx' (qn (.ex R C))]⟩
        (by simp [defs]) d (fun _ => e) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨(holdsO_ratom J d _ R _).2 ?_, n1 hn e hC⟩
          exact (evalR_red hb hok.1 d e).1 he)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
  | all R C ih =>
    intro hok hd
    have hd1 : ∀ oc ∈ defs intro C, HoldsC J oc := fun oc h => hd oc (by simp [defs, h])
    obtain ⟨p1, n1⟩ := ih hok.2 hd1
    refine ⟨fun d h e he => ?_, fun hn d h => ?_⟩
    · obtain ⟨a, ha, hh⟩ := hd ⟨[cx' (qn (.all R C)), ratom R (.z 0)], [.cn (qn C) (.z 0)]⟩
        (by simp [defs]) d (fun _ => e) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨h, (holdsO_ratom J d _ R _).2 ((evalR_red hb hok.1 d e).1 he)⟩)
      simp only [List.mem_singleton] at ha; subst ha; exact p1 e hh
    · have hin : intro (.all R C) = true := hn.1
      have mem : ∀ oc ∈ [(⟨[], [cx' (qn (.all R C)), cx' (.inr (.all R C, .nq))]⟩ : OC),
          ⟨[cx' (qn (.all R C)), cx' (.inr (.all R C, .nq))], []⟩,
          ⟨[cx' (.inr (.all R C, .nq))], [ratom R (.f (.all R C, true))]⟩,
          ⟨[cx' (.inr (.all R C, .nq))], [.cn (.inr (.all R C, .nd)) (.f (.all R C, true))]⟩,
          ⟨[cx' (.inr (.all R C, .nd)), cx' (qn C)], []⟩], HoldsC J oc := by
        intro oc h
        apply hd oc
        simp only [defs, hin, if_true, List.mem_append, List.mem_cons, List.mem_nil_iff,
          or_false] at h ⊢
        tauto
      by_contra hq
      obtain ⟨a, ha, hh⟩ := mem ⟨[], [cx' (qn (.all R C)), cx' (.inr (.all R C, .nq))]⟩ (by simp)
        d (fun _ => d) (by simp)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact hq hh
      · have hnq : J.conc (.inr (.all R C, .nq)) d := hh
        obtain ⟨b, hb', hbh⟩ := mem ⟨[cx' (.inr (.all R C, .nq))], [ratom R (.f (.all R C, true))]⟩
          (by simp) d (fun _ => d) (by simpa [cx', holdsO] using hnq)
        obtain ⟨c, hc', hch⟩ := mem
          ⟨[cx' (.inr (.all R C, .nq))], [.cn (.inr (.all R C, .nd)) (.f (.all R C, true))]⟩
          (by simp) d (fun _ => d) (by simpa [cx', holdsO] using hnq)
        simp only [List.mem_singleton] at hb' hc'; subst hb'; subst hc'
        have hR := (evalR_red hb hok.1 d _).2 ((holdsO_ratom J d _ R _).1 hbh)
        have hC := n1 hn.2 _ (h _ hR)
        obtain ⟨x, hx, -⟩ := mem ⟨[cx' (.inr (.all R C, .nd)), cx' (qn C)], []⟩ (by simp)
          (J.fn (.all R C, true) d) (fun _ => d) (by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hch, hC⟩)
        simp at hx

end Reduct

/-! ## From a model of the axioms to a Skolem model of the clauses -/

section Skolem

variable {D : Type} (I : DInterp CN RN D)

open Classical in
noncomputable def skFn : FSym CN RN → D → D
  | (.ex R C, false), d => if h : ∃ e, evalR I R d e ∧ ext I C e then Classical.choose h else d
  | (.all R C, true), d => if h : ∃ e, evalR I R d e ∧ ¬ ext I C e then Classical.choose h else d
  | _, d => d

def skConc : CSym CN RN → D → Prop
  | .inl A, d => I.conc A d
  | .inr (C, .q), d => ext I C d
  | .inr (C, .nq), d => ¬ ext I C d
  | .inr (.all _ F, .nd), d => ¬ ext I F d
  | .inr (_, .nd), _ => False

def skRole : RSym RN → D → D → Prop
  | .inl r, d, e => I.role r d e
  | .inr r, d, e => I.role r e d

/-- The Skolem expansion: definers denote their concepts, Skolem functions
pick witnesses. -/
noncomputable def sk : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D :=
  ⟨skConc I, skRole I, skFn I⟩

theorem sk_qn (C : Concept CN RN) (d : D) : (sk I).conc (qn C) d ↔ ext I C d := by
  cases C <;> exact Iff.rfl

theorem sk_role (R : Role RN) (d e : D) : (sk I).role (rsym R) d e ↔ evalR I R d e := by
  cases R <;> exact Iff.rfl

theorem holdsO_cx' {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} (d : D) (e : ℕ → D)
    (c : CSym CN RN) : holdsO J d e (cx' c) ↔ J.conc c d := Iff.rfl

theorem sk_defs : ∀ C : Concept CN RN, ∀ oc ∈ defs intro C, HoldsC (sk I) oc := by
  classical
  intro C
  induction C with
  | top =>
    intro oc hoc; simp only [defs, List.mem_singleton] at hoc; subst hoc
    intro d e _; exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 trivial⟩
  | bot =>
    intro oc hoc; simp only [defs, List.mem_singleton] at hoc; subst hoc
    intro d e hb
    exact ((sk_qn I _ d).1 (hb _ (List.mem_singleton_self _))).elim
  | atom A => intro oc hoc; simp [defs] at hoc
  | natom A =>
    intro oc hoc
    simp only [defs, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with rfl | rfl
    · intro d e hb
      have h1 := (sk_qn I (.natom A) d).1 (hb (cx' (qn (.natom A))) (by simp))
      have h2 : I.conc A d := hb (cx' (.inl A)) (by simp)
      exact (h1 h2).elim
    · intro d e _
      by_cases hA : I.conc A d
      · exact ⟨cx' (.inl A), by simp, hA⟩
      · exact ⟨cx' (qn (.natom A)), by simp, (sk_qn I _ d).2 hA⟩
  | and C E ih1 ih2 =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with ((rfl | rfl | rfl) | h) | h
    · intro d e hb
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 ((sk_qn I (.and C E) d).1 (hb (cx' (qn (.and C E))) (by simp))).1⟩
    · intro d e hb
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 ((sk_qn I (.and C E) d).1 (hb (cx' (qn (.and C E))) (by simp))).2⟩
    · intro d e hb
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2
        ⟨(sk_qn I C d).1 (hb (cx' (qn C)) (by simp)), (sk_qn I E d).1 (hb (cx' (qn E)) (by simp))⟩⟩
    · exact ih1 oc h
    · exact ih2 oc h
  | or C E ih1 ih2 =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with ((rfl | rfl | rfl) | h) | h
    · intro d e hb
      rcases (sk_qn I (.or C E) d).1 (hb (cx' (qn (.or C E))) (by simp)) with h | h
      · exact ⟨cx' (qn C), by simp, (sk_qn I C d).2 h⟩
      · exact ⟨cx' (qn E), by simp, (sk_qn I E d).2 h⟩
    · intro d e hb
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 (Or.inl ((sk_qn I C d).1 (hb (cx' (qn C)) (by simp))))⟩
    · intro d e hb
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 (Or.inr ((sk_qn I E d).1 (hb (cx' (qn E)) (by simp))))⟩
    · exact ih1 oc h
    · exact ih2 oc h
  | ex R C ih =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with (rfl | rfl | rfl) | h
    · intro d e hb
      have hex : ∃ e', evalR I R d e' ∧ ext I C e' :=
        (sk_qn I (.ex R C) d).1 (hb (cx' (qn (.ex R C))) (by simp))
      refine ⟨_, List.mem_singleton_self _, (holdsO_ratom _ d e R _).2 ((sk_role I R d _).2 ?_)⟩
      show evalR I R d (skFn I (.ex R C, false) d)
      simp only [skFn]; rw [dif_pos hex]
      exact (Classical.choose_spec hex).1
    · intro d e hb
      have hex : ∃ e', evalR I R d e' ∧ ext I C e' :=
        (sk_qn I (.ex R C) d).1 (hb (cx' (qn (.ex R C))) (by simp))
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      show (sk I).conc (qn C) (skFn I (.ex R C, false) d)
      simp only [skFn]; rw [dif_pos hex]
      exact (sk_qn I C _).2 (Classical.choose_spec hex).2
    · intro d e hb
      have hR := (sk_role I R d _).1 ((holdsO_ratom _ d e R _).1 (hb (ratom R (.z 0)) (by simp)))
      have hC := (sk_qn I C (e 0)).1 (hb (.cn (qn C) (.z 0)) (by simp))
      exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 ⟨e 0, hR, hC⟩⟩
    · exact ih oc h
  | all R C ih =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with (rfl | h) | h
    · intro d e hb
      have hall := (sk_qn I _ d).1 (hb (cx' (qn (.all R C))) (by simp))
      have hR := (sk_role I R d _).1 ((holdsO_ratom _ d e R _).1 (hb (ratom R (.z 0)) (by simp)))
      exact ⟨_, List.mem_singleton_self _, (sk_qn I C _).2 (hall _ hR)⟩
    · split_ifs at h with hin
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · intro d e _
          by_cases hq : ext I (.all R C) d
          · exact ⟨cx' (qn (.all R C)), by simp, (sk_qn I _ d).2 hq⟩
          · exact ⟨cx' (.inr (.all R C, .nq)), by simp, hq⟩
        · intro d e hb
          have h1 := (sk_qn I _ d).1 (hb (cx' (qn (.all R C))) (by simp))
          have h2 : ¬ ext I (.all R C) d := hb (cx' (.inr (.all R C, .nq))) (by simp)
          exact (h2 h1).elim
        · intro d e hb
          have hn : ¬ ext I (.all R C) d := hb (cx' (.inr (.all R C, .nq))) (by simp)
          have hex : ∃ e', evalR I R d e' ∧ ¬ ext I C e' := by
            simp only [ext, not_forall] at hn
            obtain ⟨e', h1, h2⟩ := hn
            exact ⟨e', h1, h2⟩
          refine ⟨_, List.mem_singleton_self _, (holdsO_ratom _ d e R _).2 ((sk_role I R d _).2 ?_)⟩
          show evalR I R d (skFn I (.all R C, true) d)
          simp only [skFn]; rw [dif_pos hex]
          exact (Classical.choose_spec hex).1
        · intro d e hb
          have hn : ¬ ext I (.all R C) d := hb (cx' (.inr (.all R C, .nq))) (by simp)
          have hex : ∃ e', evalR I R d e' ∧ ¬ ext I C e' := by
            simp only [ext, not_forall] at hn
            obtain ⟨e', h1, h2⟩ := hn
            exact ⟨e', h1, h2⟩
          refine ⟨_, List.mem_singleton_self _, ?_⟩
          show ¬ ext I C (skFn I (.all R C, true) d)
          simp only [skFn]; rw [dif_pos hex]
          exact (Classical.choose_spec hex).2
        · intro d e hb
          have h1 : ¬ ext I C d := hb (cx' (.inr (.all R C, .nd))) (by simp)
          have h2 := (sk_qn I C d).1 (hb (cx' (qn C)) (by simp))
          exact (h1 h2).elim
      · simp at h
    · exact ih oc h

theorem sk_bridges (r : RN) : ∀ oc ∈ bridges r, HoldsC (sk I) oc := by
  intro oc hoc
  simp only [bridges, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl
  · intro d e hb
    exact ⟨_, List.mem_singleton_self _, (hb _ (List.mem_singleton_self _) : I.role r d (e 0))⟩
  · intro d e hb
    exact ⟨_, List.mem_singleton_self _, (hb _ (List.mem_singleton_self _) : I.role r (e 0) d)⟩

/-- **The Skolem expansion of a model of the axioms is a model of the
clauses.** -/
theorem sk_model {O : List (Axiom CN RN)} (hI : DModel I O) (rs : List RN) :
    Model (sk I) (tr intro O rs) := by
  intro oc hoc
  simp only [tr, List.mem_append, List.mem_flatMap] at hoc
  rcases hoc with ⟨ax, hax, hoc⟩ | ⟨r, -, hoc⟩
  · have hI' := hI ax hax
    cases ax with
    | sub C E =>
      simp only [axClauses, List.mem_append, List.mem_singleton] at hoc
      rcases hoc with (rfl | h) | h
      · intro d e hb
        have h1 := (sk_qn I _ d).1 (hb _ (List.mem_singleton_self _))
        have h2 := (ext_nnf I C true d).1 h1
        have h3 := (ext_nnf I E true d).2 (hI' d (by simpa using h2))
        exact ⟨_, List.mem_singleton_self _, (sk_qn I _ d).2 (by simpa using h3)⟩
      · exact sk_defs intro I _ oc h
      · exact sk_defs intro I _ oc h
    | rsub R S =>
      simp only [axClauses, List.mem_singleton] at hoc
      subst hoc
      intro d e hb
      have h1 := (sk_role I R d _).1 ((holdsO_ratom _ d e R _).1 (hb _ (List.mem_singleton_self _)))
      exact ⟨_, List.mem_singleton_self _,
        (holdsO_ratom _ d e S _).2 ((sk_role I S d _).2 (hI' d (e 0) h1))⟩
  · exact sk_bridges I r oc hoc

end Skolem

/-! ## Correctness of the translation -/

section Correct

variable {O : List (Axiom CN RN)} {rs : List RN}

theorem red_model (hcov : Covers O rs) (hneg : NegCover intro O)
    {D : Type} {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D}
    (hJ : Model J (tr intro O rs)) : DModel (red J) O := by
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC J oc := fun r hr oc hoc =>
    hJ oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  have hax : ∀ ax ∈ O, ∀ oc ∈ axClauses intro ax, HoldsC J oc := fun ax hax oc hoc =>
    hJ oc (List.mem_append_left _ (List.mem_flatMap.2 ⟨ax, hax, hoc⟩))
  intro ax hmem
  have hc := hcov ax hmem
  have hn := hneg ax hmem
  have hcl := hax ax hmem
  cases ax with
  | sub C E =>
    intro d hC
    have hdC : ∀ oc ∈ defs intro (nnf true C), HoldsC J oc := fun oc h =>
      hcl oc (by simp [axClauses, h])
    have hdE : ∀ oc ∈ defs intro (nnf true E), HoldsC J oc := fun oc h =>
      hcl oc (by simp [axClauses, h])
    have h1 := (red_ext intro hb _ hc.1 hdC).2 hn d ((ext_nnf (red J) C true d).2 (by simpa using hC))
    obtain ⟨a, ha, hh⟩ := hcl ⟨[cx' (qn (nnf true C))], [cx' (qn (nnf true E))]⟩
      (by simp [axClauses]) d (fun _ => d) (by simpa [cx', holdsO] using h1)
    simp only [List.mem_singleton] at ha; subst ha
    have h2 := (red_ext intro hb _ hc.2 hdE).1 d hh
    simpa using (ext_nnf (red J) E true d).1 h2
  | rsub R S =>
    intro d e hR
    obtain ⟨a, ha, hh⟩ := hcl ⟨[ratom R (.z 0)], [ratom S (.z 0)]⟩ (by simp [axClauses]) d
      (fun _ => e)
      (by
        simp only [List.mem_singleton, forall_eq]
        exact (holdsO_ratom J d _ R _).2 ((evalR_red hb hc.1 d e).1 hR))
    simp only [List.mem_singleton] at ha; subst ha
    exact (evalR_red hb hc.2 d e).2 ((holdsO_ratom J d _ S _).1 hh)

/-- **The translation preserves and reflects subsumption between names.** -/
theorem tr_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    DEntails O A B ↔ Entails (tr intro O rs) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red J) (red_model intro hcov hneg hJ) d hA
  · intro h D I hI d hA
    exact h D (sk I) (sk_model intro I hI rs) d hA

/-- **The translation preserves and reflects unsatisfiability of names.** -/
theorem tr_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A : CN) :
    DUnsat O A ↔ Unsat (tr intro O rs) (.inl A) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red J) (red_model intro hcov hneg hJ) d hA
  · intro h D I hI d hA
    exact h D (sk I) (sk_model intro I hI rs) d hA

/-- **The translation preserves and reflects consistency.** -/
theorem tr_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O) :
    DConsistent O ↔ Consistent (tr intro O rs) := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, sk I, hne, sk_model intro I hI rs⟩
  · rintro ⟨D, J, hne, hJ⟩
    exact ⟨D, red J, hne, red_model intro hcov hneg hJ⟩

end Correct

/-! ## The emitted clauses lie in the fragment of the CB proof -/

theorem guarded_of {oc : OC}
    (hb : ∀ a ∈ oc.body, a.hasF = false)
    (hz : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → ∃ g ∈ oc.body, g.guards j) :
    oc.Guarded := ⟨hb, hz⟩

theorem ratom_hasF (R : Role RN) (j : ℕ) : (ratom R (.z j) : OA (FSym CN RN) (CSym CN RN) (RSym RN)).hasF = false := by
  cases R <;> rfl

theorem ratom_guards (R : Role RN) (j : ℕ) : (ratom R (.z j) : OA (FSym CN RN) (CSym CN RN) (RSym RN)).guards j := by
  cases R <;> rfl

theorem ratom_term (R : Role RN) (t : OT (FSym CN RN)) :
    (ratom R t : OA (FSym CN RN) (CSym CN RN) (RSym RN)).term? = some t := by
  cases R <;> rfl

theorem defs_guarded : ∀ C : Concept CN RN, ∀ oc ∈ defs intro C, oc.Guarded := by
  intro C
  induction C with
  | top => intro oc hoc; simp only [defs, List.mem_singleton] at hoc; subst hoc
           exact ⟨by simp, by simp [cx', OA.term?]⟩
  | bot => intro oc hoc; simp only [defs, List.mem_singleton] at hoc; subst hoc
           exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
  | atom A => intro oc hoc; simp [defs] at hoc
  | natom A =>
    intro oc hoc
    simp only [defs, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with rfl | rfl <;>
      exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
  | and C E ih1 ih2 =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with ((rfl | rfl | rfl) | h) | h
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ih1 oc h
    · exact ih2 oc h
  | or C E ih1 ih2 =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with ((rfl | rfl | rfl) | h) | h
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
    · exact ih1 oc h
    · exact ih2 oc h
  | ex R C ih =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with (rfl | rfl | rfl) | h
    · refine ⟨by simp [cx', OA.hasF, OA.term?], ?_⟩
      intro a ha j hj
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · simp [cx', OA.term?] at hj
      · rw [ratom_term] at hj; simp at hj
    · refine ⟨by simp [cx', OA.hasF, OA.term?], ?_⟩
      intro a ha j hj
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> simp [cx', OA.term?] at hj
    · refine ⟨?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact ratom_hasF R 0
        · rfl
      · intro a ha j hj
        refine ⟨ratom R (.z 0), by simp, ?_⟩
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with (rfl | rfl) | rfl
        · rw [ratom_term] at hj; cases hj; exact ratom_guards R 0
        · simp [OA.term?] at hj; subst hj; exact ratom_guards R 0
        · simp [cx', OA.term?] at hj
    · exact ih oc h
  | all R C ih =>
    intro oc hoc
    simp only [defs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with (rfl | h) | h
    · refine ⟨?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · rfl
        · exact ratom_hasF R 0
      · intro a ha j hj
        refine ⟨ratom R (.z 0), by simp, ?_⟩
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with (rfl | rfl) | rfl
        · simp [cx', OA.term?] at hj
        · rw [ratom_term] at hj; cases hj; exact ratom_guards R 0
        · simp [OA.term?] at hj; subst hj; exact ratom_guards R 0
    · split_ifs at h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp, by simp [cx', OA.term?]⟩
        · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
        · refine ⟨by simp [cx', OA.hasF, OA.term?], ?_⟩
          intro a ha j hj
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl
          · simp [cx', OA.term?] at hj
          · rw [ratom_term] at hj; simp at hj
        · refine ⟨by simp [cx', OA.hasF, OA.term?], ?_⟩
          intro a ha j hj
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl <;> simp [cx', OA.term?] at hj
        · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
      · simp at h
    · exact ih oc h

/-- **Every clause KM's clausification emits for ALCHI lies in the fragment
of the CB completeness proof.** -/
theorem tr_guarded (O : List (Axiom CN RN)) (rs : List RN) :
    ∀ oc ∈ tr intro O rs, oc.Guarded := by
  intro oc hoc
  simp only [tr, List.mem_append, List.mem_flatMap] at hoc
  rcases hoc with ⟨ax, -, hoc⟩ | ⟨r, -, hoc⟩
  · cases ax with
    | sub C E =>
      simp only [axClauses, List.mem_append, List.mem_singleton] at hoc
      rcases hoc with (rfl | h) | h
      · exact ⟨by simp [cx', OA.hasF, OA.term?], by simp [cx', OA.term?]⟩
      · exact defs_guarded intro _ oc h
      · exact defs_guarded intro _ oc h
    | rsub R S =>
      simp only [axClauses, List.mem_singleton] at hoc
      subst hoc
      refine ⟨by simp [ratom_hasF], ?_⟩
      intro a ha j hj
      refine ⟨ratom R (.z 0), by simp, ?_⟩
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> (rw [ratom_term] at hj; cases hj; exact ratom_guards R 0)
  · simp only [bridges, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with rfl | rfl
    · refine ⟨by simp [OA.hasF, OA.term?], ?_⟩
      intro a ha j hj
      refine ⟨.out (.inl r) (.z 0), by simp, ?_⟩
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> (simp [OA.term?] at hj; subst hj; rfl)
    · refine ⟨by simp [OA.hasF, OA.term?], ?_⟩
      intro a ha j hj
      refine ⟨.out (.inr r) (.z 0), by simp, ?_⟩
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> (simp [OA.term?] at hj; subst hj; rfl)

end ContextCalculus.CBAlg.Front
