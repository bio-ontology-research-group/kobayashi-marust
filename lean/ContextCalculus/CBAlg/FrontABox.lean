import ContextCalculus.CBAlg.Ground
import ContextCalculus.CBAlg.Front

/-!
# KM's ABox encoding for ALCHI, end to end through the ground context

The frontend keeps assertions as ground facts (`frontend/parse.rs`
`Axiom::ConceptAssertion`, `Axiom::RoleAssertion`; docs/NOMINALS-CB.md,
section 2):

* `ClassAssertion(C, a)` becomes the fact `→ Q_C(a)` for the definer `Q_C`
  of `C` in negation normal form (a class name stands for itself), together
  with the definer clauses of `C` (`defs`);
* `ObjectPropertyAssertion(R, a, b)` becomes `→ R(a, b)`, and with an
  inverse role `R = r⁻` the fact over the inverse copy `inv r` (KM writes
  `r(b, a)`; the bridges make the two equivalent).

`trT` is the TBox clause list (`Front.tr` and the definer clauses of the
asserted concepts), `trA` the ground facts.

* `abox_consistent_iff`, `abox_entails_iff`: the encoding preserves and
  reflects consistency and subsumption between class names with the ABox.
* `km_abox_entails_iff`: with an ABox, `A ⊑ B` holds iff the ontology is
  inconsistent or the TBox alone entails `A ⊑ B`; and the TBox part is
  exactly what the clause set `trT` entails (`trT_entails_iff`), so the
  query contexts of a TBox run give it (`CBAlg/FrontSRIQ.lean`,
  `km_gen_rust_entails_iff`, applies to `trT`).
* `km_abox_consistent_ground`: for any closed state of the ground context
  on `trT` and `trA` (`Ground.ClosedGr`), the ontology with the ABox is
  consistent iff the ground context does not hold the empty clause.
-/

namespace ContextCalculus.CBAlg.FrontABox

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.Ground
open ContextCalculus.PropRes

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- An ABox: class assertions and role assertions (possibly over inverse
roles). -/
structure ABox (CN RN Ind : Type) where
  cas : List (GConcept CN RN × Ind)
  ras : List (Role RN × Ind × Ind)

section Sem

variable {D : Type}

def DModelA (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (Ab : ABox CN RN Ind) : Prop :=
  DModel I O ∧ (∀ p ∈ Ab.cas, gext I p.1 (ind p.2)) ∧
    ∀ p ∈ Ab.ras, evalR I p.1 (ind p.2.1) (ind p.2.2)

end Sem

def DConsistentA (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelA I ind O Ab

def DEntailsA (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelA I ind O Ab →
    ∀ d, I.conc A d → I.conc B d

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)
local notation "GAt" => GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind

variable (intro : Concept CN RN → Bool)

/-- The TBox clauses: the clausification and the definer clauses of every
asserted concept. -/
def trT (O : List (Axiom CN RN)) (rs : List RN) (Ab : ABox CN RN Ind) : List OC :=
  tr intro O rs ++ Ab.cas.flatMap (fun p => defs intro (nnf true p.1))

/-- The ground facts of the ABox. -/
def trA (Ab : ABox CN RN Ind) : List GAt :=
  Ab.cas.map (fun p => .c (qn (nnf true p.1)) (.i p.2)) ++
    Ab.ras.map (fun p => .r (rsym p.1) (.i p.2.1) (.i p.2.2))

/-- Inverted roles of the ABox have bridges. -/
def ABoxOK (rs : List RN) (Ab : ABox CN RN Ind) : Prop :=
  (∀ p ∈ Ab.cas, ConOK rs (nnf true p.1)) ∧ ∀ p ∈ Ab.ras, RoleOK rs p.1

variable {intro}

theorem trT_guarded (O : List (Axiom CN RN)) (rs : List RN) (Ab : ABox CN RN Ind) :
    ∀ oc ∈ trT intro O rs Ab, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact tr_guarded intro O rs oc h
  · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h
    exact defs_guarded intro _ oc hp

theorem trA_ind (Ab : ABox CN RN Ind) : ∀ a ∈ trA (CN := CN) (RN := RN) Ab, IndAtom a := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; trivial
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; trivial

variable {O : List (Axiom CN RN)} {rs : List RN} {Ab : ABox CN RN Ind}

/-- The Skolem expansion of a model of the ontology and the ABox. -/
theorem sk_modelA {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : DModelA I ind O Ab) : ModelA (sk I) ind (trT intro O rs Ab) (trA Ab) := by
  refine ⟨fun oc hoc => ?_, fun a ha => ?_⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact sk_model intro I hI.1 rs oc h
    · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h
      exact sk_defs intro I _ oc hp
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      show (sk I).conc (qn (nnf true p.1)) (ind p.2)
      rw [sk_qn]
      have := (ext_nnf I p.1 true (ind p.2)).2 (by simpa using hI.2.1 p hp)
      exact this
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      show (sk I).role (rsym p.1) (ind p.2.1) (ind p.2.2)
      rw [sk_role]
      exact hI.2.2 p hp

/-- The reduct of a model of the clauses and the facts. -/
theorem red_modelA (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    {D : Type} {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelA J ind (trT intro O rs Ab) (trA Ab)) : DModelA (red J) ind O Ab := by
  have htr : Model J (tr intro O rs) := fun oc hoc => hJ.1 oc (List.mem_append_left _ hoc)
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC J oc := fun r hr oc hoc =>
    htr oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  refine ⟨red_model intro hcov hneg htr, fun p hp => ?_, fun p hp => ?_⟩
  · have hdefs : ∀ oc ∈ defs intro (nnf true p.1), HoldsC J oc := fun oc h =>
      hJ.1 oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, h⟩))
    have hf := hJ.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have h1 := (red_ext intro hb _ (hab.1 p hp) hdefs).1 (ind p.2) hf
    simpa using (ext_nnf (red J) p.1 true (ind p.2)).1 h1
  · have hf := hJ.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    exact (evalR_red hb (hab.2 p hp) _ _).2 hf

/-- **The ABox encoding preserves and reflects consistency.** -/
theorem abox_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) :
    DConsistentA O Ab ↔ ConsistentA (trT intro O rs Ab) (trA Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, sk I, ind, sk_modelA hI⟩
  · rintro ⟨D, J, ind, hJ⟩
    exact ⟨D, red J, ind, red_modelA hcov hneg hab hJ⟩

/-- **The ABox encoding preserves and reflects subsumption between class
names.** -/
theorem abox_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (A B : CN) :
    DEntailsA O Ab A B ↔ EntailsA (trT intro O rs Ab) (trA Ab) (.inl A) (.inl B) := by
  constructor
  · intro h D J ind hJ d hA
    exact h D (red J) ind (red_modelA hcov hneg hab hJ) d hA
  · intro h D I ind hI d hA
    exact h D (sk I) ind (sk_modelA hI) d hA

/-- The TBox clauses entail exactly the TBox subsumptions. -/
theorem trT_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O) (A B : CN) :
    DEntails O A B ↔ Entails (trT intro O rs Ab) (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ d hA
    exact h D (red J) (red_model intro hcov hneg
      (fun oc hoc => hJ oc (List.mem_append_left _ hoc))) d hA
  · intro h D I hI d hA
    refine h D (sk I) (fun oc hoc => ?_) d hA
    rcases List.mem_append.1 hoc with h' | h'
    · exact sk_model intro I hI rs oc h'
    · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h'
      exact sk_defs intro I _ oc hp

/-- **Subsumption with an ABox**: `A ⊑ B` holds with the ABox iff the
ontology is inconsistent or the TBox alone entails it. -/
theorem km_abox_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (A B : CN) :
    DEntailsA O Ab A B ↔ ¬ DConsistentA O Ab ∨ DEntails O A B := by
  rw [abox_entails_iff hcov hneg hab, entailsA_iff (trT_guarded O rs Ab),
    abox_consistent_iff hcov hneg hab, trT_entails_iff (Ab := Ab) hcov hneg]

/-- **Consistency with an ABox from the ground context.**  For a closed state
of the ground context and the ordinary contexts on KM's clauses, the
ontology with its ABox is consistent iff the ground context does not hold the
empty clause. -/
theorem km_abox_consistent_ground {Ctx : Type} (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab)
    {st : CState (FSym CN RN) (CSym CN RN) (RSym RN) Ctx}
    {ordC : Ctx → LA (FSym CN RN) (CSym CN RN) (RSym RN) →
      LA (FSym CN RN) (CSym CN RN) (RSym RN) → Prop}
    {rk : Ctx → LA (FSym CN RN) (CSym CN RN) (RSym RN) → ℕ}
    {g : GState (FSym CN RN) (CSym CN RN) (RSym RN) Ind Ctx}
    {ordG : GAt → GAt → Prop} {rkG : GAt → ℕ}
    (hcl : ClosedGr (trT intro O rs Ab) (trA Ab) st ordC g ordG)
    (hclo : ClosedG (trT intro O rs Ab) st ordC) {T : Ctx → Prop} (hT : ShapeT st ordC rk T)
    (tgt0 : ∀ o i v, g.succ o i = some v → T v)
    (hbody : ∀ c ∈ g.S, c.neg = ∅) (hirr : ∀ a, ¬ ordG a a) (hinj : Function.Injective rkG)
    (hord : ∀ c ∈ g.S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ordG a b → rkG a < rkG b)
    (hval : ∀ c ∈ g.S, ValidG (trT intro O rs Ab) (trA Ab) c) :
    DConsistentA O Ab ↔ PClause.bot ∉ g.S := by
  rw [abox_consistent_iff hcov hneg hab]
  exact ground_consistent_iff hcl hclo hT tgt0 (trT_guarded O rs Ab) (trA_ind Ab) hbody hirr
    hinj hord hval

end ContextCalculus.CBAlg.FrontABox
