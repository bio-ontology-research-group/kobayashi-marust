import ContextCalculus.CBAlg.GroundSRI

/-!
# Nominals of negative polarity and negative role assertions

KM's `nominals` route (`KM_NOMINALS=1`) writes a nominal `{o}` as the class
name `__nom__o` (normalise.rs `q`, `nominal_name`: no defining clauses) and
adds DL7 `→ __nom__o(o)` and DL8 `__nom__o(x) → x ≈ o`
(preprocess.rs `nominal_defining_clauses`).  A negative role assertion
`¬R(a, b)` becomes the guard `__nom__a(x) ∧ R(x, y) ∧ __nom__b(y) → ⊥` with
the same two pairs of defining clauses (`guarded_negative_role_assertions`).

When every nominal occurs only negatively (in NNF, `{o}` only under a
negation or on a left-hand side: `∃r.{o} ⊑ A`, `{o} ⊑ C`, `hasValue` on the
left, the guards), no clause has `__nom__o` in a head except the ground fact
DL7.  Then:

* semantically, DL8 can be dropped: a model of the remaining clauses becomes
  a model with `__nom__o = {o}` by shrinking every proxy to its individual
  (`shrink`; the proxies occur only negatively, so every axiom and every
  class assertion stays true, `ext_shrink`), so the clause set without DL8
  has exactly the nominal answers (`nom_consistent_iff`, `nom_entails_iff`);
* in the engine, DL8 never fires with a non-tautological head: its body
  `__nom__o(x)` needs a clause with `__nom__o` in its head, and the only one
  is DL7 in the ground context, where Hyper gives `o ≈ o` (dropped).  So the
  engine's run on KM's clauses is its run on the clauses without DL8, which
  is individual-free: the ground context of `Ground`/`GroundKM` applies
  unchanged (`km_nom_run_consistent`, `km_nom_run_entails`).  This last
  step is an argument about the engine, not a Lean theorem (the Lean model
  has no equality atoms in its clause language).

Source language: ALCHI axioms (`Front.Axiom`), an ABox of class assertions
(any concept) and role assertions over named or inverse roles
(`FrontABox.ABox`), negative role assertions over named roles, and nominals
`{o}` for `o ∈ S` written as the class name `nom o`.
-/

namespace ContextCalculus.CBAlg.NomNeg

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontABox Ground GroundSRI

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-! ## Polarity -/

/-- No positive occurrence of a name in `P` (NNF). -/
def NoPos (P : CN → Prop) : Concept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => ¬ P A
  | .natom _ => True
  | .and C E => NoPos P C ∧ NoPos P E
  | .or C E => NoPos P C ∧ NoPos P E
  | .ex _ C => NoPos P C
  | .all _ C => NoPos P C

/-- An axiom whose names in `P` occur only negatively. -/
def AxNeg (P : CN → Prop) : Axiom CN RN → Prop
  | .sub C E => NoPos P (nnf false C) ∧ NoPos P (nnf true E)
  | .rsub _ _ => True

section Shrink

variable {D : Type} {P : CN → Prop}

theorem evalR_congr {I I' : DInterp CN RN D} (hr : I'.role = I.role) (R : Role RN) (d e : D) :
    evalR I' R d e ↔ evalR I R d e := by
  cases R <;> simp [evalR, hr]

/-- Shrinking names of `P` (and keeping the rest) keeps every concept without
a positive occurrence of `P` true. -/
theorem ext_shrink {I I' : DInterp CN RN D} (hr : I'.role = I.role)
    (hs : ∀ A d, I'.conc A d → I.conc A d) (he : ∀ A, ¬ P A → ∀ d, I.conc A d → I'.conc A d) :
    ∀ C : Concept CN RN, NoPos P C → ∀ d, ext I C d → ext I' C d := by
  intro C
  induction C with
  | top => intro _ _ _; trivial
  | bot => intro _ _ h; exact h
  | atom A => intro hp d h; exact he A hp d h
  | natom A => intro _ d h h'; exact h (hs A d h')
  | and C E ih1 ih2 => intro hp d h; exact ⟨ih1 hp.1 d h.1, ih2 hp.2 d h.2⟩
  | or C E ih1 ih2 =>
    intro hp d h; rcases h with h | h
    · exact Or.inl (ih1 hp.1 d h)
    · exact Or.inr (ih2 hp.2 d h)
  | ex R C ih =>
    intro hp d h; obtain ⟨e, he', hc⟩ := h
    exact ⟨e, (evalR_congr hr R d e).2 he', ih hp e hc⟩
  | all R C ih =>
    intro hp d h e he'; exact ih hp e (h e ((evalR_congr hr R d e).1 he'))

theorem model_shrink {I I' : DInterp CN RN D} (hr : I'.role = I.role)
    (hs : ∀ A d, I'.conc A d → I.conc A d) (he : ∀ A, ¬ P A → ∀ d, I.conc A d → I'.conc A d)
    {O : List (Axiom CN RN)} (hO : ∀ ax ∈ O, AxNeg P ax) (hI : DModel I O) : DModel I' O := by
  classical
  intro ax hax
  have hI' := hI ax hax
  have hn := hO ax hax
  cases ax with
  | sub C E =>
    intro d hC
    have h1 : ext I (nnf false C) d ∨ ext I (nnf true E) d := by
      by_cases h : gext I C d
      · exact Or.inr (by simpa using (ext_nnf I E true d).2 (hI' d h))
      · exact Or.inl (by simpa using (ext_nnf I C false d).2 h)
    rcases h1 with h1 | h1
    · have := ext_shrink hr hs he _ hn.1 d h1
      exact absurd hC (by simpa using (ext_nnf I' C false d).1 this)
    · simpa using (ext_nnf I' E true d).1 (ext_shrink hr hs he _ hn.2 d h1)
  | rsub R S =>
    intro d e h
    exact (evalR_congr hr S d e).2 (hI' d e ((evalR_congr hr R d e).1 h))

end Shrink

/-! ## Nominal semantics -/

variable (nom : Ind → CN) (S : List Ind)

/-- The names that stand for nominals. -/
def NomName (A : CN) : Prop := ∃ o ∈ S, nom o = A

/-- `nom o` denotes `{o}` for every `o ∈ S`. -/
def NomOK {D : Type} (I : DInterp CN RN D) (ind : Ind → D) : Prop :=
  ∀ o ∈ S, ∀ d, I.conc (nom o) d ↔ d = ind o

/-- A model of the ontology, its ABox, its negative role assertions and the
nominals. -/
def DModelN {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) : Prop :=
  DModelA I ind O Ab ∧ NomOK nom S I ind ∧ ∀ p ∈ negs, ¬ I.role p.1 (ind p.2.1) (ind p.2.2)

def DConsistentN (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelN nom S I ind O Ab negs

def DEntailsN (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind))
    (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelN nom S I ind O Ab negs →
    ∀ d, I.conc A d → I.conc B d

/-- The admitted source: nominals only negatively in axioms and class
assertions; negative role assertions between individuals of `S`. -/
def SrcNeg (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) :
    Prop :=
  (∀ ax ∈ O, AxNeg (NomName nom S) ax) ∧ (∀ p ∈ Ab.cas, NoPos (NomName nom S) (nnf true p.1)) ∧
    ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S

open Classical in
/-- Every nominal name shrunk to its individual. -/
noncomputable def shrink {D : Type} (I : DInterp CN RN D) (ind : Ind → D) : DInterp CN RN D :=
  ⟨fun A d => if NomName nom S A then ∃ o ∈ S, nom o = A ∧ d = ind o else I.conc A d, I.role⟩

/-! ## KM's clauses -/

local notation "OC" => OClause (FSym CN RN) (CSym CN RN) (RSym RN)
local notation "GAt" => GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind

/-- KM's guard for `¬R(a, b)`: `__nom__a(x) ∧ R(x, y) ∧ __nom__b(y) → ⊥`. -/
def guard (p : RN × Ind × Ind) : OC :=
  ⟨[.cx (.inl (nom p.2.1)), .out (.inl p.1) (.z 0), .cn (.inl (nom p.2.2)) (.z 0)], []⟩

/-- DL7 `→ __nom__o(o)`. -/
def dl7 (o : Ind) : GAt := .c (.inl (nom o)) (.i o)

variable (intro : Concept CN RN → Bool)

/-- KM's TBox clauses without DL8: the clausification, the definers of the
asserted concepts, and the guards. -/
def trTN (O : List (Axiom CN RN)) (rs : List RN) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) : List OC :=
  trT intro O rs Ab ++ negs.map (guard nom)

/-- KM's ground facts: the ABox and DL7. -/
def trAN (Ab : ABox CN RN Ind) : List GAt := trA Ab ++ S.map (dl7 nom)

variable {nom S intro}

theorem trTN_guarded (O : List (Axiom CN RN)) (rs : List RN) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) : ∀ oc ∈ trTN nom intro O rs Ab negs, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact trT_guarded O rs Ab oc h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    refine ⟨by simp [guard, OA.hasF, OA.term?], ?_⟩
    intro a ha j hj
    refine ⟨.out (.inl p.1) (.z 0), by simp [guard], ?_⟩
    simp only [guard, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp_all [OA.term?, OA.guards]

theorem trAN_ind (Ab : ABox CN RN Ind) : ∀ a ∈ trAN (RN := RN) nom S Ab, IndAtom a := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact trA_ind Ab a h
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 h; trivial

variable {O : List (Axiom CN RN)} {rs : List RN} {Ab : ABox CN RN Ind}
  {negs : List (RN × Ind × Ind)}

theorem shrink_nomOK (hinj : Function.Injective nom) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) : NomOK nom S (shrink nom S I ind) ind := by
  intro o ho d
  unfold shrink
  dsimp only
  rw [if_pos ⟨o, ho, rfl⟩]
  constructor
  · rintro ⟨o', -, h, rfl⟩; rw [hinj h]
  · rintro rfl; exact ⟨o, ho, rfl, rfl⟩

/-- A model of KM's clauses (without DL8) and facts gives, after shrinking the
nominal names, a model of the source with its nominals. -/
theorem nomN_of_clauses (hinj : Function.Injective nom) (hcov : Covers O rs)
    (hneg : NegCover intro O) (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs)
    {D : Type} {J : Interp (FSym CN RN) (CSym CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelA J ind (trTN nom intro O rs Ab negs) (trAN nom S Ab)) :
    DModelN nom S (shrink nom S (red J) ind) ind O Ab negs := by
  classical
  have hJ0 : ModelA J ind (trT intro O rs Ab) (trA Ab) :=
    ⟨fun oc h => hJ.1 oc (List.mem_append_left _ h), fun a h => hJ.2 a (List.mem_append_left _ h)⟩
  have hI := red_modelA hcov hneg hab hJ0
  have h7 : ∀ o ∈ S, J.conc (.inl (nom o)) (ind o) := fun o ho =>
    hJ.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨o, ho, rfl⟩))
  have hr : (shrink nom S (red J) ind).role = (red J).role := rfl
  have hs : ∀ A d, (shrink nom S (red J) ind).conc A d → (red J).conc A d := by
    intro A d h
    change (if NomName nom S A then _ else _) at h
    split_ifs at h with hA
    · obtain ⟨o, ho, rfl, rfl⟩ := h; exact h7 o ho
    · exact h
  have he : ∀ A, ¬ NomName nom S A → ∀ d, (red J).conc A d →
      (shrink nom S (red J) ind).conc A d := by
    intro A hA d h
    change (if NomName nom S A then _ else _)
    rw [if_neg hA]; exact h
  refine ⟨⟨model_shrink hr hs he hsrc.1 hI.1, fun p hp => ?_, fun p hp => ?_⟩,
    shrink_nomOK hinj _ _, fun p hp hR => ?_⟩
  · have h1 := (ext_nnf (red J) p.1 true (ind p.2)).2 (by simpa using hI.2.1 p hp)
    have h2 := ext_shrink hr hs he _ (hsrc.2.1 p hp) _ h1
    simpa using (ext_nnf (shrink nom S (red J) ind) p.1 true (ind p.2)).1 h2
  · exact (evalR_congr hr p.1 _ _).2 (hI.2.2 p hp)
  · obtain ⟨a, ha', -⟩ := hJ.1 (guard nom p) (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      (ind p.2.1) (fun _ => ind p.2.2) (by
        intro a ha
        simp only [guard, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact h7 _ (hsrc.2.2 p hp).1
        · exact hR
        · exact h7 _ (hsrc.2.2 p hp).2)
    simp [guard] at ha'

/-- A model of the source with its nominals is (after the Skolem expansion) a
model of KM's clauses and facts. -/
theorem clauses_of_nomN {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hsrc : SrcNeg nom S O Ab negs) (hI : DModelN nom S I ind O Ab negs) :
    ModelA (sk I) ind (trTN nom intro O rs Ab negs) (trAN nom S Ab) := by
  have h0 := sk_modelA (intro := intro) (rs := rs) hI.1
  refine ⟨fun oc hoc => ?_, fun a ha => ?_⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact h0.1 oc h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      intro d e hb
      have h1 : I.conc (nom p.2.1) d := hb (.cx (.inl (nom p.2.1))) (by simp [guard])
      have h2 : I.role p.1 d (e 0) := hb (.out (.inl p.1) (.z 0)) (by simp [guard])
      have h3 : I.conc (nom p.2.2) (e 0) := hb (.cn (.inl (nom p.2.2)) (.z 0)) (by simp [guard])
      rw [(hI.2.1 _ (hsrc.2.2 p hp).1 d).1 h1, (hI.2.1 _ (hsrc.2.2 p hp).2 _).1 h3] at h2
      exact absurd h2 (hI.2.2 p hp)
  · rcases List.mem_append.1 ha with h | h
    · exact h0.2 a h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
      exact (hI.2.1 o ho (ind o)).2 rfl

/-- **Consistency**: the ontology with its nominals, ABox and negative role
assertions is consistent iff KM's clauses without DL8 and its facts are. -/
theorem nom_consistent_iff (hinj : Function.Injective nom) (hcov : Covers O rs)
    (hneg : NegCover intro O) (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) :
    DConsistentN nom S O Ab negs ↔ ConsistentA (trTN nom intro O rs Ab negs) (trAN nom S Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, sk I, ind, clauses_of_nomN hsrc hI⟩
  · rintro ⟨D, J, ind, hJ⟩
    exact ⟨D, _, ind, nomN_of_clauses hinj hcov hneg hab hsrc hJ⟩

/-- **Subsumption** between class names that are not nominals. -/
theorem nom_entails_iff (hinj : Function.Injective nom) (hcov : Covers O rs)
    (hneg : NegCover intro O) (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    DEntailsN nom S O Ab negs A B ↔
      EntailsA (trTN nom intro O rs Ab negs) (trAN nom S Ab) (.inl A) (.inl B) := by
  classical
  constructor
  · intro h D J ind hJ d hAd
    have hm := nomN_of_clauses hinj hcov hneg hab hsrc hJ
    have h1 : (shrink nom S (red J) ind).conc A d := by
      change (if NomName nom S A then _ else _); rw [if_neg hA]; exact hAd
    have h2 := h D _ ind hm d h1
    change (if NomName nom S B then _ else _) at h2
    rw [if_neg hB] at h2; exact h2
  · intro h D I ind hI d hAd
    exact h D (sk I) ind (clauses_of_nomN hsrc hI) d hAd

/-! ## `DifferentIndividuals`

KM writes `DifferentIndividuals(a, b)` as the ground constraint `a ≈ b → ⊥`.
In the admitted language no clause derives an equation (DL8 gives only
`o ≈ o`), so the constraint never fires.  Semantically it changes nothing:
every model has a copy in which distinct individuals denote distinct
elements (`copyI`: one fresh element per individual, a copy of its value). -/

section Diff

variable {D : Type}

/-- The value in the original model of an element of the copy. -/
def pr (ind : Ind → D) : D ⊕ Ind → D
  | .inl d => d
  | .inr o => ind o

variable (nom S) in
open Classical in
/-- The copy: one fresh element per individual; nominal names denote the
fresh elements. -/
noncomputable def copyI (I : DInterp CN RN D) (ind : Ind → D) : DInterp CN RN (D ⊕ Ind) :=
  ⟨fun A x => if NomName nom S A then ∃ o ∈ S, nom o = A ∧ x = .inr o else I.conc A (pr ind x),
    fun r x y => I.role r (pr ind x) (pr ind y)⟩

theorem evalR_copy (I : DInterp CN RN D) (ind : Ind → D) (R : Role RN) (x y : D ⊕ Ind) :
    evalR (copyI nom S I ind) R x y ↔ evalR I R (pr ind x) (pr ind y) := by
  cases R <;> exact Iff.rfl

theorem ext_copy {I : DInterp CN RN D} {ind : Ind → D} (hN : NomOK nom S I ind) :
    ∀ C : Concept CN RN, NoPos (NomName nom S) C → ∀ x, ext I C (pr ind x) →
      ext (copyI nom S I ind) C x := by
  classical
  intro C
  induction C with
  | top => intro _ _ _; trivial
  | bot => intro _ _ h; exact h
  | atom A =>
    intro hp x h
    change (if NomName nom S A then _ else _); rw [if_neg hp]; exact h
  | natom A =>
    intro _ x h h'
    change (if NomName nom S A then _ else _) at h'
    split_ifs at h' with hA
    · obtain ⟨o, ho, rfl, rfl⟩ := h'
      exact h ((hN o ho _).2 rfl)
    · exact h h'
  | and C E ih1 ih2 => intro hp x h; exact ⟨ih1 hp.1 x h.1, ih2 hp.2 x h.2⟩
  | or C E ih1 ih2 =>
    intro hp x h; rcases h with h | h
    · exact Or.inl (ih1 hp.1 x h)
    · exact Or.inr (ih2 hp.2 x h)
  | ex R C ih =>
    intro hp x h; obtain ⟨e, he, hc⟩ := h
    exact ⟨.inl e, (evalR_copy (nom := nom) (S := S) I ind R x (.inl e)).2 he, ih hp (.inl e) hc⟩
  | all R C ih =>
    intro hp x h y hy; exact ih hp y (h _ ((evalR_copy (nom := nom) (S := S) I ind R x y).1 hy))

/-- The copy is a model with an injective naming of the individuals. -/
theorem copy_modelN (hinj : Function.Injective nom) (hsrc : SrcNeg nom S O Ab negs)
    {I : DInterp CN RN D} {ind : Ind → D} (hI : DModelN nom S I ind O Ab negs) :
    DModelN nom S (copyI nom S I ind) Sum.inr O Ab negs := by
  classical
  have hN := hI.2.1
  refine ⟨⟨fun ax hax => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun o ho x => ?_, fun p hp => ?_⟩
  · have hI' := hI.1.1 ax hax
    have hn := hsrc.1 ax hax
    cases ax with
    | sub C E =>
      intro x hC
      have h1 : ext I (nnf false C) (pr ind x) ∨ ext I (nnf true E) (pr ind x) := by
        by_cases h : gext I C (pr ind x)
        · exact Or.inr (by simpa using (ext_nnf I E true _).2 (hI' _ h))
        · exact Or.inl (by simpa using (ext_nnf I C false _).2 h)
      rcases h1 with h1 | h1
      · have := ext_copy hN _ hn.1 x h1
        exact absurd hC (by simpa using (ext_nnf (copyI nom S I ind) C false x).1 this)
      · simpa using (ext_nnf (copyI nom S I ind) E true x).1 (ext_copy hN _ hn.2 x h1)
    | rsub R T =>
      intro x y h
      exact (evalR_copy (nom := nom) (S := S) I ind T x y).2 (hI' _ _ ((evalR_copy (nom := nom) (S := S) I ind R x y).1 h))
  · have h1 := (ext_nnf I p.1 true (ind p.2)).2 (by simpa using hI.1.2.1 p hp)
    have h2 := ext_copy hN _ (hsrc.2.1 p hp) (.inr p.2) h1
    simpa using (ext_nnf (copyI nom S I ind) p.1 true (.inr p.2)).1 h2
  · exact (evalR_copy (nom := nom) (S := S) I ind p.1 _ _).2 (hI.1.2.2 p hp)
  · change (if NomName nom S (nom o) then _ else _) ↔ _
    rw [if_pos ⟨o, ho, rfl⟩]
    constructor
    · rintro ⟨o', -, h, rfl⟩; rw [hinj h]
    · rintro rfl; exact ⟨o, ho, rfl, rfl⟩
  · exact hI.2.2 p hp

end Diff

variable (nom S) in
/-- Consistency with `DifferentIndividuals` pairs `diffs`. -/
def DConsistentND (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind))
    (diffs : List (Ind × Ind)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelN nom S I ind O Ab negs ∧
    ∀ p ∈ diffs, ind p.1 ≠ ind p.2

variable (nom S) in
def DEntailsND (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind))
    (diffs : List (Ind × Ind)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DModelN nom S I ind O Ab negs →
    (∀ p ∈ diffs, ind p.1 ≠ ind p.2) → ∀ d, I.conc A d → I.conc B d

/-- `DifferentIndividuals` between distinct names changes no answer. -/
theorem diff_consistent_iff (hinj : Function.Injective nom) (hsrc : SrcNeg nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2) :
    DConsistentND nom S O Ab negs diffs ↔ DConsistentN nom S O Ab negs := by
  constructor
  · rintro ⟨D, I, ind, hI, -⟩; exact ⟨D, I, ind, hI⟩
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨_, _, _, copy_modelN hinj hsrc hI, fun p hp h => hd p hp (Sum.inr_injective h)⟩

theorem diff_entails_iff (hinj : Function.Injective nom) (hsrc : SrcNeg nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    DEntailsND nom S O Ab negs diffs A B ↔ DEntailsN nom S O Ab negs A B := by
  classical
  constructor
  · intro h D I ind hI d hAd
    have h2 := h _ _ _ (copy_modelN hinj hsrc hI)
      (fun p hp h => hd p hp (Sum.inr_injective h)) (.inl d) (by
        change (if NomName nom S A then _ else _); rw [if_neg hA]; exact hAd)
    change (if NomName nom S B then _ else _) at h2
    rw [if_neg hB] at h2; exact h2
  · intro h D I ind hI _ d hAd; exact h D I ind hI d hAd

/-! ## The engine's run -/

section EndToEnd

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind]

variable (CN RN) in
/-- Every class name is interned. -/
def namesN : Finset (CSym CN RN) := Finset.univ.image (fun A : CN => (Sum.inl A : CSym CN RN))

theorem mem_N {L : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))}
    {Af : List (GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind)} (A : CN) :
    (.inl A : CSym CN RN) ∈ symsCG L Af (namesN CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

variable {L : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))}
  {Af : List (GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesN CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesN CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **Nominals of negative polarity and negative role assertions, end to
end: consistency.**  For ALCHI axioms and class assertions in which every
nominal occurs only negatively, role assertions and negative role
assertions, the ontology is consistent iff the saturated ground context of
the engine's run on KM's clauses without DL8 (`L = trTN …`) and its facts
with DL7 (`Af = trAN …`) does not hold the empty clause. -/
theorem km_nom_run_consistent (hL : L = trTN nom intro O rs Ab negs) (hAf : Af = trAN nom S Ab)
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) (hirr : ∀ a, ¬ ordG a a)
    (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    DConsistentN nom S O Ab negs ↔
      PClause.bot ∉ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).1 := by
  subst hL hAf
  rw [nom_consistent_iff hinj hcov hneg hab hsrc,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (trAN_ind Ab))]
  exact km_ground_consistent_iff (finLG_guarded (trTN_guarded O rs Ab negs)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (trAN_ind Ab)) hirr htrans

/-- **End to end: subsumption.**  For class names `A`, `B` that are not
nominals, `A ⊑ B` holds in the ontology with its nominals, ABox and negative
role assertions iff the saturated ground context holds the empty clause, or
the query context of `A` holds the empty clause or `→ B(x)`. -/
theorem km_nom_run_entails (hL : L = trTN nom intro O rs Ab negs) (hAf : Af = trAN nom S Ab)
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) (hirr : ∀ a, ¬ ordG a a)
    (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    DEntailsN nom S O Ab negs A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull (symsCG L Af (namesN CN RN)) (.inl A)))) ∨
        unitC (.cx (pull (symsCG L Af (namesN CN RN)) (.inl B))) ∈
          (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull (symsCG L Af (namesN CN RN)) (.inl A))))) := by
  subst hL hAf
  rw [nom_entails_iff hinj hcov hneg hab hsrc hA hB,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (trAN_ind Ab)) (mem_N A) (mem_N B)]
  exact km_ground_entailsA_iff (finLG_guarded (trTN_guarded O rs Ab negs)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (trAN_ind Ab)) hirr htrans _ _ (fun _ h => h)

/-- **With `DifferentIndividuals`.**  KM's constraints `a ≈ b → ⊥` never
fire here; the run without them gives consistency with them. -/
theorem km_nomD_run_consistent (hL : L = trTN nom intro O rs Ab negs) (hAf : Af = trAN nom S Ab)
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) {diffs : List (Ind × Ind)}
    (hd : ∀ p ∈ diffs, p.1 ≠ p.2) (hirr : ∀ a, ¬ ordG a a)
    (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    DConsistentND nom S O Ab negs diffs ↔
      PClause.bot ∉ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).1 := by
  rw [diff_consistent_iff hinj hsrc hd]
  exact km_nom_run_consistent hL hAf hinj hcov hneg hab hsrc hirr htrans

theorem km_nomD_run_entails (hL : L = trTN nom intro O rs Ab negs) (hAf : Af = trAN nom S Ab)
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hsrc : SrcNeg nom S O Ab negs) {diffs : List (Ind × Ind)}
    (hd : ∀ p ∈ diffs, p.1 ≠ p.2) (hirr : ∀ a, ¬ ordG a a)
    (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    DEntailsND nom S O Ab negs diffs A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull (symsCG L Af (namesN CN RN)) (.inl A)))) ∨
        unitC (.cx (pull (symsCG L Af (namesN CN RN)) (.inl B))) ∈
          (kmGRun L Af (namesN CN RN) fr rr bwd fwd ordG).2
            (.inl (some (pull (symsCG L Af (namesN CN RN)) (.inl A))))) := by
  rw [diff_entails_iff hinj hsrc hd hA hB]
  exact km_nom_run_entails hL hAf hinj hcov hneg hab hsrc hirr htrans hA hB

end EndToEnd

end ContextCalculus.CBAlg.NomNeg
