import ContextCalculus.CBAlg.ComposedX

/-!
# Inert data in KM's abstraction (`docs/CB-ALGORITHM-PROOF.md` section 4.61)

KM's frontend does not erase data: it hands the CB engine the `__dt__`
abstraction, in which a data property is an ordinary role (`u(x, y)`), a
datatype or literal is a class name (`__dt__integer`, `__dt__val__"1"`),
and the datatype map becomes clauses among those names (membership
`val → D`, clashes `D ∧ E → ⊥`, finite covers `D → ⋁ vals`: each has a
datatype name in its body). That abstraction is an `SrcX` source `s`; the
router's theorems speak about it. This file shows that when the data roles
`U` and the datatype names `Dn` occur only in positions that never force a
data value, `s` has the same class answers as its erasure `eraseS s`, in
which every such construct is replaced by its value under empty data roles
and empty datatype names. Together with `DataInert` (the OWL two-sorted
semantics of the source has the answers of its erasure) this closes the
chain for the inert data inputs: OWL answers = answers of the data-free
ontology = answers of KM's abstraction = KM's published answers (router).

* `gerase`, `Inert`, `Kill`, `AxInert`, `XOK`, `InertOK`.
* **`gext_erase_mono`**, **`gext_empty_erase`**, `gext_kill`.
* **`fmodelX_erase`**: a model of `s` is a model of `eraseS s`;
  **`fmodelX_of_erase`**: emptying `U` and `Dn` in a model of `eraseS s`
  gives a model of `s`.
* **`fentailsX_erase_iff`**, **`fconsistentX_erase_iff`**.
* Non-vacuity `NV`: KM's abstraction of the probe `s47_probes/d1`
  (data domain, range, functionality, `∀u.string`, a datatype clash, a
  negative `hasValue` in a union) is inert, and `A ⊑ C` is read off the
  erasure.
-/

namespace ContextCalculus.CBAlg.DataInertX

open ContextCalculus.CBAlg FrontRIA Front FrontQG FrontSRIQG FrontSRIQ FrontABox AboxSep Composed
  ComposedI ComposedX FrontSelf NomNeg

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type}

/-- The role name of a role. -/
def rb : Role RN → RN
  | .name r => r
  | .inv r => r

/-- The role name of a role symbol. -/
def rbS : RSym RN → RN
  | .inl r => r
  | .inr r => r

section Defs

variable (U : RN → Prop) (Dn : CN → Prop)

open Classical in
/-- Every data construct replaced by its value under empty data roles and
datatype names. -/
noncomputable def gerase : GConcept CN RN → GConcept CN RN
  | .top => .top
  | .bot => .bot
  | .atom A => if Dn A then .bot else .atom A
  | .not C => .not (gerase C)
  | .and C E => .and (gerase C) (gerase E)
  | .or C E => .or (gerase C) (gerase E)
  | .ex R C => if U (rb R) then .bot else .ex R (gerase C)
  | .all R C => if U (rb R) then .top else .all R (gerase C)

/-- The concept forces no data value at polarity `p`. -/
def Inert : Bool → GConcept CN RN → Prop
  | _, .top => True
  | _, .bot => True
  | p, .atom A => Dn A → p = false
  | p, .not C => Inert (!p) C
  | p, .and C E => Inert p C ∧ Inert p E
  | p, .or C E => Inert p C ∧ Inert p E
  | p, .ex R C => (U (rb R) → p = false) ∧ (¬ U (rb R) → Inert p C)
  | p, .all R C => (U (rb R) → p = true) ∧ (¬ U (rb R) → Inert p C)

/-- The erasure of the concept is empty (a datatype clause's body). -/
def Kill : GConcept CN RN → Prop
  | .bot => True
  | .atom A => Dn A
  | .and C E => Kill C ∨ Kill E
  | .or C E => Kill C ∧ Kill E
  | .ex R C => U (rb R) ∨ Kill C
  | _ => False

def AxInert : Axiom CN RN → Prop
  | .sub C E => (Inert U Dn false C ∧ Inert U Dn true E) ∨ Kill U Dn C
  | .rsub R S => U (rb S) → U (rb R)

open Classical in
noncomputable def eraseAx : Axiom CN RN → Axiom CN RN
  | .sub C E => .sub (gerase U Dn C) (gerase U Dn E)
  | .rsub R S => if U (rb R) then .sub .top .top else .rsub R S

/-- No data role and no datatype name in an NNF concept. -/
def CFree : Concept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => ¬ Dn A
  | .natom A => ¬ Dn A
  | .and C E => CFree C ∧ CFree E
  | .or C E => CFree C ∧ CFree E
  | .ex R C => ¬ U (rb R) ∧ CFree C
  | .all R C => ¬ U (rb R) ∧ CFree C

/-- The role of a number-restriction axiom is a data role. -/
def OnU : CAxG CN RN → Prop
  | .atLeast _ _ r _ => U (rb r)
  | .atMost _ _ r _ => U (rb r)
  | .atLeastRec _ r _ _ => U (rb r)
  | .func r => U (rb r)

/-- Number restrictions on data roles never force a value (at-most,
functionality, left-hand at-least with `n ≥ 1`); the others mention no data. -/
def XOK : CAxG CN RN → Prop
  | .atLeast _ A r C => ¬ U (rb r) ∧ CFree U Dn A ∧ CFree U Dn C
  | .atMost _ A r C => U (rb r) ∨ (CFree U Dn A ∧ CFree U Dn C)
  | .atLeastRec n r C A => (U (rb r) ∧ 1 ≤ n) ∨ (¬ U (rb r) ∧ CFree U Dn A ∧ CFree U Dn C)
  | .func _ => True

def SelfOKU : SelfAx CN RN → Prop
  | .sub A R => ¬ Dn A ∧ ¬ U (rb R)
  | .sup R A => ¬ Dn A ∧ ¬ U (rb R)
  | .neg A R => ¬ Dn A ∧ ¬ U (rb R)
  | .refl R => ¬ U (rb R)
  | .irr R => ¬ U (rb R)

open Classical in
/-- The erased source: concepts erased, number restrictions and role
inclusions on data roles dropped. -/
noncomputable def eraseS (s : SrcX CN RN Ind) : SrcX CN RN Ind :=
  ⟨⟨⟨s.src.base.O.map (eraseAx U Dn), s.src.base.X.filter (fun ax => decide (¬ OnU U ax)),
    ⟨s.src.base.Rb.sub.filter (fun p => decide (¬ U (rbS p.1) ∧ ¬ U (rbS p.2))), s.src.base.Rb.chain⟩,
    ⟨s.src.base.Ab.cas.map (fun p => (gerase U Dn p.1, p.2)), s.src.base.Ab.ras⟩,
    s.src.base.S, s.src.base.negs, s.src.base.diffs⟩, s.src.sames⟩, s.selfs⟩

/-- The source's data roles and datatype names never force anything. -/
def InertOK (nom : Ind → CN) (s : SrcX CN RN Ind) : Prop :=
  (∀ ax ∈ s.src.base.O, AxInert U Dn ax) ∧ (∀ ax ∈ s.src.base.X, XOK U Dn ax) ∧
    (∀ p ∈ s.src.base.Rb.sub, U (rbS p.2) → U (rbS p.1)) ∧
    (∀ p ∈ s.src.base.Rb.chain, ¬ U (rbS p.1) ∧ ¬ U (rbS p.2.1) ∧ ¬ U (rbS p.2.2)) ∧
    (∀ p ∈ s.src.base.Ab.cas, Inert U Dn true p.1) ∧ (∀ p ∈ s.src.base.Ab.ras, ¬ U (rb p.1)) ∧
    (∀ o ∈ s.src.base.S, ¬ Dn (nom o)) ∧ ∀ x ∈ s.selfs, SelfOKU U Dn x

end Defs

section Sem

variable {U : RN → Prop} {Dn : CN → Prop} {D : Type}

/-- Data roles and datatype names emptied. -/
def emptyU (U : RN → Prop) (Dn : CN → Prop) (I : DInterp CN RN D) : DInterp CN RN D :=
  ⟨fun A d => ¬ Dn A ∧ I.conc A d, fun r d e => ¬ U r ∧ I.role r d e⟩

theorem evalR_empty (I : DInterp CN RN D) (R : Role RN) (d e : D) :
    evalR (emptyU U Dn I) R d e ↔ ¬ U (rb R) ∧ evalR I R d e := by
  cases R <;> rfl

theorem gext_erase_mono (I : DInterp CN RN D) :
    ∀ (C : GConcept CN RN) (p : Bool), Inert U Dn p C → ∀ d,
      (p = true → gext I C d → gext I (gerase U Dn C) d) ∧
        (p = false → gext I (gerase U Dn C) d → gext I C d) := by
  intro C
  induction C with
  | top => intro p _ d; exact ⟨fun _ h => h, fun _ h => h⟩
  | bot => intro p _ d; exact ⟨fun _ h => h, fun _ h => h⟩
  | atom A =>
    intro p h d
    by_cases hA : Dn A
    · have hp := h hA; subst hp
      simp only [gerase, if_pos hA]
      exact ⟨fun e => absurd e (by decide), fun _ hb => hb.elim⟩
    · simp only [gerase, if_neg hA]; exact ⟨fun _ h => h, fun _ h => h⟩
  | not C ih =>
    intro p h d
    have ih' := ih (!p) h d
    cases p
    · exact ⟨fun e => absurd e (by decide), fun _ hn hc => hn (ih'.1 rfl hc)⟩
    · exact ⟨fun _ hn hc => hn (ih'.2 rfl hc), fun e => absurd e (by decide)⟩
  | and C E ih1 ih2 =>
    intro p h d
    have h1 := ih1 p h.1 d
    have h2 := ih2 p h.2 d
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or C E ih1 ih2 =>
    intro p h d
    have h1 := ih1 p h.1 d
    have h2 := ih2 p h.2 d
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | ex R C ih =>
    intro p h d
    by_cases hU : U (rb R)
    · have hp := h.1 hU; subst hp
      simp only [gerase, if_pos hU]
      exact ⟨fun e => absurd e (by decide), fun _ hb => hb.elim⟩
    · have ih' := fun e => ih p (h.2 hU) e
      simp only [gerase, if_neg hU]
      exact ⟨fun hp ⟨e, he, hc⟩ => ⟨e, he, (ih' e).1 hp hc⟩,
        fun hp ⟨e, he, hc⟩ => ⟨e, he, (ih' e).2 hp hc⟩⟩
  | all R C ih =>
    intro p h d
    by_cases hU : U (rb R)
    · have hp := h.1 hU; subst hp
      simp only [gerase, if_pos hU]
      exact ⟨fun _ _ => trivial, fun e => absurd e (by decide)⟩
    · have ih' := fun e => ih p (h.2 hU) e
      simp only [gerase, if_neg hU]
      exact ⟨fun hp hA e he => (ih' e).1 hp (hA e he), fun hp hA e he => (ih' e).2 hp (hA e he)⟩

theorem gext_empty_erase (I : DInterp CN RN D) :
    ∀ (C : GConcept CN RN) d, gext (emptyU U Dn I) C d ↔ gext I (gerase U Dn C) d := by
  intro C
  induction C with
  | top => intro d; exact Iff.rfl
  | bot => intro d; exact Iff.rfl
  | atom A =>
    intro d
    by_cases hA : Dn A
    · simp only [gerase, if_pos hA, gext, emptyU]; exact ⟨fun h => h.1 hA, fun h => h.elim⟩
    · simp only [gerase, if_neg hA, gext, emptyU]; exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
  | not C ih => intro d; simp only [gext, gerase]; rw [ih]
  | and C E ih1 ih2 => intro d; simp only [gext, gerase]; rw [ih1, ih2]
  | or C E ih1 ih2 => intro d; simp only [gext, gerase]; rw [ih1, ih2]
  | ex R C ih =>
    intro d
    by_cases hU : U (rb R)
    · simp only [gerase, if_pos hU, gext]
      exact ⟨fun ⟨e, he, _⟩ => ((evalR_empty I R d e).1 he).1 hU, fun h => h.elim⟩
    · simp only [gerase, if_neg hU, gext]
      constructor
      · rintro ⟨e, he, hc⟩; exact ⟨e, ((evalR_empty I R d e).1 he).2, (ih e).1 hc⟩
      · rintro ⟨e, he, hc⟩; exact ⟨e, (evalR_empty I R d e).2 ⟨hU, he⟩, (ih e).2 hc⟩
  | all R C ih =>
    intro d
    by_cases hU : U (rb R)
    · simp only [gerase, if_pos hU, gext]
      exact ⟨fun _ => trivial, fun _ e he => absurd hU ((evalR_empty I R d e).1 he).1⟩
    · simp only [gerase, if_neg hU, gext]
      constructor
      · intro hA e he; exact (ih e).1 (hA e ((evalR_empty I R d e).2 ⟨hU, he⟩))
      · intro hA e he; exact (ih e).2 (hA e ((evalR_empty I R d e).1 he).2)

theorem gext_kill (I : DInterp CN RN D) :
    ∀ (C : GConcept CN RN), Kill U Dn C → ∀ d, ¬ gext I (gerase U Dn C) d := by
  intro C
  induction C with
  | bot => intro _ d h; exact h
  | atom A => intro h d; simp only [gerase, if_pos (show Dn A from h)]; exact id
  | and C E ih1 ih2 =>
    intro h d hc
    rcases h with h | h
    · exact ih1 h d hc.1
    · exact ih2 h d hc.2
  | or C E ih1 ih2 =>
    intro h d hc
    rcases hc with hc | hc
    · exact ih1 h.1 d hc
    · exact ih2 h.2 d hc
  | ex R C ih =>
    intro h d hc
    by_cases hU : U (rb R)
    · simp only [gerase, if_pos hU] at hc; exact hc
    · simp only [gerase, if_neg hU] at hc
      obtain ⟨e, -, he⟩ := hc
      exact ih (h.resolve_left hU) e he
  | top => intro h; exact h.elim
  | not C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

theorem ext_empty (I : DInterp CN RN D) :
    ∀ (C : Concept CN RN), CFree U Dn C → ∀ d, ext (emptyU U Dn I) C d ↔ ext I C d := by
  intro C
  induction C with
  | top => intro _ d; exact Iff.rfl
  | bot => intro _ d; exact Iff.rfl
  | atom A => intro h d; simp only [ext, emptyU]; exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩
  | natom A => intro h d; simp only [ext, emptyU]; exact ⟨fun h' h'' => h' ⟨h, h''⟩, fun h' h'' => h' h''.2⟩
  | and C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h d; simp only [ext]
    constructor
    · rintro ⟨e, he, hc⟩; exact ⟨e, ((evalR_empty I R d e).1 he).2, (ih h.2 e).1 hc⟩
    · rintro ⟨e, he, hc⟩; exact ⟨e, (evalR_empty I R d e).2 ⟨h.1, he⟩, (ih h.2 e).2 hc⟩
  | all R C ih =>
    intro h d; simp only [ext]
    constructor
    · intro hA e he; exact (ih h.2 e).1 (hA e ((evalR_empty I R d e).2 ⟨h.1, he⟩))
    · intro hA e he; exact (ih h.2 e).2 (hA e ((evalR_empty I R d e).1 he).2)

theorem als_empty (I : DInterp CN RN D) {n : ℕ} {r : Role RN} {C : Concept CN RN} (hr : ¬ U (rb r))
    (hC : CFree U Dn C) (d : D) : ALS (emptyU U Dn I) n r C d ↔ ALS I n r C d := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun i => ⟨((evalR_empty I r d _).1 (h i).1).2, (ext_empty I C hC _).1 (h i).2⟩⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun i => ⟨(evalR_empty I r d _).2 ⟨hr, (h i).1⟩, (ext_empty I C hC _).2 (h i).2⟩⟩

theorem als_emptyU (I : DInterp CN RN D) {n : ℕ} {r : Role RN} {C : Concept CN RN} (hr : U (rb r))
    (hn : 1 ≤ n) (d : D) : ¬ ALS (emptyU U Dn I) n r C d := by
  rintro ⟨f, -, h⟩
  exact ((evalR_empty I r d _).1 (h ⟨0, hn⟩).1).1 hr

theorem gholds_empty {I : DInterp CN RN D} {ax : CAxG CN RN} (hx : XOK U Dn ax) (h : GHolds I ax) :
    GHolds (emptyU U Dn I) ax := by
  cases ax with
  | atLeast n A r C =>
    intro d hA
    exact (als_empty I hx.1 hx.2.2 d).2 (h d ((ext_empty I A hx.2.1 d).1 hA))
  | atMost n A r C =>
    intro d hA hc
    rcases hx with hU | ⟨hAf, hCf⟩
    · exact als_emptyU I hU (by omega) d hc
    · by_cases hU : U (rb r)
      · exact als_emptyU I hU (by omega) d hc
      · exact h d ((ext_empty I A hAf d).1 hA) ((als_empty I hU hCf d).1 hc)
  | atLeastRec n r C A =>
    intro d hc
    rcases hx with ⟨hU, hn⟩ | ⟨hU, hAf, hCf⟩
    · exact (als_emptyU I hU hn d hc).elim
    · exact (ext_empty I A hAf d).2 (h d ((als_empty I hU hCf d).1 hc))
  | func r =>
    intro d e₁ e₂ h₁ h₂
    exact h d e₁ e₂ ((evalR_empty I r d e₁).1 h₁).2 ((evalR_empty I r d e₂).1 h₂).2

theorem skRole_empty (I : DInterp CN RN D) (p : RSym RN) (d e : D) :
    (rI (emptyU U Dn I)).role p d e ↔ ¬ U (rbS p) ∧ (rI I).role p d e := by
  cases p <;> rfl

theorem selfHolds_empty {I : DInterp CN RN D} {x : SelfAx CN RN} (hx : SelfOKU U Dn x)
    (h : SelfHolds I x) : SelfHolds (emptyU U Dn I) x := by
  cases x with
  | sub A R =>
    intro d hA; exact (evalR_empty I R d d).2 ⟨hx.2, h d hA.2⟩
  | sup R A =>
    intro d hR; exact ⟨hx.1, h d ((evalR_empty I R d d).1 hR).2⟩
  | neg A R =>
    intro d hA hR; exact h d hA.2 ((evalR_empty I R d d).1 hR).2
  | refl R => intro d; exact (evalR_empty I R d d).2 ⟨hx, h d⟩
  | irr R => intro d hR; exact h d ((evalR_empty I R d d).1 hR).2

variable (nom : Ind → CN)

/-- **A model of the source is a model of its erasure.** -/
theorem fmodelX_erase {s : SrcX CN RN Ind} (h : InertOK U Dn nom s) {I : DInterp CN RN D}
    {ind : Ind → D} (hm : FModelX nom I ind s) : FModelX nom I ind (eraseS U Dn s) := by
  classical
  obtain ⟨hO, -, -, -, hcas, -, -, -⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩ := hm
  refine ⟨⟨⟨⟨⟨⟨?_, fun ax hax => hX ax (List.mem_filter.1 hax).1⟩, ⟨fun p hp => hR.1 p
    (List.mem_filter.1 hp).1, hR.2⟩⟩, ?_, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩
  · intro ax hax
    obtain ⟨ax, hax0, rfl⟩ := List.mem_map.1 hax
    have hi := hO ax hax0
    have hs := hD ax hax0
    cases ax with
    | sub C E =>
      intro d hC
      rcases hi with ⟨h1, h2⟩ | hk
      · exact (gext_erase_mono I E true h2 d).1 rfl (hs d ((gext_erase_mono I C false h1 d).2 rfl hC))
      · exact (gext_kill I C hk d hC).elim
    | rsub R S =>
      by_cases hU : U (rb R)
      · simp only [eraseAx, if_pos hU]; intro d _; trivial
      · simp only [eraseAx, if_neg hU]; exact hs
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (gext_erase_mono I q.1 true (hcas q hq) _).1 rfl (hc q hq)

/-- **Emptying the data roles and datatype names of a model of the erasure
gives a model of the source.** -/
theorem fmodelX_of_erase {s : SrcX CN RN Ind} (h : InertOK U Dn nom s) {I : DInterp CN RN D}
    {ind : Ind → D} (hm : FModelX nom I ind (eraseS U Dn s)) : FModelX nom (emptyU U Dn I) ind s := by
  classical
  obtain ⟨hO, hXo, hsub, hch, hcas, hras, hS, hself⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩ := hm
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, hid⟩, ?_, ?_, hd⟩, hsa⟩, ?_⟩
  · intro ax hax
    have hi := hO ax hax
    have he := hD (eraseAx U Dn ax) (List.mem_map.2 ⟨ax, hax, rfl⟩)
    cases ax with
    | sub C E =>
      intro d hC
      exact (gext_empty_erase I E d).2 (he d ((gext_empty_erase I C d).1 hC))
    | rsub R S =>
      intro d e hRe
      have hRe' := (evalR_empty I R d e).1 hRe
      have hU : ¬ U (rb R) := hRe'.1
      simp only [eraseAx, if_neg hU] at he
      exact (evalR_empty I S d e).2 ⟨fun hS => hU (hi hS), he d e hRe'.2⟩
  · intro ax hax
    by_cases hU : OnU U ax
    · cases ax with
      | atLeast n A r C => exact absurd hU (hXo _ hax).1
      | atMost n A r C =>
        intro d _ hc'; exact als_emptyU I hU (by omega) d hc'
      | atLeastRec n r C A =>
        rcases hXo _ hax with ⟨-, hn1⟩ | ⟨hU', -⟩
        · intro d hc'; exact (als_emptyU I hU hn1 d hc').elim
        · exact absurd hU hU'
      | func r =>
        intro d e₁ e₂ h₁; exact absurd hU ((evalR_empty I r d e₁).1 h₁).1
    · exact gholds_empty (hXo ax hax) (hX ax (List.mem_filter.2 ⟨hax, by simp [hU]⟩))
  · intro p hp d e hpe
    have hpe' := (skRole_empty I p.1 d e).1 hpe
    have h2 : ¬ U (rbS p.2) := fun h2 => hpe'.1 (hsub p hp h2)
    exact (skRole_empty I p.2 d e).2 ⟨h2, hR.1 p (List.mem_filter.2 ⟨hp, by simp [hpe'.1, h2]⟩) d e hpe'.2⟩
  · intro p hp d m e h1 h2
    obtain ⟨u1, u2, u3⟩ := hch p hp
    exact (skRole_empty I p.2.2 d e).2 ⟨u3, hR.2 p hp d m e ((skRole_empty I p.1 d m).1 h1).2
      ((skRole_empty I p.2.1 m e).1 h2).2⟩
  · intro p hp
    exact (gext_empty_erase I p.1 _).2 (hc _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  · intro p hp
    exact (evalR_empty I p.1 _ _).2 ⟨hras p hp, hr p hp⟩
  · intro o ho d
    simp only [emptyU]
    rw [← hN o ho d]
    exact ⟨fun h => h.2, fun h => ⟨hS o ho, h⟩⟩
  · intro p hp hpe; exact hn p hp hpe.2
  · intro x hx; exact selfHolds_empty (hself x hx) (hs x hx)

/-- **Subsumption between class names that are not datatype names.** -/
theorem fentailsX_erase_iff {s : SrcX CN RN Ind} (h : InertOK U Dn nom s) {A B : CN} (hA : ¬ Dn A)
    (hB : ¬ Dn B) : FEntailsX nom s A B ↔ FEntailsX nom (eraseS U Dn s) A B := by
  constructor
  · intro hE D I ind hm d hd
    exact (hE D (emptyU U Dn I) ind (fmodelX_of_erase nom h hm) d ⟨hA, hd⟩).2
  · intro hE D I ind hm d hd
    exact hE D I ind (fmodelX_erase nom h hm) d hd

theorem fconsistentX_erase_iff {s : SrcX CN RN Ind} (h : InertOK U Dn nom s) :
    FConsistentX nom s ↔ FConsistentX nom (eraseS U Dn s) := by
  constructor
  · rintro ⟨D, I, ind, hn, hm⟩; exact ⟨D, I, ind, hn, fmodelX_erase nom h hm⟩
  · rintro ⟨D, I, ind, hn, hm⟩; exact ⟨D, emptyU U Dn I, ind, hn, fmodelX_of_erase nom h hm⟩

end Sem

/-! ## Non-vacuity: KM's abstraction of `s47_probes/d1` -/

namespace NV

/-- Class names `0 = A`, `1 = B`, `2 = C`, `3 = __dt__integer`,
`4 = __dt__string`, `5 = __dt__val__"1"`; roles `false = r`, `true = u`
(the data property). KM's clauses for `d1`: `∃u.⊤ ⊑ B`, `⊤ ⊑ ∀u.integer`,
`A ⊑ ∀u.string`, `∃u.val1 ⊔ A ⊑ C`, `A ⊑ ∃r.A`, `Functional(u)`, and the
datatype clauses `integer ⊓ string ⊑ ⊥`, `val1 ⊑ integer`,
`string ⊓ val1 ⊑ ⊥`. -/
def s : SrcX (Fin 6) Bool Unit :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.all (.name true) (.atom 3)),
      .sub (.atom 0) (.all (.name true) (.atom 4)),
      .sub (.or (.ex (.name true) (.atom 5)) (.atom 0)) (.atom 2),
      .sub (.atom 0) (.ex (.name false) (.atom 0)),
      .sub (.and (.atom 3) (.atom 4)) .bot, .sub (.atom 5) (.atom 3),
      .sub (.and (.atom 4) (.atom 5)) .bot],
    [.func (.name true)], ⟨[], []⟩, ⟨[], []⟩, [], [], []⟩, []⟩, []⟩

abbrev U : Bool → Prop := fun b => b = true
abbrev Dn : Fin 6 → Prop := fun A => 3 ≤ A.val

theorem nv_inertOK : InertOK U Dn (fun _ : Unit => (0 : Fin 6)) s := by
  refine ⟨?_, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h,
    fun _ h => by simp [s] at h, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [AxInert, Inert, Kill, rb]
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax; trivial

/-- `A ⊑ C` follows, and it is read off the erasure. -/
theorem nv_entails : FEntailsX (fun _ : Unit => (0 : Fin 6)) s 0 2 := by
  refine (fentailsX_erase_iff _ nv_inertOK (by simp) (by simp)).2 ?_
  intro D I ind hm d hA
  have hD := hm.1.1.1.1.1.1
  have h4 := hD _ (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl⟩) d
  simp only [eraseAx, gerase, rb, gext] at h4
  have h5 := h4 (Or.inr (by simpa using hA))
  simpa using h5

end NV

end ContextCalculus.CBAlg.DataInertX
