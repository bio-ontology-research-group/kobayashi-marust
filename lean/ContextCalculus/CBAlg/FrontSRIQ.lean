import ContextCalculus.CBAlg.FrontRIAAll
import ContextCalculus.CBAlg.EqRust

/-!
# SRIQ end to end: RBox, inverses and number restrictions in one run

This module composes the RBox closure of `FrontRIA`/`FrontRIAAll` (KM drops
role chains and transitivity and adds marker clauses) with the frontend for
number restrictions (`FrontQ`) and the engine's run with its real order
(`EqRust`).

* `closeS_model`: the closure `closeR` keeps, besides the shapes of
  `AdmAll`, the inverse bridges `U(x,y) → iv U(y,x)` true when the RBox is
  mirrored for the words of `U` and every letter of such a word has its
  bridge; `closeR_modelE`: it keeps every clause with equality whose body
  roles are simple (the number-restriction clauses).
* The source language (`SModel`): ALCHI axioms (`Front.Axiom`, with role
  inclusions and inverse roles), cardinality axioms in KM's normal form
  (`FrontQ.CAx`) and an RBox of inclusions and chains over the named and
  inverse roles (transitivity of `T` is `T ∘ T ⊑ T`).
* KM's clause set (`kmS`): `Front.tr`'s clauses, the marker clauses `Mk`
  over fresh concept symbols `MK` (`__ria__`, `__trans__`, `∀` markers), and
  the cardinality clauses; no chain or transitivity axiom.
* `sriq_entails_iff`, `sriq_unsat_iff`, `sriq_consistent_iff`: the clause
  set has exactly the source's answers, if every equality-free clause is
  admitted by the closure (`AdmS`), the markers are definable in every
  source model (`MarkSound`) and the roles of number restrictions are simple.
* `km_gen_rust_entails_iff` (and `unsat`, `consistent`): for any guarded
  clause set with equality meeting `IneqOK`, one run of the Rust instance
  `rustSetupE` on its interned symbols gives exactly the clause set's
  answers, for every pair of concepts.
* `km_sriq_rust_entails_iff` (and `unsat`, `consistent`): the two composed.
-/

namespace ContextCalculus.CBAlg.FrontSRIQ

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA EqGlobal

/-! ## The closure with inverse bridges and equality clauses -/

section Close

variable {F Con Rol : Type} [DecidableEq Con] [DecidableEq Rol]

/-- The inverse bridge `U(x,y) → iv U(y,x)` (`link_inverse`). -/
def bridgeC (iv : Rol → Rol) (U : Rol) : OClause F Con Rol := ⟨[.out U (.z 0)], [.inn (iv U) (.z 0)]⟩

/-- The admitted shapes: those of `AdmAll` and the bridges of roles whose
words are mirrored by the RBox and whose letters all have bridges. -/
def AdmS (iv : Rol → Rol) (Rb : RBox Rol) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) :
    Prop :=
  AdmAll Rb O oc ∨
  ∃ U, oc = bridgeC iv U ∧ ∀ w, Gen Rb U w →
    Gen Rb (iv U) (w.map iv).reverse ∧ ∀ V ∈ w, (bridgeC iv V : OClause F Con Rol) ∈ O

variable {D : Type} {Rb : RBox Rol} {I : Interp F Con Rol D}

theorem bridge_sem {O : List (OClause F Con Rol)} (hI : Model I O) {iv : Rol → Rol} {V : Rol}
    (h : (bridgeC iv V : OClause F Con Rol) ∈ O) {a b : D} (hab : I.role V a b) : I.role (iv V) b a := by
  obtain ⟨c, hc, hh⟩ := hI _ h a (fun _ => b) (by simpa [bridgeC, holdsO, evalO] using hab)
  simp only [bridgeC, List.mem_singleton] at hc; subst hc; exact hh

theorem path_rev {iv : Rol → Rol} :
    ∀ (w : List Rol), (∀ V ∈ w, ∀ a b, I.role V a b → I.role (iv V) b a) →
      ∀ {d e : D}, Path I w d e → Path I (w.map iv).reverse e d := by
  intro w
  induction w with
  | nil => intro _ d e h; cases h; rfl
  | cons V w ih =>
    intro hw d e h
    obtain ⟨m, hV, hp⟩ := h
    have h1 := ih (fun V' hV' => hw V' (by simp [hV'])) hp
    simp only [List.map_cons, List.reverse_cons]
    exact path_append I h1 ⟨d, hw V (by simp) d m hV, rfl⟩

theorem closeS_clause {O : List (OClause F Con Rol)} {iv : Rol → Rol} (hI : Model I O)
    (hsub : SubModel I Rb) {oc : OClause F Con Rol} (hoc : oc ∈ O) (hadm : AdmS iv Rb O oc)
    (d : D) (e : ℕ → D) (hb : ∀ a ∈ oc.body, holdsO (closeR Rb I) d e a) :
    ∃ a ∈ oc.head, holdsO (closeR Rb I) d e a := by
  rcases hadm with h | ⟨U, rfl, hU⟩
  · exact closeAll_clause hI hsub hoc h d e hb
  · obtain ⟨w, hw, hp⟩ : (closeR Rb I).role U d (e 0) := hb (.out U (.z 0)) (by simp [bridgeC])
    obtain ⟨hg, hl⟩ := hU w hw
    exact ⟨.inn (iv U) (.z 0), by simp [bridgeC],
      ⟨_, hg, path_rev w (fun V hV a b hab => bridge_sem hI (hl V hV) hab) hp⟩⟩

/-- **The closure with bridges.** -/
theorem closeS_model {O : List (OClause F Con Rol)} {iv : Rol → Rol}
    (hadm : ∀ oc ∈ O, AdmS iv Rb O oc) (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (hI : Model I O) :
    Model (closeR Rb I) O ∧ RModel (closeR Rb I) Rb ∧ (closeR Rb I).conc = I.conc := by
  have hsub : SubModel I Rb := by
    intro p hp d e he
    obtain ⟨a, ha, hh⟩ := hI _ (hsubO p hp) d (fun _ => e) (by
      simp only [inclC, List.mem_singleton, forall_eq]; exact he)
    simp only [inclC, List.mem_singleton] at ha; subst ha; exact hh
  exact ⟨fun oc hoc => closeS_clause hI hsub hoc (hadm oc hoc), closeR_rmodel, rfl⟩

theorem evalO_closeR (d : D) (e : ℕ → D) (t : OT F) : evalO (closeR Rb I) d e t = evalO I d e t := by
  cases t <;> rfl

/-- **The closure keeps clauses with equality over simple body roles.** -/
theorem closeR_modelE {L : List (OClauseE F Con Rol)} (hsub : SubModel I Rb)
    (hs : ∀ oc ∈ L, ∀ a ∈ oc.body, ∀ R, roleOf a = some R → Simple Rb R) (h : ModelE I L) :
    ModelE (closeR Rb I) L := by
  intro oc hoc d e hb
  rcases h oc hoc d e (fun a ha => (holdsO_closeR_iff hsub (hs oc hoc a ha)).1 (hb a ha)) with
    ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
  · exact Or.inl ⟨a, ha, holdsO_closeR_of hh⟩
  · exact Or.inr (Or.inl ⟨p, hp, by rw [evalO_closeR, evalO_closeR]; exact hh⟩)
  · exact Or.inr (Or.inr ⟨p, hp, by rw [evalO_closeR, evalO_closeR]; exact hh⟩)

/-- A mirrored RBox: inclusions and chains come with their inverses. -/
def Mirror (iv : Rol → Rol) (Rb : RBox Rol) : Prop :=
  (∀ p ∈ Rb.sub, (iv p.1, iv p.2) ∈ Rb.sub) ∧
    ∀ c ∈ Rb.chain, (iv c.2.1, iv c.1, iv c.2.2) ∈ Rb.chain

theorem gen_mirror {iv : Rol → Rol} (hm : Mirror iv Rb) {R : Rol} {w : List Rol} (h : Gen Rb R w) :
    Gen Rb (iv R) (w.map iv).reverse := by
  induction h with
  | base R => exact Gen.base _
  | sub hp _ ih => exact Gen.sub (hm.1 _ hp) ih
  | chain hp _ _ ih₁ ih₂ =>
    rw [List.map_append, List.reverse_append]
    exact Gen.chain (hm.2 _ hp) ih₂ ih₁

/-- Bridges are admitted when the RBox is mirrored and every letter of a word
of the bridged role has its bridge. -/
theorem bridge_adm {O : List (OClause F Con Rol)} {iv : Rol → Rol} (hm : Mirror iv Rb) {U : Rol}
    (hl : ∀ w, Gen Rb U w → ∀ V ∈ w, (bridgeC iv V : OClause F Con Rol) ∈ O) :
    AdmS iv Rb O (bridgeC iv U) :=
  Or.inr ⟨U, rfl, fun w hw => ⟨gen_mirror hm hw, hl w hw⟩⟩

/-- A role that is not above any chain target is simple. -/
theorem simple_of (R : Rol) (h : ∀ c ∈ Rb.chain, ¬ SubR Rb c.2.2 R) : Simple Rb R := by
  suffices ∀ S w, Gen Rb S w → SubR Rb S R → ∃ U, w = [U] from fun w hw => this R w hw .refl
  intro S w hw
  induction hw with
  | base S => exact fun _ => ⟨S, rfl⟩
  | sub hp _ ih => exact fun hs => ih (Relation.ReflTransGen.head hp hs)
  | chain hp _ _ _ _ => exact fun hs => absurd hs (h _ hp)

end Close

/-! ## Any clause set with equality: one run of the Rust instance -/

section Gen

open EqRust EqProc

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
variable (L : List (OClauseE F Con Rol)) (SC : Finset Con)

/-- The interned clause set. -/
abbrev GF := FinOf (symsFE L)
abbrev GR := FinOf (symsRE L)
abbrev GC := FinOf SC

variable {L SC}

attribute [local irreducible] saturateE runE

variable {fr : GF L → ℕ} {rid : GR L → ℕ}

local notation "RG" => rustSetupE (finLE L SC) fr rid

theorem finLE_guarded (hg : ∀ oc ∈ L, GuardedE oc) : ∀ oc ∈ finLE L SC, GuardedE oc := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guardedE_map _ _ _ (hg oc0 h0)

/-- **One run, any clause set with equality, subsumption.** -/
theorem km_gen_rust_entails_iff (hg : ∀ oc ∈ L, GuardedE oc) (hineq : IneqOK L)
    (hSC : symsCE L ⊆ SC) (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    {A B : Con} (hA : A ∈ SC) (hB : B ∈ SC) :
    (PClause.bot ∈ saturateE RG (.inl (some (pull SC A))) ∨
      unitG (.p (.c (pull SC B)) none) ∈ saturateE RG (.inl (some (pull SC A)))) ↔
      EntailsE L A B := by
  rw [← kmE_entails_iff_eng (rustSetupE_wf (finLE_guarded hg) hfr rid) hrid rustSetupE_mx
    rustSetupE_mxl (ineqOK_map _ _ _ hineq) (q := .inl (some (pull SC A))) (by rfl) (by rfl)
    (pull SC B)]
  exact entailsE_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOKE_of_mem SC hSC) hA hB

theorem km_gen_rust_unsat_iff (hg : ∀ oc ∈ L, GuardedE oc) (hineq : IneqOK L)
    (hSC : symsCE L ⊆ SC) (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    {A : Con} (hA : A ∈ SC) :
    PClause.bot ∈ saturateE RG (.inl (some (pull SC A))) ↔ UnsatE L A := by
  rw [← kmE_unsat_iff_eng (rustSetupE_wf (finLE_guarded hg) hfr rid) hrid rustSetupE_mx
    rustSetupE_mxl (ineqOK_map _ _ _ hineq) (q := .inl (some (pull SC A))) (by rfl) (by rfl)]
  exact unsatE_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOKE_of_mem SC hSC) hA

theorem km_gen_rust_consistent_iff (hg : ∀ oc ∈ L, GuardedE oc) (hineq : IneqOK L)
    (hSC : symsCE L ⊆ SC) (hfr : Function.Injective fr) (hrid : Function.Injective rid) :
    PClause.bot ∉ saturateE RG (.inl none) ↔
      ∃ (D : Type) (J : Interp F Con Rol D), ModelE J L ∧ Nonempty D := by
  rw [← kmE_consistent_iff_eng (rustSetupE_wf (finLE_guarded hg) hfr rid) hrid rustSetupE_mx
    rustSetupE_mxl (ineqOK_map _ _ _ hineq) (q := .inl none) (by rfl) (by rfl)]
  exact consistentE_map (pull_injOn _) (pull_injOn _) (pull_injOn _) (symOKE_of_mem SC hSC)

end Gen


/-! ## The source language with an RBox, and KM's clause set -/

section Source

open Front FrontQ

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]

/-- The inverse of a role symbol. -/
def ivS : RSym RN → RSym RN
  | .inl r => .inr r
  | .inr r => .inl r

/-- The role symbols of a DL interpretation: `inv r` read as the converse. -/
def rI {D : Type} (I : DInterp CN RN D) : Interp Unit Unit (RSym RN) D :=
  ⟨fun _ _ => True, skRole I, fun _ d => d⟩

/-- A model of ALCHI axioms, cardinality axioms and an RBox. -/
def SModel {D : Type} (I : DInterp CN RN D) (O : List (Axiom CN RN)) (X : List (CAx CN RN))
    (Rb : RBox (RSym RN)) : Prop :=
  QModel I O X ∧ RModel (rI I) Rb

def SEntails (O : List (Axiom CN RN)) (X : List (CAx CN RN)) (Rb : RBox (RSym RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModel I O X Rb → ∀ d, I.conc A d → I.conc B d

def SUnsat (O : List (Axiom CN RN)) (X : List (CAx CN RN)) (Rb : RBox (RSym RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModel I O X Rb → ∀ d, ¬ I.conc A d

def SConsistent (O : List (Axiom CN RN)) (X : List (CAx CN RN)) (Rb : RBox (RSym RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ SModel I O X Rb

/-- Concept symbols of KM's clause set: names, definers, fresh markers. -/
abbrev CM (CN RN MK : Type) := CSym CN RN ⊕ MK

instance CM.instDecEq : DecidableEq (CM CN RN MK) := inferInstanceAs (DecidableEq (CSym CN RN ⊕ MK))

instance FinOfCM.instDecEq (S : Finset (CM CN RN MK)) : DecidableEq (FinOf S) :=
  inferInstanceAs (DecidableEq (Option {x // x ∈ S}))

/-- An equality-free clause as a clause with equality. -/
def embE {F C R : Type} (oc : OClause F C R) : OClauseE F C R := ⟨oc.body, oc.head, [], []⟩

/-- The cardinality clauses of `trQ`. -/
def cardQ (X : List (CAx CN RN)) : List (OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)) :=
  (List.finRange X.length).flatMap (fun k => cardCl k.val (X.get k))

variable (intro : Concept CN RN → Bool)

/-- The equality-free clauses: `Front.tr`'s and the marker clauses. -/
def frS (O : List (Axiom CN RN)) (rs : List RN) (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  (Front.tr intro O rs).map (mapOC Sum.inl Sum.inl id) ++ Mk

/-- **KM's clause set for SRIQ**: `tr`'s clauses, the markers and the
cardinality clauses; no chain or transitivity axiom. -/
def kmS (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAx CN RN))
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClauseE (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  (frS intro O rs Mk).map embE ++ (cardQ X).map (mapOCE id Sum.inl id)

/-- An interpretation with the markers read as `m`. -/
def extM {D : Type} (K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D) (m : MK → D → Prop) :
    Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D :=
  ⟨Sum.elim K.conc m, K.role, K.fn⟩

/-- **The markers are definable** in every model of `tr`'s clauses and the
RBox. -/
def MarkSound (Rb : RBox (RSym RN)) (O : List (Axiom CN RN)) (rs : List RN)
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) : Prop :=
  ∀ (D : Type) (K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D), Model (resI K) (Front.tr intro O rs) →
    RModel K Rb → ∃ m : MK → D → Prop, Model (extM K m) Mk

/-- Number restrictions over simple roles. -/
def CardSimple (Rb : RBox (RSym RN)) (X : List (CAx CN RN)) : Prop :=
  ∀ ax ∈ X, match ax with
    | .atLeast .. => True
    | .atMost _ _ r _ => Simple Rb (.inl r)
    | .atLeastRec _ r _ _ => Simple Rb (.inl r)
    | .func r => Simple Rb (.inl r)

/-- The role symbols of an RBox. -/
def rbRoles (Rb : RBox (RSym RN)) : List (RSym RN) :=
  Rb.sub.flatMap (fun p => [p.1, p.2]) ++ Rb.chain.flatMap (fun c => [c.1, c.2.1, c.2.2])

/-- Every inverse role of the RBox has its bridges. -/
def InvBridged (Rb : RBox (RSym RN)) (rs : List RN) : Prop :=
  ∀ r, (.inr r : RSym RN) ∈ rbRoles Rb → r ∈ rs

end Source

section Lemmas

variable {F Con Rol F' Con' Rol' : Type} {D : Type}

theorem modelE_app {J : Interp F Con Rol D} {L M : List (OClauseE F Con Rol)} :
    ModelE J (L ++ M) ↔ ModelE J L ∧ ModelE J M := by
  constructor
  · intro h
    exact ⟨fun oc hoc => h oc (List.mem_append_left _ hoc),
      fun oc hoc => h oc (List.mem_append_right _ hoc)⟩
  · rintro ⟨h1, h2⟩ oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact h1 oc h
    · exact h2 oc h

theorem model_embE {J : Interp F Con Rol D} {L : List (OClause F Con Rol)} :
    ModelE J (L.map embE) ↔ Model J L := by
  constructor
  · intro h oc hoc d e hb
    rcases h _ (List.mem_map_of_mem hoc) d e hb with h | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact h
    · cases h
    · cases h
  · intro h oc hoc d e hb
    obtain ⟨oc', hoc', rfl⟩ := List.mem_map.1 hoc
    exact Or.inl (h oc' hoc' d e hb)

theorem model_push_iff (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')
    {O : List (OClause F Con Rol)} {J : Interp F' Con' Rol' D} :
    Model (pushI φF φC φR J) O ↔ Model J (O.map (mapOC φF φC φR)) := by
  refine ⟨fun h oc' hoc' d e hb => ?_, model_push φF φC φR⟩
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  obtain ⟨a, ha, hh⟩ := h oc hoc d e (fun a ha =>
    (holdsO_push φF φC φR J d e a).2 (hb _ (List.mem_map_of_mem ha)))
  exact ⟨_, List.mem_map_of_mem ha, (holdsO_push φF φC φR J d e a).1 hh⟩

theorem modelE_push_iff (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')
    {O : List (OClauseE F Con Rol)} {J : Interp F' Con' Rol' D} :
    ModelE (pushI φF φC φR J) O ↔ ModelE J (O.map (mapOCE φF φC φR)) := by
  refine ⟨fun h oc' hoc' d e hb => ?_, modelE_push φF φC φR⟩
  obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
  rcases h oc hoc d e (fun a ha =>
    (holdsO_push φF φC φR J d e a).2 (hb _ (List.mem_map_of_mem ha))) with
    ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
  · exact Or.inl ⟨_, List.mem_map_of_mem ha, (holdsO_push φF φC φR J d e a).1 hh⟩
  · refine Or.inr (Or.inl ⟨mapOQ φF p, List.mem_map_of_mem hp, ?_⟩)
    simp only [mapOQ]; rw [← evalO_push, ← evalO_push]; exact hh
  · refine Or.inr (Or.inr ⟨mapOQ φF p, List.mem_map_of_mem hp, ?_⟩)
    simp only [mapOQ]; rw [← evalO_push, ← evalO_push]; exact hh

theorem rmodel_congr [DecidableEq Con] [DecidableEq Con'] {Rb : RBox Rol} {I : Interp F Con Rol D}
    {I' : Interp F' Con' Rol D}
    (h : ∀ U, (U ∈ Rb.sub.flatMap (fun p => [p.1, p.2]) ++ Rb.chain.flatMap (fun c => [c.1, c.2.1, c.2.2])) →
      ∀ d e, I.role U d e ↔ I'.role U d e) (hI : RModel I Rb) : RModel I' Rb := by
  refine ⟨fun p hp d e he => ?_, fun c hc d m e h1 h2 => ?_⟩
  · have h1 := h p.1 (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))
    have h2 := h p.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))
    exact (h2 d e).1 (hI.1 p hp d e ((h1 d e).2 he))
  · have g := fun (U : Rol) (hU : U ∈ [c.1, c.2.1, c.2.2]) =>
      h U (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hU⟩))
    exact (g _ (by simp) d e).1 (hI.2 c hc d m e ((g _ (by simp) d m).2 h1) ((g _ (by simp) m e).2 h2))

theorem subModel_of [DecidableEq Con] {Rb : RBox Rol} {I : Interp F Con Rol D}
    {O : List (OClause F Con Rol)} (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (hI : Model I O) :
    SubModel I Rb := by
  intro p hp d e he
  obtain ⟨a, ha, hh⟩ := hI _ (hsubO p hp) d (fun _ => e) (by
    simp only [inclC, List.mem_singleton, forall_eq]; exact he)
  simp only [inclC, List.mem_singleton] at ha; subst ha; exact hh

end Lemmas


/-! ## The reduction: KM's clause set has the source's answers -/

section Reduction

open Front FrontQ FrontCard

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAx CN RN)} {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

theorem cardQ_simple (hX : CardSimple Rb X) :
    ∀ oc ∈ (cardQ X).map (mapOCE id (Sum.inl : CSym CN RN → CM CN RN MK) id), ∀ a ∈ oc.body,
      ∀ R, roleOf a = some R → Simple Rb R := by
  intro oc hoc a ha R hR
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h0
  have hs := hX _ (List.get_mem X k)
  generalize X.get k = ax at hk hs
  cases ax with
  | atLeast n A r B =>
    simp only [cardCl] at hk
    rcases List.mem_append.1 hk with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
      · simp only [List.mem_singleton] at ha0; subst ha0; simp [mapOA, roleOf] at hR
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
      simp only [List.mem_singleton] at ha0; subst ha0; simp [mapOA, roleOf] at hR
  | atMost n A r B =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk
    simp only [atMostCl, List.mem_cons] at ha0
    rcases ha0 with rfl | ha0
    · simp [mapOA, roleOf] at hR
    · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha0
      · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs
      · simp [mapOA, roleOf] at hR
  | atLeastRec n r B A =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk
    obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha0
    · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs
    · simp [mapOA, roleOf] at hR
  | func r =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk
    simp only [functionalCl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha0
    rcases ha0 with rfl | rfl <;>
    · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs

theorem trQ_eq : trQ intro O rs X = (Front.tr intro O rs).map embedC ++ cardQ X := rfl

/-- The roles of the reduct agree with the clause roles on the RBox, given
the bridges. -/
theorem rI_red {D : Type} {K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
    (hK : Model (resI K) (Front.tr intro O rs)) (hinv : InvBridged Rb rs) :
    ∀ U ∈ rbRoles Rb, ∀ d e, K.role U d e ↔ (rI (red (resI K))).role U d e := by
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K) oc := fun r hr oc hoc =>
    hK oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  intro U hU d e
  rcases U with r | r
  · exact Iff.rfl
  · exact ((evalR_red hb (R := .inv r) (hinv r hU) d e)).symm

variable (intro)

/-- **Completeness direction**: every model of KM's clause set gives, after
the RBox closure, a model of the source with the same class names. -/
theorem src_of_km (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D}
    (hJ : ModelE J (kmS intro O rs X Mk)) :
    ∃ I : DInterp CN RN D, SModel I O X Rb ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ
  have hfr : Model J (frS intro O rs Mk) := model_embE.1 h1
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hfr
  have hK2 := closeR_modelE (subModel_of hsubO hfr) (cardQ_simple hX) h2
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (Front.tr intro O rs) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hQ : ModelE K' (trQ intro O rs X) :=
    modelE_append.2 ⟨(modelE_embed K' _).2 htr, (modelE_push_iff id Sum.inl id).2 hK2⟩
  refine ⟨red (resI K'), ⟨red_qmodel intro hcov hneg hQ, ?_⟩, fun A => rfl⟩
  exact rmodel_congr (fun U hU => rI_red htr hinv U hU) hKR

/-- **Soundness direction**: every model of the source extends to a model of
KM's clause set with the same class names. -/
theorem km_of_src (hms : MarkSound intro Rb O rs Mk) {D : Type} {I : DInterp CN RN D}
    (hI : SModel I O X Rb) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D, ModelE J (kmS intro O rs X Mk) ∧
      ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQ_model intro I X hI.1 rs
  obtain ⟨hq1, hq2⟩ := modelE_append.1 hQ
  have htr : Model (resI (skQ I X)) (Front.tr intro O rs) := (modelE_embed _ _).1 hq1
  obtain ⟨m, hm⟩ := hms D (skQ I X) htr hI.2
  refine ⟨extM (skQ I X) m, modelE_app.2 ⟨model_embE.2 ?_, ?_⟩, fun A => rfl⟩
  · intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQ I X) m)).1 htr oc h
    · exact hm oc h
  · exact (modelE_push_iff id Sum.inl id (J := extM (skQ I X) m)).1 hq2

variable {intro}

/-- **SRIQ: KM's clause set has the source's subsumptions.** -/
theorem sriq_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) (A B : CN) :
    EntailsE (kmS intro O rs X Mk) (.inl (.inl A)) (.inl (.inl B)) ↔ SEntails O X Rb A B := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_src intro hms hI
    have := h D J hJ d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_km intro hcov hneg hadm hsubO hX hinv hJ
    have := h D I hI d (by rw [hc]; exact hA)
    rwa [hc] at this

theorem sriq_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) (A : CN) :
    UnsatE (kmS intro O rs X Mk) (.inl (.inl A)) ↔ SUnsat O X Rb A := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_src intro hms hI
    exact h D J hJ d (by rw [hc]; exact hA)
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_km intro hcov hneg hadm hsubO hX hinv hJ
    exact h D I hI d (by rw [hc]; exact hA)

theorem sriq_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) :
    (∃ (D : Type) (J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D),
      ModelE J (kmS intro O rs X Mk) ∧ Nonempty D) ↔ SConsistent O X Rb := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    obtain ⟨I, hI, -⟩ := src_of_km intro hcov hneg hadm hsubO hX hinv hJ
    exact ⟨D, I, hne, hI⟩
  · rintro ⟨D, I, hne, hI⟩
    obtain ⟨J, hJ, -⟩ := km_of_src intro hms hI
    exact ⟨D, J, hJ, hne⟩

end Reduction


/-! ## Side conditions and the composition with one run of the engine -/

section Side

open Front FrontQ FrontCard

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAx CN RN)} {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

theorem embE_guarded {F C R : Type} {oc : OClause F C R} (h : oc.Guarded) : GuardedE (embE oc) :=
  ⟨h.1, h.2, fun p hp => by simp [embE] at hp⟩

theorem creates_mono {F C R : Type} {L L' : List (OClauseE F C R)} (hL : ∀ oc ∈ L, oc ∈ L')
    {oc : OClauseE F C R} {t : OT F} (h : Creates L oc t) : Creates L' oc t := by
  cases t with
  | z j => trivial
  | f i =>
    obtain ⟨oc', h1, h2⟩ := h
    exact ⟨oc', hL _ h1, h2⟩

theorem cardQ_ineq (X : List (CAx CN RN)) : IneqOK (cardQ X) := by
  intro oc hoc p hp
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
  have hsub : ∀ oc ∈ cardCl k.val (X.get k), oc ∈ cardQ X := fun oc h =>
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩
  generalize X.get k = ax at hk hsub
  cases ax with
  | atLeast n A r B => exact atLeastCl_ineq hsub oc hk p hp
  | atMost n A r B =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [atMostCl] at hp
  | atLeastRec n r B A =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [atLeastRec] at hp
  | func r =>
    simp only [cardCl, List.mem_singleton] at hk; subst hk; simp [functionalCl] at hp

theorem kmS_guarded (hmg : ∀ oc ∈ Mk, oc.Guarded) : ∀ oc ∈ kmS intro O rs X Mk, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    refine embE_guarded ?_
    rcases List.mem_append.1 h0 with h0 | h0
    · obtain ⟨oc1, h1, rfl⟩ := List.mem_map.1 h0
      exact guarded_map _ _ _ (tr_guarded intro O rs oc1 h1)
    · exact hmg oc0 h0
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact guardedE_map _ _ _ (trQ_guarded intro O rs X oc0 (List.mem_append_right _ h0))

theorem kmS_ineq : IneqOK (kmS intro O rs X Mk) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    simp [embE] at hp
  · have hc := ineqOK_map id (Sum.inl : CSym CN RN → CM CN RN MK) id (cardQ_ineq X) oc h p hp
    exact ⟨creates_mono (fun c hc => List.mem_append_right _ hc) hc.1,
      creates_mono (fun c hc => List.mem_append_right _ hc) hc.2⟩

end Side

section EndToEnd

open Front FrontQ EqRust EqProc

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAx CN RN)} {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

variable (intro O rs X Mk) in
/-- The concept symbols KM interns: those of the clauses and every class name. -/
def symsS : Finset (CM CN RN MK) :=
  symsCE (kmS intro O rs X Mk) ∪ Finset.univ.image (fun A => .inl (.inl A))

variable (intro O rs X Mk) in
/-- The interned name of a class. -/
def sname (A : CN) : FinOf (symsS intro O rs X Mk) := pull _ (.inl (.inl A))

theorem mem_symsS (A : CN) : (.inl (.inl A) : CM CN RN MK) ∈ symsS intro O rs X Mk :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

attribute [local irreducible] saturateE runE

variable {fr : GF (kmS intro O rs X Mk) → ℕ} {rid : GR (kmS intro O rs X Mk) → ℕ}

local notation "RS" => rustSetupE (finLE (kmS intro O rs X Mk) (symsS intro O rs X Mk)) fr rid

/-- **SRIQ end to end, subsumption for every pair.** For ALCHI axioms
(with role inclusions and inverse roles), number restrictions in KM's
normal form over simple roles, and an RBox with chains and transitivity,
encoded by marker clauses `Mk` that are definable in every model
(`MarkSound`) and admitted by the closure together with `tr`'s clauses
(`AdmS`): one saturation of the engine's run (its literal order, the
central strategy) on KM's interned clause set gives `A ⊑ B` exactly, for
all `A`, `B`. -/
theorem km_sriq_rust_entails_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded)
    (A B : CN) :
    (PClause.bot ∈ saturateE RS (.inl (some (sname intro O rs X Mk A))) ∨
      unitG (.p (.c (sname intro O rs X Mk B)) none) ∈
        saturateE RS (.inl (some (sname intro O rs X Mk A)))) ↔ SEntails O X Rb A B := by
  exact (km_gen_rust_entails_iff (kmS_guarded hmg) kmS_ineq Finset.subset_union_left hfr hrid
    (mem_symsS A) (mem_symsS B)).trans (sriq_entails_iff hcov hneg hadm hsubO hX hinv hms A B)

theorem km_sriq_rust_unsat_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded)
    (A : CN) :
    PClause.bot ∈ saturateE RS (.inl (some (sname intro O rs X Mk A))) ↔ SUnsat O X Rb A := by
  exact (km_gen_rust_unsat_iff (kmS_guarded hmg) kmS_ineq Finset.subset_union_left hfr hrid
    (mem_symsS A)).trans (sriq_unsat_iff hcov hneg hadm hsubO hX hinv hms A)

theorem km_sriq_rust_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound intro Rb O rs Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded) :
    PClause.bot ∉ saturateE RS (.inl none) ↔ SConsistent O X Rb := by
  exact (km_gen_rust_consistent_iff (kmS_guarded hmg) kmS_ineq Finset.subset_union_left hfr
    hrid).trans (sriq_consistent_iff hcov hneg hadm hsubO hX hinv hms)

end EndToEnd

end ContextCalculus.CBAlg.FrontSRIQ
