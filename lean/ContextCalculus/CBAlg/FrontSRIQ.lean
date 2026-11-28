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

/-- Equality-free clauses over a base list `Tc` of `Front`'s clauses and
the marker clauses. -/
def frB (Tc : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN)))
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  Tc.map (mapOC Sum.inl Sum.inl id) ++ Mk

/-- The equality-free clauses: `Front.tr`'s and the marker clauses. -/
abbrev frS (O : List (Axiom CN RN)) (rs : List RN) (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  frB (Front.tr intro O rs) Mk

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
def MarkSound (Tc : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))) (Rb : RBox (RSym RN))
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) : Prop :=
  ∀ (D : Type) (K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D), Model (resI K) Tc →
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
theorem km_of_src (hms : MarkSound (Front.tr intro O rs) Rb Mk) {D : Type} {I : DInterp CN RN D}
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
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (A B : CN) :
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
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (A : CN) :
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
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) :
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
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded)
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
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded)
    (A : CN) :
    PClause.bot ∈ saturateE RS (.inl (some (sname intro O rs X Mk A))) ↔ SUnsat O X Rb A := by
  exact (km_gen_rust_unsat_iff (kmS_guarded hmg) kmS_ineq Finset.subset_union_left hfr hrid
    (mem_symsS A)).trans (sriq_unsat_iff hcov hneg hadm hsubO hX hinv hms A)

theorem km_sriq_rust_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hX : CardSimple Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hmg : ∀ oc ∈ Mk, oc.Guarded) :
    PClause.bot ∉ saturateE RS (.inl none) ↔ SConsistent O X Rb := by
  exact (km_gen_rust_consistent_iff (kmS_guarded hmg) kmS_ineq Finset.subset_union_left hfr
    hrid).trans (sriq_consistent_iff hcov hneg hadm hsubO hX hinv hms)

end EndToEnd


/-! ## KM's marker families: definable, admitted, guarded -/

section Congr

variable {F Con Rol : Type} {D : Type}

theorem evalO_congr {J J' : Interp F Con Rol D} (hf : J.fn = J'.fn) (d : D) (e : ℕ → D) (t : OT F) :
    evalO J d e t = evalO J' d e t := by
  cases t with
  | z j => rfl
  | f i => simp only [evalO, hf]

theorem holdsO_congr {J J' : Interp F Con Rol D} (hr : J.role = J'.role) (hf : J.fn = J'.fn)
    {a : OA F Con Rol} (hc : ∀ B, a.conSym = some B → J.conc B = J'.conc B) (d : D) (e : ℕ → D) :
    holdsO J d e a ↔ holdsO J' d e a := by
  cases a with
  | cx B => simp only [holdsO, hc B rfl]
  | cn B t => simp only [holdsO, hc B rfl, evalO_congr hf]
  | out R t => simp only [holdsO, hr, evalO_congr hf]
  | inn R t => simp only [holdsO, hr, evalO_congr hf]

theorem model_congr {J J' : Interp F Con Rol D} (hr : J.role = J'.role) (hf : J.fn = J'.fn)
    {L : List (OClause F Con Rol)}
    (hc : ∀ oc ∈ L, ∀ a ∈ oc.body ++ oc.head, ∀ B, a.conSym = some B → J.conc B = J'.conc B)
    (h : Model J L) : Model J' L := by
  intro oc hoc d e hb
  obtain ⟨a, ha, hh⟩ := h oc hoc d e (fun a ha =>
    (holdsO_congr hr hf (hc oc hoc a (List.mem_append_left _ ha)) d e).2 (hb a ha))
  exact ⟨a, ha, (holdsO_congr hr hf (hc oc hoc a (List.mem_append_right _ ha)) d e).1 hh⟩

end Congr

section MapShapes

variable {F Con Rol F' Con' Rol' : Type} (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

theorem map_onX (Gs : List Con) :
    (onX Gs : List (OA F Con Rol)).map (mapOA φF φC φR) = onX (Gs.map φC) := by
  simp [onX, mapOA]

theorem map_onZ (Gs : List Con) :
    (onZ Gs : List (OA F Con Rol)).map (mapOA φF φC φR) = onZ (Gs.map φC) := by
  simp [onZ, mapOA, mapOT]

theorem mapOC_consumer (Gs Cs Ds : List Con) (R : Rol) :
    mapOC φF φC φR (consumer Gs Cs Ds R : OClause F Con Rol) =
      consumer (Gs.map φC) (Cs.map φC) (Ds.map φC) (φR R) := by
  simp only [consumer, mapOC, List.map_append, List.map_cons, map_onX, map_onZ]
  rfl

theorem mapOC_universal (Gs Ds Cs : List Con) (R : Rol) :
    mapOC φF φC φR (universal Gs Ds Cs R : OClause F Con Rol) =
      universal (Gs.map φC) (Ds.map φC) (Cs.map φC) (φR R) := by
  simp only [universal, mapOC, List.map_append, List.map_cons, map_onX, map_onZ]
  rfl

end MapShapes

section Enc

open Front FrontQ

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

/-- One consumer of `tr` with its marker family: a `__ria__` automaton
(`regular_role_automaton_clauses`), a `__trans__` reachability marker
(`transitivity_clauses`), or a `∀` propagation marker
(`forall_transitivity_clauses`) for a transitive `T ⊑* R` and literals
`Ls`. -/
inductive Enc (CN RN : Type) where
  | ria (Gs Cs Ds : List (CSym CN RN)) (R : RSym RN) (A : Aut (RSym RN))
  | trans (Gs Cs Ds : List (CSym CN RN)) (T : RSym RN)
  | fall (Gs Ds Cs : List (CSym CN RN)) (R T : RSym RN) (Ls : List (RSym RN))

/-- Concept symbols with markers `(k, q)`: family `k`, state `q`. -/
abbrev MCon (CN RN : Type) := CM CN RN (ℕ × ℕ)
abbrev MCl (CN RN : Type) := OClause (FQ CN RN) (MCon CN RN) (RSym RN)

def mkK (k q : ℕ) : MCon CN RN := .inr (k, q)
def li (L : List (CSym CN RN)) : List (MCon CN RN) := L.map Sum.inl

theorem mkK_inj (k : ℕ) : Function.Injective (mkK (CN := CN) (RN := RN) k) := by
  intro a b h; simpa [mkK] using h

/-- The marker clauses of family `k`. -/
def encCl (k : ℕ) : Enc CN RN → List (MCl CN RN)
  | .ria Gs Cs Ds _ A =>
    (⟨onX (li Cs), [.cx (mkK k 1)]⟩ : MCl CN RN) :: markerMv A (mkK k) ++
      [⟨onX (li Gs) ++ [.cx (mkK k 0)], onX (li Ds)⟩]
  | .trans Gs Cs Ds T => transMarker (li Gs) (li Cs) (li Ds) T (mkK k 0)
  | .fall Gs Ds Cs _ _ Ls => forallMarker (li Gs) (li Ds) (li Cs) Ls (mkK k 0)

/-- All marker clauses of a list of families. -/
def mkS (encs : List (Enc CN RN)) : List (MCl CN RN) :=
  (List.finRange encs.length).flatMap (fun k => encCl k.val (encs.get k))

/-- The clause of `tr` that a family encodes. -/
def ConsOf : Enc CN RN → OClause (FSym CN RN) (CSym CN RN) (RSym RN) → Prop
  | .ria Gs Cs Ds R _, oc => oc = consumer Gs Cs Ds R
  | .trans Gs Cs Ds T, oc => oc = consumer Gs Cs Ds T
  | .fall Gs Ds Cs R _ _, oc => oc = universal Gs Ds Cs R

variable (intro : Concept CN RN → Bool)

/-- Soundness conditions of a family: its clause is in `tr`, the automaton
accepts only words of its role, `T` is transitive and between the literals
and `R`. -/
def EncOK (Tc : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))) (Rb : RBox (RSym RN)) :
    Enc CN RN → Prop
  | .ria Gs Cs Ds R A => consumer Gs Cs Ds R ∈ Tc ∧
      ∀ w, AccW Rb A 0 w 1 → Gen Rb R w
  | .trans Gs Cs Ds T => consumer Gs Cs Ds T ∈ Tc ∧ (T, T, T) ∈ Rb.chain
  | .fall Gs Ds Cs R T Ls => universal Gs Ds Cs R ∈ Tc ∧ (T, T, T) ∈ Rb.chain ∧
      SubR Rb T R ∧ ∀ L ∈ Ls, SubR Rb L T

/-- Completeness conditions of a family (those of `AdmAll`). -/
def EncAdm (Rb : RBox (RSym RN)) : Enc CN RN → Prop
  | .ria _ _ _ R A => (∀ w, Gen Rb R w → AccW Rb A 0 w 1) ∧
      ∀ m ∈ A.moves, ∀ w, Gen Rb m.2.1 w → AccW Rb A m.1 w m.2.2
  | .trans _ _ _ T => LetW Rb T [T]
  | .fall _ _ _ R _ Ls => (∀ L ∈ Ls, LetW Rb L Ls) ∧
      ∀ w, Gen Rb R w → (∃ U, w = [U]) ∨ ∀ U ∈ w, ∃ L ∈ Ls, SubR Rb U L

/-- The admitted clauses of `tr`: simple body roles, a clause with its
family, a told inclusion, a bridge whose letters have bridges. -/
def TrAdm (encs : List (Enc CN RN)) (Rb : RBox (RSym RN)) (rs : List RN)
    (oc : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) : Prop :=
  (∀ a ∈ oc.body, ∀ R, roleOf a = some R → Simple Rb R) ∨
  (∃ e ∈ encs, ConsOf e oc) ∨
  (∃ S R, (S, R) ∈ Rb.sub ∧ oc = inclC S R) ∨
  (∃ U, oc = bridgeC ivS U ∧ ∀ w, Gen Rb U w → ∀ V ∈ w, ∃ r ∈ rs, V = .inl r ∨ V = .inr r)

end Enc


section Mark

open Front FrontQ

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] {D : Type}
variable (K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D)

/-- The clause interpretation with the markers false. -/
def liftK : Interp (FQ CN RN) (MCon CN RN) (RSym RN) D := ⟨Sum.elim K.conc (fun _ _ => False), K.role, K.fn⟩

/-- The meaning of the markers of a family (as in `ria_marker_sound`,
`trans_marker_sound`, `forall_marker_sound`). -/
def markDef (Rb : RBox (RSym RN)) : Enc CN RN → ℕ → D → Prop
  | .ria _ Cs _ _ A, q => mset (liftK K) Rb A (li Cs) q
  | .trans _ Cs _ T, _ => fun x => ∃ y, (liftK K).role T x y ∧ ∀ C ∈ li Cs, (liftK K).conc C y
  | .fall _ Ds Cs _ T _, _ => fun x => ∀ y, (liftK K).role T x y →
      (∀ C ∈ li Ds, (liftK K).conc C y) → ∃ C ∈ li Cs, (liftK K).conc C y

/-- The markers of all families. -/
def markM (Rb : RBox (RSym RN)) (encs : List (Enc CN RN)) : ℕ × ℕ → D → Prop
  | (k, q) => if hk : k < encs.length then markDef K Rb (encs.get ⟨k, hk⟩) q else fun _ => False

/-- The marker states a family uses: every state for an automaton, `0`
otherwise. -/
def EncQ : Enc CN RN → ℕ → Prop
  | .ria .., _ => True
  | _, q => q = 0

/-- The concept symbols of family `k` are names, definers, or its own markers. -/
theorem encCl_syms (k : ℕ) (e : Enc CN RN) :
    ∀ oc ∈ encCl k e, ∀ a ∈ oc.body ++ oc.head, ∀ B, a.conSym = some B →
      (∃ c, B = .inl c) ∨ ∃ q, B = mkK k q ∧ EncQ e q := by
  intro oc hoc a ha B hB
  have hli : ∀ (L : List (CSym CN RN)) (b : MCon CN RN), b ∈ li L → ∃ c, b = .inl c := by
    intro L b hb; simp only [li, List.mem_map] at hb; obtain ⟨c, -, rfl⟩ := hb; exact ⟨c, rfl⟩
  have hX : ∀ (L : List (CSym CN RN)) (a : OA (FQ CN RN) (MCon CN RN) (RSym RN)),
      a ∈ (onX (li L) : List (OA (FQ CN RN) (MCon CN RN) (RSym RN))) → a.conSym = some B →
      ∃ c, B = .inl c := by
    intro L a ha h
    simp only [onX, List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
    simp only [OA.conSym, Option.some.injEq] at h; subst h; exact hli L b hb
  have hZ : ∀ (L : List (CSym CN RN)) (a : OA (FQ CN RN) (MCon CN RN) (RSym RN)),
      a ∈ (onZ (li L) : List (OA (FQ CN RN) (MCon CN RN) (RSym RN))) → a.conSym = some B →
      ∃ c, B = .inl c := by
    intro L a ha h
    simp only [onZ, List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
    simp only [OA.conSym, Option.some.injEq] at h; subst h; exact hli L b hb
  have hmk : ∀ q, (OA.cx (mkK k q) : OA (FQ CN RN) (MCon CN RN) (RSym RN)).conSym = some B →
      B = mkK k q := fun q h => by simpa [OA.conSym] using h.symm
  cases e with
  | ria Gs Cs Ds R A =>
    simp only [encCl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | (hoc | rfl)
    · rcases List.mem_append.1 ha with ha | ha
      · exact Or.inl (hX Cs a ha hB)
      · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr ⟨1, hmk 1 hB, trivial⟩
    · simp only [markerMv, List.mem_append, List.mem_map] at hoc
      rcases hoc with ⟨m, -, rfl⟩ | ⟨p, -, rfl⟩
      · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · simp [OA.conSym] at hB
        · exact Or.inr ⟨m.2.2, by simpa [OA.conSym] using hB.symm, trivial⟩
        · exact Or.inr ⟨_, hmk _ hB, trivial⟩
      · simp only [List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl <;> exact Or.inr ⟨_, hmk _ hB, trivial⟩
    · rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact Or.inl (hX Gs a ha hB)
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr ⟨0, hmk 0 hB, trivial⟩
      · exact Or.inl (hX Ds a ha hB)
  | trans Gs Cs Ds T =>
    simp only [encCl, transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hoc
    rcases hoc with rfl | rfl | rfl
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | (ha | rfl)
      · simp [OA.conSym] at hB
      · exact Or.inl (hZ Cs a ha hB)
      · exact Or.inr ⟨0, hmk 0 hB, rfl⟩
    · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · simp [OA.conSym] at hB
      · exact Or.inr ⟨0, by simpa [OA.conSym] using hB.symm, rfl⟩
      · exact Or.inr ⟨0, hmk 0 hB, rfl⟩
    · rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact Or.inl (hX Gs a ha hB)
        · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr ⟨0, hmk 0 hB, rfl⟩
      · exact Or.inl (hX Ds a ha hB)
  | fall Gs Ds Cs R T Ls =>
    simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap, List.mem_singleton,
      List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | ⟨L, -, rfl | rfl⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact Or.inl (hX Gs a ha hB)
      · simp only [List.mem_singleton] at ha; subst ha; exact Or.inr ⟨0, hmk 0 hB, rfl⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | rfl | ha | ha
      · exact Or.inr ⟨0, hmk 0 hB, rfl⟩
      · simp [OA.conSym] at hB
      · exact Or.inl (hZ Ds a ha hB)
      · exact Or.inl (hZ Cs a ha hB)
    · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inr ⟨0, hmk 0 hB, rfl⟩
      · simp [OA.conSym] at hB
      · exact Or.inr ⟨0, by simpa [OA.conSym] using hB.symm, rfl⟩

theorem consumer_sem {F Con Rol : Type} [DecidableEq Con] {I : Interp F Con Rol D}
    {Gs Cs Ds : List Con} {R : Rol} (h : Model I [consumer Gs Cs Ds R]) :
    ∀ d e, (∀ G ∈ Gs, I.conc G d) → I.role R d e → (∀ C ∈ Cs, I.conc C e) → ∃ B ∈ Ds, I.conc B d := by
  intro d e hG hR hC
  obtain ⟨a, ha, hh⟩ := h _ (List.mem_singleton_self _) d (fun _ => e) (by
    intro a ha
    simp only [consumer, List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact (holds_onX I Gs d _).2 hG a ha
    · exact hR
    · exact (holds_onZ I Cs d _).2 hC a ha)
  simp only [consumer, onX, List.mem_map] at ha
  obtain ⟨B, hB, rfl⟩ := ha
  exact ⟨B, hB, hh⟩

variable (intro : Concept CN RN → Bool)

/-- **KM's marker families are definable** (`ria_marker_sound`,
`trans_marker_sound`, `forall_marker_sound`, one marker block per family). -/
theorem markSound_mkS {Tc : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))} {Rb : RBox (RSym RN)}
    {encs : List (Enc CN RN)} (hok : ∀ e ∈ encs, EncOK Tc Rb e) :
    MarkSound Tc Rb (mkS encs) := by
  intro D K htr hR
  refine ⟨markM K Rb encs, ?_⟩
  intro oc hoc
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
  suffices H : Model (extM K (markM K Rb encs)) (encCl k.val (encs.get k)) from H oc hk
  have hok' := hok _ (List.get_mem encs k)
  have hget : ∀ q, markM K Rb encs (k.val, q) = markDef K Rb (encs.get k) q := fun q => by
    simp only [markM, dif_pos k.2]
  have hsyms := encCl_syms k.val (encs.get k)
  generalize encs.get k = e at hok' hget hsyms
  have hRl : RModel (liftK K) Rb := hR
  have htrl : Model (liftK K) (Tc.map (mapOC Sum.inl Sum.inl id)) :=
    (model_push_iff Sum.inl Sum.inl id (J := liftK K)).1 htr
  have hone : ∀ c ∈ Tc, Model (liftK K) [mapOC Sum.inl Sum.inl id c] :=
    fun c hc oc' h => htrl oc' (by
      simp only [List.mem_singleton] at h; subst h; exact List.mem_map_of_mem hc)
  have hfr : ∀ (L : List (CSym CN RN)) q, mkK k.val q ∉ li L := by
    intro L q h; simp [li, mkK] at h
  cases e with
  | ria Gs Cs Ds R A =>
    obtain ⟨hc, hacc⟩ := hok'
    have hcons := consumer_sem (by simpa only [mapOC_consumer] using hone _ hc)
    obtain ⟨-, hm⟩ := ria_marker_sound (I := liftK K) (Rb := Rb) (Gs := li Gs) (Cs := li Cs)
      (Ds := li Ds) (mkK_inj k.val) (fun q => ⟨hfr Gs q, hfr Cs q, hfr Ds q⟩) hRl hacc hcons
    refine model_congr (J := updR (liftK K) (mkK k.val) (mset (liftK K) Rb A (li Cs)))
      (J' := extM K (markM K Rb encs)) (L := encCl k.val (.ria Gs Cs Ds R A)) rfl rfl
      (fun oc hoc a ha B hB => ?_) hm
    rcases hsyms oc hoc a ha B hB with ⟨c, rfl⟩ | ⟨q, rfl, -⟩
    · rw [updR_ne _ (fun q h => by simp [mkK] at h)]; rfl
    · rw [updR_mk (mkK_inj _)]
      show _ = markM K Rb encs (k.val, q)
      rw [hget]; rfl
  | trans Gs Cs Ds T =>
    obtain ⟨hc, hch⟩ := hok'
    have htrans : Transitive (liftK K) T := fun a b c h1 h2 => hR.2 _ hch a b c h1 h2
    have hsrc : Model (liftK K) [consumer (li Gs) (li Cs) (li Ds) T] := by
      simpa only [mapOC_consumer] using hone _ hc
    obtain ⟨hm, -, -, -⟩ := trans_marker_sound (liftK K) (P := mkK k.val 0)
      ⟨hfr Gs 0, hfr Cs 0, hfr Ds 0⟩ htrans hsrc
    refine model_congr (J := upd (liftK K) (mkK k.val 0) (fun x => ∃ y, (liftK K).role T x y ∧ ∀ C ∈ li Cs, (liftK K).conc C y))
      (J' := extM K (markM K Rb encs)) (L := encCl k.val (.trans Gs Cs Ds T)) rfl rfl
      (fun oc hoc a ha B hB => ?_) hm
    rcases hsyms oc hoc a ha B hB with ⟨c, rfl⟩ | ⟨q, rfl, hq⟩
    · rw [upd_conc_ne _ _ (by simp [mkK])]; rfl
    · cases hq
      rw [upd_conc_eq]
      show _ = markM K Rb encs (k.val, 0)
      rw [hget]; rfl
  | fall Gs Ds Cs R T Ls =>
    obtain ⟨hc, hch, hTR, hLT⟩ := hok'
    have htrans : Transitive (liftK K) T := fun a b c h1 h2 => hR.2 _ hch a b c h1 h2
    have hsrc : Model (liftK K) [universal (li Gs) (li Ds) (li Cs) R] := by
      simpa only [mapOC_universal] using hone _ hc
    obtain ⟨hm, -, -, -⟩ := forall_marker_sound (liftK K) (M := mkK k.val 0)
      ⟨hfr Gs 0, hfr Ds 0, hfr Cs 0⟩ htrans (fun a b h => subR_sem hRl.1 hTR h)
      (fun L hL a b h => subR_sem hRl.1 (hLT L hL) h) hsrc
    refine model_congr (J := upd (liftK K) (mkK k.val 0) (fun x => ∀ y, (liftK K).role T x y → (∀ C ∈ li Ds, (liftK K).conc C y) → ∃ C ∈ li Cs, (liftK K).conc C y))
      (J' := extM K (markM K Rb encs)) (L := encCl k.val (.fall Gs Ds Cs R T Ls)) rfl rfl
      (fun oc hoc a ha B hB => ?_) hm
    rcases hsyms oc hoc a ha B hB with ⟨c, rfl⟩ | ⟨q, rfl, hq⟩
    · rw [upd_conc_ne _ _ (by simp [mkK])]; rfl
    · cases hq
      rw [upd_conc_eq]
      show _ = markM K Rb encs (k.val, 0)
      rw [hget]; rfl

end Mark


section Adm

open Front FrontQ

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)}

theorem roleOf_mapOA {F Con Rol F' Con' : Type} (φF : F → F') (φC : Con → Con') (a : OA F Con Rol) :
    roleOf (mapOA φF φC id a) = roleOf a := by
  cases a <;> rfl

theorem roleOf_onX {F Con Rol : Type} (L : List Con) :
    ∀ a ∈ (onX L : List (OA F Con Rol)), roleOf a = none := by
  intro a ha; simp only [onX, List.mem_map] at ha; obtain ⟨b, -, rfl⟩ := ha; rfl

theorem admS_free {O' : List (MCl CN RN)} {oc : MCl CN RN} (h : ∀ a ∈ oc.body, roleOf a = none) :
    AdmS ivS Rb O' oc :=
  Or.inl (Or.inl (Or.inl (fun a ha R hR => by rw [h a ha] at hR; cases hR)))

theorem mapOC_inclC (S R : RSym RN) :
    mapOC (Sum.inl : FSym CN RN → FQ CN RN) (Sum.inl : CSym CN RN → MCon CN RN) id
      (inclC S R : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) = inclC S R := rfl

theorem mapOC_bridgeC (U : RSym RN) :
    mapOC (Sum.inl : FSym CN RN → FQ CN RN) (Sum.inl : CSym CN RN → MCon CN RN) id
      (bridgeC ivS U : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) = bridgeC ivS U := rfl

variable {Tc : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))}

theorem mem_frB_T {c : OClause (FSym CN RN) (CSym CN RN) (RSym RN)} (h : c ∈ Tc) :
    mapOC Sum.inl Sum.inl id c ∈ frB Tc (mkS encs) :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_frB_enc (k : Fin encs.length) {c : MCl CN RN} (h : c ∈ encCl k.val (encs.get k)) :
    c ∈ frB Tc (mkS encs) :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩)

theorem mem_frS_tr {c : OClause (FSym CN RN) (CSym CN RN) (RSym RN)} (h : c ∈ Front.tr intro O rs) :
    mapOC Sum.inl Sum.inl id c ∈ frS intro O rs (mkS encs) := mem_frB_T h

theorem bridge_mem_T (hbr : ∀ r ∈ rs, ∀ oc ∈ bridges r, oc ∈ Tc) {r : RN} (hr : r ∈ rs)
    (V : RSym RN) (hV : V = .inl r ∨ V = .inr r) :
    (bridgeC ivS V : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Tc := by
  rcases hV with rfl | rfl <;> exact hbr r hr _ (by simp [bridges, bridgeC, ivS])

theorem bridge_mem_tr {r : RN} (hr : r ∈ rs) (V : RSym RN) (hV : V = .inl r ∨ V = .inr r) :
    (bridgeC ivS V : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
  rcases hV with rfl | rfl <;> simp [bridges, bridgeC, ivS]

/-- **Admissibility of KM's equality-free clauses**: `tr`'s clauses meeting
`TrAdm` and the marker families meeting `EncAdm`. -/
theorem adm_frB (htr : ∀ oc ∈ Tc, TrAdm encs Rb rs oc)
    (hbr : ∀ r ∈ rs, ∀ oc ∈ bridges r, oc ∈ Tc)
    (henc : ∀ e ∈ encs, EncAdm Rb e) (hmir : Mirror ivS Rb) :
    ∀ oc ∈ frB Tc (mkS encs), AdmS ivS Rb (frB Tc (mkS encs)) oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    rcases htr c hc with hs | ⟨e, he, hce⟩ | ⟨S, R, hSR, rfl⟩ | ⟨U, rfl, hU⟩
    · refine Or.inl (Or.inl (Or.inl (fun a ha R hR => ?_)))
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact hs a0 ha0 R (by rw [← hR, roleOf_mapOA])
    · obtain ⟨k, rfl⟩ := List.get_of_mem he
      have hin := fun c (h : c ∈ encCl k.val (encs.get k)) => mem_frB_enc (Tc := Tc) k h
      have ha := henc _ (List.get_mem encs k)
      generalize encs.get k = e at hce ha hin
      cases e with
      | ria Gs Cs Ds R A =>
        cases hce
        rw [mapOC_consumer]
        refine Or.inl (Or.inl (Or.inr (Or.inl ⟨li Gs, li Cs, li Ds, R, A, mkK k.val, rfl, ha.1,
          hin _ (by simp [encCl]), fun c hc => hin c (by simp [encCl, hc]),
          hin _ (by simp [encCl])⟩)))
      | trans Gs Cs Ds T =>
        cases hce
        rw [mapOC_consumer]
        exact Or.inl (Or.inr (Or.inl ⟨li Gs, li Cs, li Ds, T, mkK k.val 0, rfl,
          hin _ (by simp [encCl, transMarker]), hin _ (by simp [encCl, transMarker]),
          Or.inr (hin _ (by simp [encCl, transMarker])), ha⟩))
      | fall Gs Ds Cs R T Ls =>
        cases hce
        rw [mapOC_universal]
        have hp : ∀ L ∈ Ls, (propC (mkK k.val 0) L : MCl CN RN) ∈ frB Tc (mkS encs) ∧
            (universal [mkK k.val 0] (li Ds) (li Cs) L : MCl CN RN) ∈ frB Tc (mkS encs) := by
          intro L hL
          refine ⟨hin _ ?_, hin _ ?_⟩ <;>
          · simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨L, hL, by simp [propC, universal, onX]⟩
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨li Gs, li Ds, li Cs, R, Ls, mkK k.val 0, rfl,
          Or.inr (hin _ (by simp [encCl, forallMarker])), hp, ha.2⟩)))
    · rw [mapOC_inclC]
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨S, R, hSR, rfl⟩))))
    · rw [mapOC_bridgeC]
      refine bridge_adm hmir (fun w hw V hV => ?_)
      obtain ⟨r, hr, hV'⟩ := hU w hw V hV
      rw [← mapOC_bridgeC]
      exact mem_frB_T (bridge_mem_T hbr hr V hV')
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    have hin := fun c (h : c ∈ encCl k.val (encs.get k)) => mem_frB_enc (Tc := Tc) k h
    have ha := henc _ (List.get_mem encs k)
    generalize encs.get k = e at hk ha hin
    cases e with
    | ria Gs Cs Ds R A =>
      simp only [encCl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hk
      rcases hk with rfl | (hk | rfl)
      · exact admS_free (roleOf_onX _)
      · simp only [markerMv, List.mem_append, List.mem_map] at hk
        rcases hk with ⟨m, hm, rfl⟩ | ⟨p, -, rfl⟩
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨m.2.1, A, mkK k.val, m.1, m.2.2, rfl,
            ha.2 m hm, fun c hc => hin c (by simp [encCl, hc])⟩))))
        · exact admS_free (by simp [roleOf])
      · refine admS_free (fun a ha' => ?_)
        rcases List.mem_append.1 ha' with ha' | ha'
        · exact roleOf_onX _ a ha'
        · simp only [List.mem_singleton] at ha'; subst ha'; rfl
    | trans Gs Cs Ds T =>
      have h1 := hin _ (by simp [encCl, transMarker] : (⟨.out T (.z 0) :: onZ (li Cs), [.cx (mkK k.val 0)]⟩ : MCl CN RN) ∈ _)
      have h2 := hin _ (by simp [encCl, transMarker] : (⟨[.out T (.z 0), .cn (mkK k.val 0) (.z 0)], [.cx (mkK k.val 0)]⟩ : MCl CN RN) ∈ _)
      simp only [encCl, transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨[], li Cs, [mkK k.val 0], T, mkK k.val 0, rfl, h1, h2,
          Or.inl rfl, ha⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨[], [mkK k.val 0], [mkK k.val 0], T, mkK k.val 0, rfl, h2, h2,
          Or.inl rfl, ha⟩))
      · refine admS_free (fun a ha' => ?_)
        rcases List.mem_append.1 ha' with ha' | ha'
        · exact roleOf_onX _ a ha'
        · simp only [List.mem_singleton] at ha'; subst ha'; rfl
    | fall Gs Ds Cs R T Ls =>
      have hp : ∀ L ∈ Ls, (propC (mkK k.val 0) L : MCl CN RN) ∈ frB Tc (mkS encs) ∧
          (universal [mkK k.val 0] (li Ds) (li Cs) L : MCl CN RN) ∈ frB Tc (mkS encs) := by
        intro L hL
        refine ⟨hin _ ?_, hin _ ?_⟩ <;>
        · simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨L, hL, by simp [propC, universal, onX]⟩
      simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap, List.mem_singleton,
        List.not_mem_nil, or_false] at hk
      rcases hk with rfl | ⟨L, hL, rfl | rfl⟩
      · exact admS_free (roleOf_onX _)
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨[mkK k.val 0], li Ds, li Cs, L, Ls, mkK k.val 0, rfl,
          Or.inl rfl, hp, fun w hw => Or.inr (ha.1 L hL w hw)⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨L, Ls, mkK k.val 0, rfl, fun L' hL' => (hp L' hL').1,
          ha.1 L hL⟩)))

theorem adm_frS (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncAdm Rb e) (hmir : Mirror ivS Rb) :
    ∀ oc ∈ frS intro O rs (mkS encs), AdmS ivS Rb (frS intro O rs (mkS encs)) oc :=
  adm_frB htr (fun r hr oc hoc => List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)) henc hmir

end Adm


section Guard

open Front FrontQ

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN]

theorem guarded_of {F Con Rol : Type} {oc : OClause F Con Rol}
    (ht : ∀ a ∈ oc.body ++ oc.head, a.term? = none ∨ a.term? = some (.z 0))
    (hg : (∀ a ∈ oc.body ++ oc.head, a.term? = none) ∨ ∃ S, OA.out S (.z 0) ∈ oc.body) :
    oc.Guarded := by
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_⟩
  · rcases ht a (List.mem_append_left _ ha) with h | h <;> simp [OA.hasF, h]
  · rcases hg with hg | ⟨S, hS⟩
    · rw [hg a ha] at hj; cases hj
    · rcases ht a ha with h | h
      · rw [h] at hj; cases hj
      · rw [h] at hj; cases hj; exact ⟨_, hS, rfl⟩

theorem onX_term {F Con Rol : Type} (L : List Con) : ∀ a ∈ (onX L : List (OA F Con Rol)), a.term? = none := by
  intro a ha; simp only [onX, List.mem_map] at ha; obtain ⟨b, -, rfl⟩ := ha; rfl

theorem onZ_term {F Con Rol : Type} (L : List Con) :
    ∀ a ∈ (onZ L : List (OA F Con Rol)), a.term? = some (.z 0) := by
  intro a ha; simp only [onZ, List.mem_map] at ha; obtain ⟨b, -, rfl⟩ := ha; rfl

/-- Every marker clause is guarded. -/
theorem mkS_guarded (encs : List (Enc CN RN)) : ∀ oc ∈ mkS encs, oc.Guarded := by
  intro oc hoc
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
  generalize encs.get k = e at hk
  have hX := @onX_term (FQ CN RN) (MCon CN RN) (RSym RN)
  have hZ := @onZ_term (FQ CN RN) (MCon CN RN) (RSym RN)
  cases e with
  | ria Gs Cs Ds R A =>
    simp only [encCl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | (hk | rfl)
    · refine guarded_of (fun a ha => Or.inl ?_) (Or.inl fun a ha => ?_) <;>
      · rcases List.mem_append.1 ha with ha | ha
        · exact hX _ a ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
    · simp only [markerMv, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨m, -, rfl⟩ | ⟨p, -, rfl⟩
      · refine guarded_of (fun a ha => ?_) (Or.inr ⟨m.2.1, by simp⟩)
        simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [OA.term?]
      · refine guarded_of (fun a ha => Or.inl ?_) (Or.inl fun a ha => ?_) <;>
        · simp only [List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl
    · refine guarded_of (fun a ha => Or.inl ?_) (Or.inl fun a ha => ?_) <;>
      · rcases List.mem_append.1 ha with ha | ha
        · rcases List.mem_append.1 ha with ha | ha
          · exact hX _ a ha
          · simp only [List.mem_singleton] at ha; subst ha; rfl
        · exact hX _ a ha
  | trans Gs Cs Ds T =>
    simp only [encCl, transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine guarded_of (fun a ha => ?_) (Or.inr ⟨T, by simp⟩)
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | (ha | rfl)
      · exact Or.inr rfl
      · exact Or.inr (hZ _ a ha)
      · exact Or.inl rfl
    · refine guarded_of (fun a ha => ?_) (Or.inr ⟨T, by simp⟩)
      simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [OA.term?]
    · refine guarded_of (fun a ha => Or.inl ?_) (Or.inl fun a ha => ?_) <;>
      · rcases List.mem_append.1 ha with ha | ha
        · rcases List.mem_append.1 ha with ha | ha
          · exact hX _ a ha
          · simp only [List.mem_singleton] at ha; subst ha; rfl
        · exact hX _ a ha
  | fall Gs Ds Cs R T Ls =>
    simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap, List.mem_singleton,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | ⟨L, -, rfl | rfl⟩
    · refine guarded_of (fun a ha => Or.inl ?_) (Or.inl fun a ha => ?_) <;>
      · rcases List.mem_append.1 ha with ha | ha
        · exact hX _ a ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
    · refine guarded_of (fun a ha => ?_) (Or.inr ⟨L, by simp⟩)
      simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | rfl | ha | ha
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr (hZ _ a ha)
      · exact Or.inr (hZ _ a ha)
    · refine guarded_of (fun a ha => ?_) (Or.inr ⟨L, by simp⟩)
      simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [OA.term?]

end Guard


/-! ## SRIQ end to end with KM's marker families -/

section EndToEndEnc

open Front FrontQ EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAx CN RN)} {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)}

/-- A `__ria__` family with KM's automaton (`kmAut` over the representative
configuration) meets both conditions whenever the builder's fail-closed flag
is unset (`km_rep_lang`). -/
theorem enc_ria_km {ns : RSym RN → Bool} {rep : RSym RN → RSym RN} (h : RepOK Rb ns rep) {n : ℕ}
    {t : RSym RN} (hnc : nc (repCfg Rb ns rep) n [] (rep t) = true) (Gs Cs Ds : List (CSym CN RN)) :
    EncAdm Rb (.ria Gs Cs Ds t (kmAut (repCfg Rb ns rep) n (rep t))) ∧
      ∀ w, AccW Rb (kmAut (repCfg Rb ns rep) n (rep t)) 0 w 1 → Gen Rb t w :=
  let hl := km_rep_lang h hnc
  ⟨⟨hl.1, hl.2.1⟩, hl.2.2⟩

theorem hsub_frS (hsubT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs) :
    ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs (mkS encs) := by
  intro p hp
  rw [← mapOC_inclC]
  exact mem_frS_tr (hsubT p hp)

attribute [local irreducible] saturateE runE

variable {fr : GF (kmS intro O rs X (mkS encs)) → ℕ} {rid : GR (kmS intro O rs X (mkS encs)) → ℕ}

local notation "RE" => rustSetupE (finLE (kmS intro O rs X (mkS encs)) (symsS intro O rs X (mkS encs))) fr rid

/-- **SRIQ end to end with KM's marker families, subsumption for every
pair.** For ALCHI axioms with role inclusions and inverse roles, number
restrictions over simple roles, and a mirrored RBox with chains and
transitivity whose inverse roles have bridges, encoded by `__ria__`,
`__trans__` and `∀` marker families (`encs`) that meet their soundness
(`EncOK`) and completeness (`EncAdm`) conditions, with every clause of
`tr` admitted (`TrAdm`): one saturation of the engine's run gives `A ⊑ B`
exactly, for all `A`, `B`. -/
theorem km_sriq_enc_entails_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimple Rb X) (hinv : InvBridged Rb rs) (A B : CN) :
    (PClause.bot ∈ saturateE RE (.inl (some (sname intro O rs X (mkS encs) A))) ∨
      unitG (.p (.c (sname intro O rs X (mkS encs) B)) none) ∈
        saturateE RE (.inl (some (sname intro O rs X (mkS encs) A)))) ↔ SEntails O X Rb A B :=
  km_sriq_rust_entails_iff hfr hrid hcov hneg
    (adm_frS htr (fun e he => (henc e he).2) hmir) (hsub_frS hsubT) hX hinv
    (markSound_mkS (fun e he => (henc e he).1)) (mkS_guarded encs) A B

theorem km_sriq_enc_unsat_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimple Rb X) (hinv : InvBridged Rb rs) (A : CN) :
    PClause.bot ∈ saturateE RE (.inl (some (sname intro O rs X (mkS encs) A))) ↔ SUnsat O X Rb A :=
  km_sriq_rust_unsat_iff hfr hrid hcov hneg
    (adm_frS htr (fun e he => (henc e he).2) hmir) (hsub_frS hsubT) hX hinv
    (markSound_mkS (fun e he => (henc e he).1)) (mkS_guarded encs) A

theorem km_sriq_enc_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimple Rb X) (hinv : InvBridged Rb rs) :
    PClause.bot ∉ saturateE RE (.inl none) ↔ SConsistent O X Rb :=
  km_sriq_rust_consistent_iff hfr hrid hcov hneg
    (adm_frS htr (fun e he => (henc e he).2) hmir) (hsub_frS hsubT) hX hinv
    (markSound_mkS (fun e he => (henc e he).1)) (mkS_guarded encs)

end EndToEndEnc

end ContextCalculus.CBAlg.FrontSRIQ
