import ContextCalculus.CBAlg.PredK
import ContextCalculus.CBAlg.FrontPosS

/-!
# KM's value singleton clause as a nominal

A data value `v` that the frontend keeps with its singleton clause
`v(z₀) ∧ v(z₁) → z₀ ≈ z₁` (docs/DATATYPES.md, "Value singletons") puts the
clause set outside every guarded CB theorem: the two variables have no role
atom to `x`.  This module gives a shape-compatible encoding: the clause says
that `v` has at most one element, which is `v(x) → N_v(x)` for a fresh
nominal concept `N_v` under the nominal semantics of `EngineLoop`
(`EntailsNom`: every nominal concept denotes exactly one element).  The new
clause has no variable, so it has every shape the positive-nominal route
needs (`RShape`).

* **`sing_entails_iff`**, **`sing_unsat_iff`**, **`sing_consistent_iff`**:
  an equality-free clause set with the singleton clauses of the values `V`
  has exactly the answers of the clause set over `Con ⊕ Con` with
  `v(x) → N_v(x)` (`N_v = .inr v`) under the nominal semantics.
* **`sing_rshape`**: the encoded clause set keeps `RShape`.
* **`km_sing_entails_iff`**: with the positive route's readout
  (`posRun_entails_iff`), a run state on the encoded clause set that meets
  `PosRunOK` reads off exactly the subsumptions of the clause set with the
  singleton clauses.
-/

namespace ContextCalculus.CBAlg.DataSing

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal EngineLoop SoundB PredK Redirect

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- KM's value singleton clause. -/
def singCl (v : Con) : OClauseE F Con Rol := ⟨[.cn v (.z 0), .cn v (.z 1)], [], [(.z 0, .z 1)], []⟩

/-- The clause `v(x) → N_v(x)`. -/
def vCl (v : Con) : OClause F (Con ⊕ Con) Rol := ⟨[.cx (.inl v)], [.cx (.inr v)]⟩

/-- The clause set with the singleton clauses. -/
def withSing (O : List (OClause F Con Rol)) (V : List Con) : List (OClauseE F Con Rol) :=
  O.map (fun oc => ⟨oc.body, oc.head, [], []⟩) ++ V.map singCl

/-- The encoded clause set. -/
def encSing (O : List (OClause F Con Rol)) (V : List Con) : List (OClause F (Con ⊕ Con) Rol) :=
  O.map (mapOC id Sum.inl id) ++ V.map vCl

variable {D : Type}

theorem modelE_withSing {I : Interp F Con Rol D} {O : List (OClause F Con Rol)} {V : List Con} :
    ModelE I (withSing O V) ↔ Model I O ∧ ∀ v ∈ V, ∀ a b, I.conc v a → I.conc v b → a = b := by
  constructor
  · intro h
    refine ⟨fun oc hoc d e hb => ?_, fun v hv a b ha hb => ?_⟩
    · rcases h _ (List.mem_append_left _ (List.mem_map.2 ⟨oc, hoc, rfl⟩)) d e hb with h | ⟨_, h, _⟩ |
        ⟨_, h, _⟩
      · exact h
      · cases h
      · cases h
    · rcases h _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)) a (fun j => if j = 0 then a else b)
        (by simp [singCl, holdsO, evalO, ha, hb]) with ⟨_, h, _⟩ | ⟨q, hq, hh⟩ | ⟨_, h, _⟩
      · cases h
      · simp only [singCl, List.mem_singleton] at hq; subst hq; simpa [evalO] using hh
      · cases h
  · rintro ⟨h1, h2⟩ oc hoc d e hb
    rcases List.mem_append.1 hoc with h | h
    · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
      exact Or.inl (h1 oc0 h0 d e hb)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      refine Or.inr (Or.inl ⟨_, List.mem_singleton_self _, ?_⟩)
      exact h2 v hv _ _ (hb (.cn v (.z 0)) (by simp [singCl])) (hb (.cn v (.z 1)) (by simp [singCl]))

theorem model_encSing {J : Interp F (Con ⊕ Con) Rol D} {O : List (OClause F Con Rol)} {V : List Con} :
    Model J (encSing O V) ↔
      Model (pushI id Sum.inl id J) O ∧ ∀ v ∈ V, ∀ d, J.conc (.inl v) d → J.conc (.inr v) d := by
  constructor
  · intro h
    refine ⟨(FrontSRIQ.model_push_iff id Sum.inl id).2 (fun oc hoc => h oc (List.mem_append_left _ hoc)),
      fun v hv d hd => ?_⟩
    obtain ⟨a, ha, hh⟩ := h _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)) d (fun _ => d)
      (by simpa [vCl, holdsO] using hd)
    simp only [vCl, List.mem_singleton] at ha; subst ha; exact hh
  · rintro ⟨h1, h2⟩ oc hoc d e hb
    rcases List.mem_append.1 hoc with h | h
    · exact (FrontSRIQ.model_push_iff id Sum.inl id).1 h1 oc h d e hb
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      exact ⟨_, List.mem_singleton_self _, h2 v hv d (by simpa [vCl, holdsO] using hb)⟩

/-- The extension of a model with singletons by the nominals: `N_v` is the
element of `v` if there is one, `d0` otherwise. -/
noncomputable def extN (I : Interp F Con Rol D) (d0 : D) : Interp F (Con ⊕ Con) Rol D := by
  classical
  exact ⟨Sum.elim I.conc (fun v e => e = if h : ∃ d, I.conc v d then h.choose else d0), I.role, I.fn⟩

theorem extN_model {I : Interp F Con Rol D} {O : List (OClause F Con Rol)} {V : List Con}
    (hI : ModelE I (withSing O V)) (d0 : D) : Model (extN I d0) (encSing O V) ∧ NomOK (extN I d0) Sum.inr := by
  classical
  obtain ⟨h1, h2⟩ := modelE_withSing.1 hI
  refine ⟨model_encSing.2 ⟨h1, fun v hv d hd => ?_⟩, fun v => ⟨_, fun e => Iff.rfl⟩⟩
  have hex : ∃ d, I.conc v d := ⟨d, hd⟩
  show d = _
  rw [dif_pos hex]
  exact h2 v hv _ _ hd hex.choose_spec

theorem push_sing {J : Interp F (Con ⊕ Con) Rol D} {O : List (OClause F Con Rol)} {V : List Con}
    (hJ : Model J (encSing O V)) (hN : NomOK J Sum.inr) : ModelE (pushI id Sum.inl id J) (withSing O V) := by
  obtain ⟨h1, h2⟩ := model_encSing.1 hJ
  refine modelE_withSing.2 ⟨h1, fun v _ a b ha hb => ?_⟩
  obtain ⟨c, hc⟩ := hN v
  exact ((hc a).1 (h2 v ‹_› a ha)).trans ((hc b).1 (h2 v ‹_› b hb)).symm

/-- **The singleton clauses as nominals: subsumption.** -/
theorem sing_entails_iff (O : List (OClause F Con Rol)) (V : List Con) (A B : Con) :
    EntailsE (withSing O V) A B ↔ EntailsNom (encSing O V) Sum.inr (.inl A) (.inl B) := by
  constructor
  · intro h D J hJ hN d hA
    exact h D (pushI id Sum.inl id J) (push_sing hJ hN) d hA
  · intro h D I hI d hA
    obtain ⟨hm, hn⟩ := extN_model hI d
    exact h D (extN I d) hm hn d hA

theorem sing_unsat_iff (O : List (OClause F Con Rol)) (V : List Con) (A : Con) :
    UnsatE (withSing O V) A ↔
      ∀ (D : Type) (J : Interp F (Con ⊕ Con) Rol D), Model J (encSing O V) → NomOK J Sum.inr →
        ∀ d, ¬ J.conc (.inl A) d := by
  constructor
  · intro h D J hJ hN d hA
    exact h D (pushI id Sum.inl id J) (push_sing hJ hN) d hA
  · intro h D I hI d hA
    obtain ⟨hm, hn⟩ := extN_model hI d
    exact h D (extN I d) hm hn d hA

theorem sing_consistent_iff (O : List (OClause F Con Rol)) (V : List Con) :
    (∃ (D : Type) (I : Interp F Con Rol D), ModelE I (withSing O V) ∧ Nonempty D) ↔
      ∃ (D : Type) (J : Interp F (Con ⊕ Con) Rol D), Nonempty D ∧ Model J (encSing O V) ∧ NomOK J Sum.inr := by
  constructor
  · rintro ⟨D, I, hI, ⟨d⟩⟩
    obtain ⟨hm, hn⟩ := extN_model hI d
    exact ⟨D, extN I d, ⟨d⟩, hm, hn⟩
  · rintro ⟨D, J, hne, hJ, hN⟩
    exact ⟨D, pushI id Sum.inl id J, push_sing hJ hN, hne⟩

theorem vCl_rshape (v : Con) : RShape (vCl v : OClause F (Con ⊕ Con) Rol) :=
  ⟨⟨by simp [vCl, OA.hasF, OA.term?], by simp [vCl, OA.term?]⟩, by simp [vCl, OA.term?],
    by simp [vCl, OA.guards], by simp [vCl, OA.guards]⟩

/-- **The encoding keeps the shape of the positive route.** -/
theorem sing_rshape {O : List (OClause F Con Rol)} (hO : ∀ oc ∈ O, RShape oc) (V : List Con) :
    ∀ oc ∈ encSing O V, RShape oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact FrontPosS.rshape_map id Sum.inl id (hO oc0 h0)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    exact vCl_rshape v

/-- **Value singletons on the positive route**: a run state on the encoded
clause set that meets the positive route's conditions reads off exactly the
subsumptions of the clause set with KM's singleton clauses. -/
theorem km_sing_entails_iff [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] {E : Type}
    {O : List (OClause F Con Rol)} (hO : ∀ oc ∈ O, RShape oc) {V : List Con}
    {R : PosRun F (Con ⊕ Con) Rol Con E} (h : PosRunOK (encSing O V) Sum.inr R)
    {e0 : E} (he0 : R.par e0 = none) {A B : Con} (hQ : R.VB e0 (.a (.l (.cx (.inl A)))))
    (hsound : ∀ c ∈ R.SE e0, ValidB (encSing O V) Sum.inr {.a (.l (.cx (.inl A)))} c)
    (hB : ∀ c ∈ R.SE e0, MaxA (R.lt e0) c (.a (.l (.cx (.inl B)))) →
      c.pos ⊆ {.a (.l (.cx (.inl B)))} ∧ c.neg ⊆ {.a (.l (.cx (.inl A)))}) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx (.inl A)))} ∧ c.pos ⊆ {.a (.l (.cx (.inl B)))}) ↔
      EntailsE (withSing O V) A B :=
  (posRun_entails_iff (sing_rshape hO V) h he0 hQ hsound hB).trans (sing_entails_iff O V A B).symm

/-! ## Non-vacuity -/

/-- `v ⊑ B` with the singleton of `v`, read on the encoded side. -/
theorem nv_sing :
    EntailsNom (encSing ([⟨[.cx 0], [.cx 1]⟩] : List (OClause Unit (Fin 2) Unit)) [0]) Sum.inr
      (.inl 0) (.inl 1) :=
  (sing_entails_iff _ _ 0 1).1 (fun D I hI d hA => by
    obtain ⟨h1, -⟩ := modelE_withSing.1 hI
    obtain ⟨a, ha, hh⟩ := h1 _ (List.mem_singleton_self _) d (fun _ => d) (by simpa [holdsO] using hA)
    simp only [List.mem_singleton] at ha; subst ha; exact hh)

/-- The clauses `→ r(x, f(x))`, `→ v(f(x))`, `→ B(f(x))`, `C(x) → v(x)`
(`v B C` = `0 1 2`). -/
abbrev mO : List (OClause Unit (Fin 3) Unit) :=
  [⟨[], [.out () (.f ())]⟩, ⟨[], [.cn 0 (.f ())]⟩, ⟨[], [.cn 1 (.f ())]⟩, ⟨[.cx 2], [.cx 0]⟩]

/-- **The singleton clause changes an answer**: with it `C ⊑ B` (the one
element of `v` is the successor with `B`), without it not; so the encoded
clause set has `C ⊑ B` under the nominal semantics. -/
theorem nv_sing_merge : EntailsE (withSing mO [0]) 2 1 ∧ ¬ Entails mO 2 1 ∧
    EntailsNom (encSing mO [0]) Sum.inr (.inl 2) (.inl 1) := by
  have h1 : EntailsE (withSing mO [0]) 2 1 := by
    intro D I hI d hC
    obtain ⟨hm, hs⟩ := modelE_withSing.1 hI
    have cl : ∀ oc ∈ mO, (∀ b ∈ oc.body, holdsO I d (fun _ => d) b) → ∀ a, oc.head = [a] →
        holdsO I d (fun _ => d) a := by
      intro oc hoc hb a hh
      obtain ⟨a', ha', h'⟩ := hm oc hoc d (fun _ => d) hb
      rw [hh, List.mem_singleton] at ha'
      exact ha' ▸ h'
    have hv : I.conc 0 (I.fn () d) := cl ⟨[], [.cn 0 (.f ())]⟩ (by simp) (by simp) (.cn 0 (.f ())) rfl
    have hB : I.conc 1 (I.fn () d) := cl ⟨[], [.cn 1 (.f ())]⟩ (by simp) (by simp) (.cn 1 (.f ())) rfl
    have hvd : I.conc 0 d := cl ⟨[.cx 2], [.cx 0]⟩ (by simp) (by simpa [holdsO] using hC) (.cx 0) rfl
    rw [hs 0 (by simp) _ _ hvd hv]; exact hB
  refine ⟨h1, fun h => ?_, (sing_entails_iff _ _ 2 1).1 h1⟩
  let I : Interp Unit (Fin 3) Unit Bool :=
    ⟨fun c b => c = 0 ∨ (c = 1 ∧ b = true) ∨ (c = 2 ∧ b = false), fun _ _ _ => True, fun _ _ => true⟩
  have hm : Model I mO := by
    intro oc hoc d e _
    simp only [mO, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl | rfl <;> simp [I, holdsO, evalO]
  have := h Bool I hm false (by simp [I])
  simp [I] at this

end ContextCalculus.CBAlg.DataSing
