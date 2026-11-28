import ContextCalculus.CBAlg.FrontRIARep

/-!
# One closure for the `__ria__`, `__trans__` and `∀` markers

`FrontTrans` closes the transitive roles (`closeI`) and `FrontRIA` closes
every role under the words of the RBox (`closeR`); KM emits all three marker
kinds into one clause set.  Here the RBox closure `closeR` (transitivity of
`T` is the chain `T ∘ T ⊑ T`) is shown to keep every clause of KM's three
encodings true at once:

* `AdmR` (section 4.15): simple bodies, `__ria__` consumers and marker
  moves, told inclusions;
* `__trans__` consumers `Γ(x) ∧ T(x,y) ∧ ⋀C(y) → Δ(x)` with
  `T(x,y) ∧ ⋀C(y) → P(x)`, `T(x,y) ∧ P(y) → P(x)`, `Γ(x) ∧ P(x) → Δ(x)`,
  provided every letter of every word of `T` is a told sub-role of `T`
  (`LetW Rb T [T]`: `T` is not a chain target other than of `T ∘ T`);
* universals `Γ(x) ∧ R(x,y) ∧ ⋀D(y) → ⋁C(y)` over a non-simple `R` with the
  `forall_transitivity_clauses` markers `Γ(x) → M(x)`, `M(x) ∧ L(x,y) →
  M(y)` and `M(x) ∧ L(x,y) ∧ ⋀D(y) → ⋁C(y)` for the literals `L ∈ Ls`,
  provided every word of `R` is one letter or has all its letters below
  some `L ∈ Ls`; and the propagation clauses themselves.

`closeAll_model`: the closure of any model of such a clause set is a model
of it and of the RBox with the same concepts, so dropping chains and
transitivity loses no answer (`entails_all_iff`, `unsat_all_iff`,
`consistent_all_iff`).  With the soundness of each marker kind
(`ria_marker_sound`, `km_ria_sound`, `trans_marker_sound`,
`forall_marker_sound`) this gives, for clause sets of these shapes, the
same answers as the source ontology with its RBox.  Non-vacuity: `uO`
(`Trans(T)`, `T ⊑ R`, `A ⊑ ∀R.B`, `A ⊑ ∃T.C`, `∃T.(B ⊓ C) ⊑ E`,
encoded with both marker kinds) is admitted (`uO_adm`) and entails
`A ⊑ E` (`nv_all_entails`).

Not covered: the deterministic marker families of
`chain_consumer_automaton_clauses` (`__riaf__`/`__riab__`, universals over
chain targets and inverse letters): they are built by subset construction,
and a move of the DFA over a non-simple letter `S` does not read every word
of `S` between its two states (reading a word of `S` may reach a larger
subset), so the move condition of `AdmR` fails for them and the closure
argument would have to reinterpret the markers as well.
-/

namespace ContextCalculus.CBAlg.FrontRIA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.CBAlg FrontTrans

variable {F Con Rol : Type} [DecidableEq Con] [DecidableEq Rol]

/-- Every letter of every word of `R` is a told sub-role of some `L ∈ Ls`. -/
def LetW (Rb : RBox Rol) (R : Rol) (Ls : List Rol) : Prop :=
  ∀ w, Gen Rb R w → ∀ U ∈ w, ∃ L ∈ Ls, SubR Rb U L

/-- The propagation clause `M(x) ∧ L(x,y) → M(y)`. -/
def propC (M : Con) (L : Rol) : OClause F Con Rol := ⟨[.cx M, .out L (.z 0)], [.cn M (.z 0)]⟩

/-- The admitted shapes of the three encodings together. -/
def AdmAll (Rb : RBox Rol) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Prop :=
  AdmR Rb O oc ∨
  -- a `__trans__` consumer (the marker clauses are consumers of this kind)
  (∃ (Gs Cs Ds : List Con) (T : Rol) (P : Con), oc = consumer Gs Cs Ds T ∧
    (⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩ : OClause F Con Rol) ∈ O ∧
    (⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩ : OClause F Con Rol) ∈ O ∧
    (oc = ⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩ ∨ (⟨onX Gs ++ [.cx P], onX Ds⟩ : OClause F Con Rol) ∈ O) ∧
    LetW Rb T [T]) ∨
  -- a universal with its `∀` propagation markers
  (∃ (Gs Ds Cs : List Con) (R : Rol) (Ls : List Rol) (M : Con), oc = universal Gs Ds Cs R ∧
    (Gs = [M] ∨ (⟨onX Gs, [.cx M]⟩ : OClause F Con Rol) ∈ O) ∧
    (∀ L ∈ Ls, (propC M L : OClause F Con Rol) ∈ O ∧ (universal [M] Ds Cs L : OClause F Con Rol) ∈ O) ∧
    ∀ w, Gen Rb R w → (∃ U, w = [U]) ∨ ∀ U ∈ w, ∃ L ∈ Ls, SubR Rb U L) ∨
  -- a propagation clause
  (∃ (L : Rol) (Ls : List Rol) (M : Con), oc = propC M L ∧
    (∀ L' ∈ Ls, (propC M L' : OClause F Con Rol) ∈ O) ∧ LetW Rb L Ls)

section Sem

variable {D : Type} {Rb : RBox Rol} {I : Interp F Con Rol D}

theorem ex_onZ (S : Interp F Con Rol D) (Cs : List Con) (d : D) (e : ℕ → D) :
    (∃ a ∈ (onZ Cs : List (OA F Con Rol)), holdsO S d e a) ↔ ∃ C ∈ Cs, S.conc C (e 0) := by
  simp [onZ, holdsO, evalO]

/-- Markers propagate along a path whose letters lie below the literals. -/
theorem prop_path {O : List (OClause F Con Rol)} (hI : Model I O) (hsub : SubModel I Rb)
    {M : Con} {Ls : List Rol} (hp : ∀ L ∈ Ls, (propC M L : OClause F Con Rol) ∈ O) :
    ∀ w, (∀ U ∈ w, ∃ L ∈ Ls, SubR Rb U L) → ∀ d e, Path I w d e → I.conc M d → I.conc M e := by
  intro w
  induction w with
  | nil => intro _ d e h hM; cases h; exact hM
  | cons U w ih =>
    intro hw d e h hM
    obtain ⟨m, hU, hpm⟩ := h
    obtain ⟨L, hL, hUL⟩ := hw U (by simp)
    obtain ⟨a, ha, hh⟩ := hI _ (hp L hL) d (fun _ => m) (by
      simp only [propC, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro a (rfl | rfl)
      · exact hM
      · exact subR_sem hsub hUL hU)
    simp only [propC, List.mem_singleton] at ha; subst ha
    exact ih (fun V hV => hw V (by simp [hV])) m e hpm hh

theorem path_last {w : List Rol} (hw : w ≠ []) {d e : D} (h : Path I w d e) :
    ∃ w' U m, w = w' ++ [U] ∧ Path I w' d m ∧ I.role U m e := by
  induction w generalizing d with
  | nil => exact absurd rfl hw
  | cons V w ih =>
    obtain ⟨m, hV, hp⟩ := h
    rcases w with _ | ⟨V', w⟩
    · simp only [Path] at hp; subst hp; exact ⟨[], V, d, rfl, rfl, hV⟩
    · obtain ⟨w', U, m', he, hp', hU⟩ := ih (by simp) hp
      exact ⟨V :: w', U, m', by simp [he], ⟨m, hV, hp'⟩, hU⟩

/-- The `__trans__` marker runs backwards along a path of sub-roles of `T`. -/
theorem trans_back {O : List (OClause F Con Rol)} (hI : Model I O) (hsub : SubModel I Rb)
    {T : Rol} {Cs : List Con} {P : Con}
    (h1 : (⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩ : OClause F Con Rol) ∈ O)
    (h2 : (⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩ : OClause F Con Rol) ∈ O) :
    ∀ w, w ≠ [] → (∀ U ∈ w, SubR Rb U T) → ∀ d e, Path I w d e → (∀ C ∈ Cs, I.conc C e) →
      I.conc P d := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons U w ih =>
    intro _ hw d e h hC
    obtain ⟨m, hU, hpm⟩ := h
    have hT : I.role T d m := subR_sem hsub (hw U (by simp)) hU
    rcases w with _ | ⟨V, w⟩
    · simp only [Path] at hpm; subst hpm
      obtain ⟨a, ha, hh⟩ := hI _ h1 d (fun _ => m) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hT
        · exact (holds_onZ I Cs d (fun _ => m)).2 hC a ha)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    · have hP := ih (by simp) (fun V' hV' => hw V' (by simp [hV'])) m e hpm hC
      obtain ⟨a, ha, hh⟩ := hI _ h2 d (fun _ => m) (by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rintro a (rfl | rfl)
        · exact hT
        · exact hP)
      simp only [List.mem_singleton] at ha; subst ha; exact hh

theorem closeAll_clause {O : List (OClause F Con Rol)} (hI : Model I O) (hsub : SubModel I Rb)
    {oc : OClause F Con Rol} (hoc : oc ∈ O) (hadm : AdmAll Rb O oc) (d : D) (e : ℕ → D)
    (hb : ∀ a ∈ oc.body, holdsO (closeR Rb I) d e a) :
    ∃ a ∈ oc.head, holdsO (closeR Rb I) d e a := by
  rcases hadm with h | ⟨Gs, Cs, Ds, T, P, rfl, h1, h2, h3, hlet⟩ |
    ⟨Gs, Ds, Cs, R, Ls, M, rfl, hseed, hLs, hwords⟩ | ⟨L, Ls, M, rfl, hLs, hlet⟩
  · exact closeR_clause hI hsub hoc h d e hb
  · -- `__trans__` consumer
    have hG : ∀ G ∈ Gs, I.conc G d :=
      (holds_onX (closeR Rb I) Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha))
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role T d (e 0) :=
      hb (.out T (.z 0)) (List.mem_append_right _ (List.mem_cons_self ..))
    have hC : ∀ C ∈ Cs, I.conc C (e 0) := (holds_onZ (closeR Rb I) Cs d e).1
      (fun a ha => hb a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    have hP : I.conc P d := trans_back hI hsub h1 h2 w (gen_ne_nil hw)
      (fun U hU => by
        obtain ⟨L, hL, hUL⟩ := hlet w hw U hU
        simp only [List.mem_singleton] at hL; subst hL; exact hUL) d (e 0) hp hC
    rcases h3 with h3 | h3
    · rw [h3]; exact ⟨.cx P, List.mem_singleton_self _, hP⟩
    · obtain ⟨a, ha, hh⟩ := hI _ h3 d e (by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact (holds_onX I Gs d e).2 hG a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact hP)
      exact ⟨a, ha, holdsO_closeR_of hh⟩
  · -- universal
    have hG : ∀ G ∈ Gs, I.conc G d :=
      (holds_onX (closeR Rb I) Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha))
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role R d (e 0) :=
      hb (.out R (.z 0)) (List.mem_append_right _ (List.mem_cons_self ..))
    have hDs : ∀ C ∈ Ds, I.conc C (e 0) := (holds_onZ (closeR Rb I) Ds d e).1
      (fun a ha => hb a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    rcases hwords w hw with ⟨U, rfl⟩ | hall
    · obtain ⟨m, hm, rfl⟩ := hp
      have hR : I.role R d (e 0) := gen_one hsub hw U rfl d (e 0) hm
      obtain ⟨a, ha, hh⟩ := hI _ hoc d e (by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact (holds_onX I Gs d e).2 hG a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hR
        · exact (holds_onZ I Ds d e).2 hDs a ha)
      exact ⟨a, ha, holdsO_closeR_of hh⟩
    · have hM : I.conc M d := by
        rcases hseed with rfl | hs
        · exact hG M (List.mem_singleton_self _)
        · obtain ⟨a, ha, hh⟩ := hI _ hs d e ((holds_onX I Gs d e).2 hG)
          simp only [List.mem_singleton] at ha; subst ha; exact hh
      obtain ⟨w', U, m, rfl, hp', hU⟩ := path_last (gen_ne_nil hw) hp
      have hMm : I.conc M m := prop_path hI hsub (fun L hL => (hLs L hL).1) w'
        (fun V hV => hall V (by simp [hV])) d m hp' hM
      obtain ⟨L, hL, hUL⟩ := hall U (by simp)
      obtain ⟨a, ha, hh⟩ := hI _ (hLs L hL).2 m (fun _ => e 0) (by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · simp only [onX, List.mem_map, List.mem_singleton] at ha
          obtain ⟨_, rfl, rfl⟩ := ha; exact hMm
        rcases List.mem_cons.1 ha with rfl | ha
        · exact subR_sem hsub hUL hU
        · exact (holds_onZ I Ds m (fun _ => e 0)).2 hDs a ha)
      obtain ⟨C, hC, hCe⟩ := (ex_onZ I Cs m (fun _ => e 0)).1 ⟨a, ha, hh⟩
      obtain ⟨a', ha', hh'⟩ := (ex_onZ (closeR Rb I) Cs d e).2 ⟨C, hC, hCe⟩
      exact ⟨a', ha', hh'⟩
  · -- propagation
    have hM : I.conc M d := hb (.cx M) (by simp [propC])
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role L d (e 0) := hb (.out L (.z 0)) (by simp [propC])
    exact ⟨.cn M (.z 0), by simp [propC],
      prop_path hI hsub hLs w (hlet w hw) d (e 0) hp hM⟩

/-- **One closure for all three marker kinds.** -/
theorem closeAll_model {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmAll Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (hI : Model I O) :
    Model (closeR Rb I) O ∧ RModel (closeR Rb I) Rb ∧ (closeR Rb I).conc = I.conc := by
  have hsub : SubModel I Rb := by
    intro p hp d e he
    obtain ⟨a, ha, hh⟩ := hI _ (hsubO p hp) d (fun _ => e) (by
      simp only [inclC, List.mem_singleton, forall_eq]; exact he)
    simp only [inclC, List.mem_singleton] at ha; subst ha; exact hh
  exact ⟨fun oc hoc => closeAll_clause hI hsub hoc (hadm oc hoc), closeR_rmodel, rfl⟩

end Sem

variable {Rb : RBox Rol}

/-- **Dropping chains and transitivity loses no answer**, with all three
marker kinds in one clause set. -/
theorem entails_all_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmAll Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (A B : Con) :
    Entails O A B ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O → RModel I Rb →
      ∀ d, I.conc A d → I.conc B d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, hr, -⟩ := closeAll_model hadm hsubO hI
    exact h D _ hm hr d hA

theorem unsat_all_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmAll Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (A : Con) :
    Unsat O A ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O → RModel I Rb →
      ∀ d, ¬ I.conc A d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, hr, -⟩ := closeAll_model hadm hsubO hI
    exact h D _ hm hr d hA

theorem consistent_all_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmAll Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) :
    Consistent O ↔ ∃ (D : Type) (I : Interp F Con Rol D), Nonempty D ∧ Model I O ∧ RModel I Rb := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    obtain ⟨hm, hr, -⟩ := closeAll_model hadm hsubO hI
    exact ⟨D, _, hne, hm, hr⟩
  · rintro ⟨D, I, hne, hI, -⟩; exact ⟨D, I, hne, hI⟩

/-! ## Non-vacuity -/

/-- Roles `T R` = `0 1`: `Trans(T)`, `T ⊑ R`. -/
def uRb : RBox (Fin 2) := ⟨[(0, 1)], [(0, 0, 0)]⟩

/-- Concepts `A B C E M P` = `0 … 5`.  `A ⊑ ∀R.B` with its `∀` markers
(`A → M`, `M ∧ T → M(y)`, `M ∧ T → B(y)`), the existential
`∃T.(B ⊓ C) ⊑ E` with its `__trans__` markers (`T ∧ B(y) ∧ C(y) → P`,
`T ∧ P(y) → P`, `P → E`), the inclusion `T ⊑ R`, and `A ⊑ ∃T.C`
(Skolem function `0`). -/
def uO : List (OClause (Fin 2) (Fin 6) (Fin 2)) :=
  [universal [0] [] [1] 1, ⟨[.cx 0], [.cx 4]⟩, propC 4 0, universal [4] [] [1] 0,
    consumer [] [1, 2] [3] 0, ⟨.out 0 (.z 0) :: onZ [1, 2], [.cx 5]⟩,
    ⟨[.out 0 (.z 0), .cn 5 (.z 0)], [.cx 5]⟩, ⟨onX [] ++ [.cx 5], onX [3]⟩,
    inclC 0 1,
    ⟨[.cx 0], [.out 0 (.f 0)]⟩, ⟨[.cx 0], [.cn 2 (.f 0)]⟩]

theorem uRb_words : ∀ R w, Gen uRb R w → (R = 0 → ∀ U ∈ w, U = 0) ∧ (R = 1 → w = [1] ∨ ∀ U ∈ w, U = 0) := by
  intro R w h
  induction h with
  | base R => refine ⟨fun h => by simp [h], fun h => Or.inl (by simp [h])⟩
  | @sub S R w hp _ ih =>
    simp only [uRb, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨fun h => absurd h (by decide), fun _ => Or.inr (ih.1 rfl)⟩
  | @chain r s R w₁ w₂ hp _ _ ih₁ ih₂ =>
    simp only [uRb, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    refine ⟨fun _ U hU => ?_, fun h => absurd h (by decide)⟩
    rcases List.mem_append.1 hU with hU | hU
    · exact ih₁.1 rfl U hU
    · exact ih₂.1 rfl U hU

theorem letW_T : LetW uRb 0 [0] := fun w hw U hU =>
  ⟨0, List.mem_singleton_self _, by rw [(uRb_words 0 w hw).1 rfl U hU]; exact Relation.ReflTransGen.refl⟩

theorem uO_free {oc : OClause (Fin 2) (Fin 6) (Fin 2)} (h : ∀ a ∈ oc.body, roleOf a = none) :
    AdmAll uRb uO oc :=
  Or.inl (Or.inl (fun a ha R hR => by rw [h a ha] at hR; cases hR))

/-- Every clause of `uO` has an admitted shape. -/
theorem uO_adm : ∀ oc ∈ uO, AdmAll uRb uO oc := by
  intro oc hoc
  simp only [uO, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hoc
  have hall0 : ∀ w, Gen uRb 0 w → ∀ U ∈ w, ∃ L ∈ [(0 : Fin 2)], SubR uRb U L := letW_T
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inr (Or.inr (Or.inl ⟨[0], [], [1], 1, [0], 4, rfl, Or.inr (by simp [uO, onX]),
      fun L hL => ?_, fun w hw => ?_⟩))
    · simp only [List.mem_singleton] at hL; subst hL; simp [uO]
    · rcases (uRb_words 1 w hw).2 rfl with h | h
      · exact Or.inl ⟨1, h⟩
      · exact Or.inr (fun U hU => ⟨0, List.mem_singleton_self _, by rw [h U hU]; exact Relation.ReflTransGen.refl⟩)
  · exact uO_free (by simp [roleOf])
  · exact Or.inr (Or.inr (Or.inr ⟨0, [0], 4, rfl, fun L hL => by
      simp only [List.mem_singleton] at hL; subst hL; simp [uO], letW_T⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨[4], [], [1], 0, [0], 4, rfl, Or.inl rfl,
      fun L hL => ?_, fun w hw => Or.inr (hall0 w hw)⟩))
    simp only [List.mem_singleton] at hL; subst hL; simp [uO]
  · exact Or.inr (Or.inl ⟨[], [1, 2], [3], 0, 5, rfl, by simp [uO], by simp [uO],
      Or.inr (by simp [uO]), fun w hw U hU => hall0 w hw U hU⟩)
  · exact Or.inr (Or.inl ⟨[], [1, 2], [5], 0, 5, rfl, by simp [uO], by simp [uO],
      Or.inl rfl, fun w hw U hU => hall0 w hw U hU⟩)
  · exact Or.inr (Or.inl ⟨[], [5], [5], 0, 5, rfl, by simp [uO, onZ], by simp [uO],
      Or.inl rfl, fun w hw U hU => hall0 w hw U hU⟩)
  · exact uO_free (by simp [roleOf, onX])
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨0, 1, by simp [uRb], rfl⟩)))
  · exact uO_free (by simp [roleOf])
  · exact uO_free (by simp [roleOf])

theorem uO_sub : ∀ p ∈ uRb.sub, inclC p.1 p.2 ∈ uO := by
  intro p hp
  simp only [uRb, List.mem_singleton] at hp
  subst hp; simp [uO]

/-- Non-vacuity of `entails_all_iff`: `uO` meets its hypotheses, and `A ⊑ E`
holds in every model of `uO` (so also in every model of `uO` and the RBox). -/
theorem nv_all_entails : Entails uO 0 3 ∧ (Entails uO 0 3 ↔ ∀ (D : Type) (I : Interp (Fin 2) (Fin 6) (Fin 2) D),
    Model I uO → RModel I uRb → ∀ d, I.conc 0 d → I.conc 3 d) := by
  refine ⟨?_, entails_all_iff uO_adm uO_sub 0 3⟩
  intro D I hI d hA
  have step : ∀ oc ∈ uO, ∀ (d : D) (e : ℕ → D),
      (∀ a ∈ oc.body, holdsO I d e a) → ∃ a ∈ oc.head, holdsO I d e a := hI
  set m := I.fn 0 d
  obtain ⟨a1, ha1, h1⟩ := step ⟨[.cx 0], [.out 0 (.f 0)]⟩ (by simp [uO]) d (fun _ => d)
    (by simpa [holdsO] using hA)
  simp only [List.mem_singleton] at ha1; subst ha1
  obtain ⟨a2, ha2, h2⟩ := step ⟨[.cx 0], [.cn 2 (.f 0)]⟩ (by simp [uO]) d (fun _ => d)
    (by simpa [holdsO] using hA)
  simp only [List.mem_singleton] at ha2; subst ha2
  simp only [holdsO, evalO] at h1 h2
  obtain ⟨a3, ha3, h3⟩ := step (inclC 0 1) (by simp [uO]) d (fun _ => m)
    (by simpa [inclC, holdsO, evalO] using h1)
  simp only [inclC, List.mem_singleton] at ha3; subst ha3
  simp only [holdsO, evalO] at h3
  obtain ⟨a4, ha4, h4⟩ := step (universal [0] [] [1] 1) (by simp [uO]) d (fun _ => m) (by
    simp only [universal, onX, onZ, List.map, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · simpa [holdsO] using hA
    · simpa [holdsO, evalO] using h3)
  simp only [universal, onZ, List.map, List.mem_singleton] at ha4; subst ha4
  simp only [holdsO, evalO] at h4
  obtain ⟨a5, ha5, h5⟩ := step (consumer [] [1, 2] [3] 0) (by simp [uO]) d (fun _ => m) (by
    simp only [consumer, onX, onZ, List.map, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    · simpa [holdsO, evalO] using h1
    · simpa [holdsO, evalO] using h4
    · simpa [holdsO, evalO] using h2)
  simp only [consumer, onX, List.map, List.mem_singleton] at ha5; subst ha5
  simpa [holdsO] using h5

end ContextCalculus.CBAlg.FrontRIA
