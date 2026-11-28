import ContextCalculus.CBAlg.Basic

/-!
# KM's transitivity encodings: the markers are definable (soundness)

`frontend/preprocess.rs` drops the transitivity axioms `T(x,y) ∧ T(y,z) →
T(x,z)` from the clause stream and adds marker clauses instead:

* `transitivity_clauses` (`__trans__T__C`, for an existential consumer
  `Γ(x) ∧ T(x,y) ∧ ⋀C(y) → Δ(x)` over a transitive `T`):
  `T(x,y) ∧ ⋀C(y) → P(x)`, `T(x,y) ∧ P(y) → P(x)`, `Γ(x) ∧ P(x) → Δ(x)`;
* `forall_transitivity_clauses` (for a universal
  `Γ(x) ∧ R(x,y) ∧ ⋀D(y) → ⋁C(y)` and a transitive `T ⊑* R`, every
  `L ⊑* T`): `Γ(x) → M(x)`, `M(x) ∧ L(x,y) ∧ ⋀D(y) → ⋁C(y)`,
  `M(x) ∧ L(x,y) → M(y)`.

Proved here (`trans_marker_sound`, `forall_marker_sound`): in every model of
the source clause in which `T` is transitive (and `L ⊆ T ⊆ R`), the fresh
marker can be interpreted (`P := ∃T.⋀C`, `M := ∀T.(¬⋀D ⊔ ⋁C)`) so that the
marker clauses hold and nothing else changes. Hence the encoded clause set
has no consequence over the source signature that the source ontology with
the transitivity axiom lacks: KM's encoding loses no soundness. The converse
(the encoding loses no answer: a model of the encoded clauses becomes a model
with `T` transitive by taking transitive closures) is not proved here.
-/

namespace ContextCalculus.CBAlg.FrontTrans

open ContextCalculus.CBAlg

variable {F Con Rol : Type} [DecidableEq Con]

section Sem

variable {D : Type}

/-- `I` with the concept `P` reinterpreted as `S`. -/
def upd (I : Interp F Con Rol D) (P : Con) (S : D → Prop) : Interp F Con Rol D :=
  ⟨fun B => if B = P then S else I.conc B, I.role, I.fn⟩

theorem upd_conc_ne (I : Interp F Con Rol D) {P B : Con} (S : D → Prop) (h : B ≠ P) :
    (upd I P S).conc B = I.conc B := by simp [upd, h]

theorem upd_conc_eq (I : Interp F Con Rol D) (P : Con) (S : D → Prop) :
    (upd I P S).conc P = S := by simp [upd]

def Transitive (I : Interp F Con Rol D) (T : Rol) : Prop :=
  ∀ a b c, I.role T a b → I.role T b c → I.role T a c

end Sem

/-! ## The existential consumer -/

/-- The concepts `⋀C(z₀)`. -/
def onZ (Cs : List Con) : List (OA F Con Rol) := Cs.map (fun C => .cn C (.z 0))

def onX (Gs : List Con) : List (OA F Con Rol) := Gs.map .cx

/-- `Γ(x) ∧ T(x,z₀) ∧ ⋀C(z₀) → Δ(x)`. -/
def consumer (Gs Cs Ds : List Con) (T : Rol) : OClause F Con Rol :=
  ⟨onX Gs ++ (.out T (.z 0) :: onZ Cs), onX Ds⟩

/-- The three `__trans__` clauses with marker `P`. -/
def transMarker (Gs Cs Ds : List Con) (T : Rol) (P : Con) : List (OClause F Con Rol) :=
  [⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩, ⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩,
    ⟨onX Gs ++ [.cx P], onX Ds⟩]

section Proofs

variable {D : Type} (I : Interp F Con Rol D)

theorem holds_onX (S : Interp F Con Rol D) (Gs : List Con) (d : D) (e : ℕ → D) :
    (∀ a ∈ (onX Gs : List (OA F Con Rol)), holdsO S d e a) ↔ ∀ G ∈ Gs, S.conc G d := by
  simp [onX, holdsO]

theorem holds_onZ (S : Interp F Con Rol D) (Cs : List Con) (d : D) (e : ℕ → D) :
    (∀ a ∈ (onZ Cs : List (OA F Con Rol)), holdsO S d e a) ↔ ∀ C ∈ Cs, S.conc C (e 0) := by
  simp [onZ, holdsO, evalO]

theorem ex_onX (S : Interp F Con Rol D) (Ds : List Con) (d : D) (e : ℕ → D) :
    (∃ a ∈ (onX Ds : List (OA F Con Rol)), holdsO S d e a) ↔ ∃ G ∈ Ds, S.conc G d := by
  simp [onX, holdsO]

/-- **The `__trans__` marker is definable.** -/
theorem trans_marker_sound {Gs Cs Ds : List Con} {T : Rol} {P : Con}
    (hP : P ∉ Gs ∧ P ∉ Cs ∧ P ∉ Ds) (htr : Transitive I T)
    (hsrc : Model I [consumer Gs Cs Ds T]) :
    let J := upd I P (fun x => ∃ y, I.role T x y ∧ ∀ C ∈ Cs, I.conc C y)
    Model J (transMarker Gs Cs Ds T P) ∧ (∀ B, B ≠ P → J.conc B = I.conc B) ∧
      J.role = I.role ∧ J.fn = I.fn := by
  intro J
  have hne : ∀ B ∈ Gs ++ Cs ++ Ds, J.conc B = I.conc B := fun B hB =>
    upd_conc_ne I _ (fun h => by subst h; simp at hB; tauto)
  have hJP : J.conc P = fun x => ∃ y, I.role T x y ∧ ∀ C ∈ Cs, I.conc C y := upd_conc_eq I _ _
  refine ⟨?_, fun B hB => upd_conc_ne I _ hB, rfl, rfl⟩
  intro oc hoc d e hbody
  simp only [transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl
  · refine ⟨.cx P, List.mem_singleton_self _, ?_⟩
    show J.conc P d
    rw [hJP]
    refine ⟨e 0, hbody _ (List.mem_cons_self ..), fun C hC => ?_⟩
    have := (holds_onZ J Cs d e).1 (fun a ha => hbody a (List.mem_cons_of_mem _ ha)) C hC
    rwa [hne C (by simp [hC])] at this
  · refine ⟨.cx P, List.mem_singleton_self _, ?_⟩
    show J.conc P d
    have h1 : I.role T d (e 0) := hbody _ (List.mem_cons_self ..)
    have h2 : J.conc P (e 0) := hbody _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [hJP] at h2 ⊢
    obtain ⟨y, hy, hC⟩ := h2
    exact ⟨y, htr _ _ _ h1 hy, hC⟩
  · have hG := (holds_onX J Gs d e).1 (fun a ha => hbody a (List.mem_append_left _ ha))
    have hPd : J.conc P d := hbody (.cx P) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hJP] at hPd
    obtain ⟨y, hy, hC⟩ := hPd
    obtain ⟨a, ha, hat⟩ := hsrc _ (List.mem_singleton_self _) d (fun _ => y) (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · have := (holds_onX I Gs d (fun _ => y)).2 (fun G hG' => by
          have := hG G hG'; rwa [hne G (by simp [hG'])] at this)
        exact this a ha
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hy
        · exact (holds_onZ I Cs d (fun _ => y)).2 hC a ha)
    obtain ⟨G, hG', hGd⟩ := (ex_onX I Ds d (fun _ => y)).1 ⟨a, ha, hat⟩
    refine (ex_onX J Ds d e).2 ⟨G, hG', ?_⟩
    rw [hne G (by simp [hG'])]; exact hGd

end Proofs

/-! ## The universal -/

/-- `Γ(x) ∧ R(x,z₀) ∧ ⋀D(z₀) → ⋁C(z₀)`. -/
def universal (Gs Ds Cs : List Con) (R : Rol) : OClause F Con Rol :=
  ⟨onX Gs ++ (.out R (.z 0) :: onZ Ds), onZ Cs⟩

/-- The marker clauses for a transitive `T ⊑* R` and sub-literals `Ls ⊑* T`
(outgoing role names here; KM also emits them for inverse literals). -/
def forallMarker (Gs Ds Cs : List Con) (Ls : List Rol) (M : Con) : List (OClause F Con Rol) :=
  ⟨onX Gs, [.cx M]⟩ ::
    Ls.flatMap (fun L => [⟨.cx M :: .out L (.z 0) :: onZ Ds, onZ Cs⟩,
      ⟨[.cx M, .out L (.z 0)], [.cn M (.z 0)]⟩])

section Proofs2

variable {D : Type} (I : Interp F Con Rol D)

/-- **The `∀`-propagation marker is definable.** -/
theorem forall_marker_sound {Gs Ds Cs : List Con} {R T : Rol} {Ls : List Rol} {M : Con}
    (hM : M ∉ Gs ∧ M ∉ Ds ∧ M ∉ Cs) (htr : Transitive I T)
    (hTR : ∀ a b, I.role T a b → I.role R a b) (hLT : ∀ L ∈ Ls, ∀ a b, I.role L a b → I.role T a b)
    (hsrc : Model I [universal Gs Ds Cs R]) :
    let J := upd I M (fun x => ∀ y, I.role T x y → (∀ C ∈ Ds, I.conc C y) → ∃ C ∈ Cs, I.conc C y)
    Model J (forallMarker Gs Ds Cs Ls M) ∧ (∀ B, B ≠ M → J.conc B = I.conc B) ∧
      J.role = I.role ∧ J.fn = I.fn := by
  intro J
  have hne : ∀ B ∈ Gs ++ Ds ++ Cs, J.conc B = I.conc B := fun B hB =>
    upd_conc_ne I _ (fun h => by subst h; simp at hB; tauto)
  have hJM : J.conc M = fun x => ∀ y, I.role T x y → (∀ C ∈ Ds, I.conc C y) →
      ∃ C ∈ Cs, I.conc C y := upd_conc_eq I _ _
  have hDs : ∀ y e, (∀ a ∈ (onZ Ds : List (OA F Con Rol)), holdsO J y e a) ↔
      ∀ C ∈ Ds, I.conc C (e 0) := by
    intro y e
    rw [holds_onZ]
    constructor
    · intro h C hC; have := h C hC; rwa [hne C (by simp [hC])] at this
    · intro h C hC; rw [hne C (by simp [hC])]; exact h C hC
  have hCs : ∀ y e, (∃ a ∈ (onZ Cs : List (OA F Con Rol)), holdsO J y e a) ↔
      ∃ C ∈ Cs, I.conc C (e 0) := by
    intro y e
    simp only [onZ, List.mem_map]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, h⟩
      refine ⟨C, hC, ?_⟩
      have h' : J.conc C (e 0) := h
      rwa [hne C (by simp [hC])] at h'
    · rintro ⟨C, hC, h⟩
      refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
      show J.conc C (e 0)
      rw [hne C (by simp [hC])]; exact h
  refine ⟨?_, fun B hB => upd_conc_ne I _ hB, rfl, rfl⟩
  intro oc hoc d e hbody
  rcases List.mem_cons.1 hoc with rfl | hoc
  · refine ⟨.cx M, List.mem_singleton_self _, ?_⟩
    show J.conc M d
    rw [hJM]
    intro y hy hD
    have hG := (holds_onX J Gs d e).1 hbody
    obtain ⟨a, ha, hat⟩ := hsrc _ (List.mem_singleton_self _) d (fun _ => y) (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (holds_onX I Gs d (fun _ => y)).2 (fun G hG' => by
          have := hG G hG'; rwa [hne G (by simp [hG'])] at this) a ha
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hTR _ _ hy
        · exact (holds_onZ I Ds d (fun _ => y)).2 hD a ha)
    simp only [universal, onZ, List.mem_map] at ha
    obtain ⟨C, hC, rfl⟩ := ha
    exact ⟨C, hC, hat⟩
  · obtain ⟨L, hL, hoc⟩ := List.mem_flatMap.1 hoc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl
    · have hMd : J.conc M d := hbody (.cx M) (List.mem_cons_self ..)
      have hLd : I.role L d (e 0) := hbody _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hJM] at hMd
      apply (hCs d e).2
      exact hMd (e 0) (hLT L hL _ _ hLd) ((hDs d e).1 (fun a ha =>
        hbody a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))))
    · have hMd : J.conc M d := hbody (.cx M) (List.mem_cons_self ..)
      have hLd : I.role L d (e 0) := hbody _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [hJM] at hMd
      refine ⟨.cn M (.z 0), List.mem_singleton_self _, ?_⟩
      show J.conc M (e 0)
      rw [hJM]
      intro y hy hD
      exact hMd y (htr _ _ _ (hLT L hL _ _ hLd) hy) hD

end Proofs2

/-! ## No answer lost: transitive closure

For a set `𝒯` of role symbols (the transitive roles and their inverse
copies), `closeI` replaces each `T ∈ 𝒯` by its transitive closure.  If every
clause of the encoded set has one of the shapes KM's preprocessing produces
(`Adm`), the closure of any model is again a model, in which every `T ∈ 𝒯`
is transitive and concepts are unchanged (`close_model`).  So the encoded
clause set, without the transitivity axioms, has exactly the consequences
over concept names that it has together with them (`entails_trans_iff`):
dropping the axioms loses no answer.
-/

section Closure

variable {D : Type}

/-- Replace every role of `𝒯` by its transitive closure. -/
def closeI (𝒯 : Rol → Prop) (I : Interp F Con Rol D) : Interp F Con Rol D :=
  ⟨I.conc, fun R d e => (𝒯 R ∧ Relation.TransGen (I.role R) d e) ∨ (¬ 𝒯 R ∧ I.role R d e), I.fn⟩

/-- The role symbol of an atom. -/
def roleOf : OA F Con Rol → Option Rol
  | .out R _ => some R
  | .inn R _ => some R
  | _ => none

/-- The shapes of clauses that stay true under the closure. -/
def AdmC (𝒯 : Rol → Prop) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Prop :=
  -- no body atom over a role of `𝒯`
  (∀ a ∈ oc.body, ∀ R, roleOf a = some R → ¬ 𝒯 R) ∨
  -- an existential consumer, with its `__trans__` marker
  (∃ Gs Cs Ds T P, 𝒯 T ∧ oc = consumer Gs Cs Ds T ∧
    (⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩ : OClause F Con Rol) ∈ O ∧
    (⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩ : OClause F Con Rol) ∈ O ∧
    (oc = ⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩ ∨ (⟨onX Gs ++ [.cx P], onX Ds⟩ : OClause F Con Rol) ∈ O)) ∨
  -- an inclusion or inverse bridge between roles of `𝒯`
  (∃ T S, 𝒯 T ∧ 𝒯 S ∧ (oc = ⟨[.out T (.z 0)], [.out S (.z 0)]⟩ ∨
    oc = ⟨[.out T (.z 0)], [.inn S (.z 0)]⟩)) ∨
  -- a universal over a role of `𝒯`, with its propagation marker
  (∃ Gs Ds Cs L M, 𝒯 L ∧ oc = universal Gs Ds Cs L ∧
    (⟨[.cx M, .out L (.z 0)], [.cn M (.z 0)]⟩ : OClause F Con Rol) ∈ O ∧
    (universal [M] Ds Cs L : OClause F Con Rol) ∈ O ∧
    (Gs = [M] ∨ (⟨onX Gs, [.cx M]⟩ : OClause F Con Rol) ∈ O))

variable {𝒯 : Rol → Prop} {I : Interp F Con Rol D}

theorem role_close_of {R : Rol} {d e : D} (h : I.role R d e) : (closeI 𝒯 I).role R d e := by
  by_cases hR : 𝒯 R
  · exact Or.inl ⟨hR, Relation.TransGen.single h⟩
  · exact Or.inr ⟨hR, h⟩

theorem role_close_in {R : Rol} (hR : 𝒯 R) {d e : D} :
    (closeI 𝒯 I).role R d e ↔ Relation.TransGen (I.role R) d e := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd hR h
  · intro h; exact Or.inl ⟨hR, h⟩

theorem role_close_out {R : Rol} (hR : ¬ 𝒯 R) {d e : D} :
    (closeI 𝒯 I).role R d e ↔ I.role R d e := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h hR
    · exact h
  · intro h; exact Or.inr ⟨hR, h⟩

theorem holdsO_close_of {d : D} {e : ℕ → D} {a : OA F Con Rol} (h : holdsO I d e a) :
    holdsO (closeI 𝒯 I) d e a := by
  cases a with
  | cx B => exact h
  | cn B t => cases t <;> exact h
  | out R t => cases t <;> exact role_close_of h
  | inn R t => cases t <;> exact role_close_of h

theorem holdsO_close_iff {d : D} {e : ℕ → D} {a : OA F Con Rol}
    (h : ∀ R, roleOf a = some R → ¬ 𝒯 R) : holdsO (closeI 𝒯 I) d e a ↔ holdsO I d e a := by
  cases a with
  | cx B => exact Iff.rfl
  | cn B t => cases t <;> exact Iff.rfl
  | out R t => cases t <;> exact role_close_out (h R rfl)
  | inn R t => cases t <;> exact role_close_out (h R rfl)

theorem holds_onX_close (Gs : List Con) (d : D) (e : ℕ → D) :
    (∀ a ∈ (onX Gs : List (OA F Con Rol)), holdsO (closeI 𝒯 I) d e a) ↔ ∀ G ∈ Gs, I.conc G d :=
  holds_onX _ Gs d e

/-- Backward propagation of a `__trans__` marker along the closure. -/
theorem marker_back {T : Rol} {P : Con}
    (h2 : ∀ x y, I.role T x y → I.conc P y → I.conc P x) {x y : D}
    (hxy : Relation.ReflTransGen (I.role T) x y) (hy : I.conc P y) : I.conc P x := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head hxz _ ih => exact h2 _ _ hxz ih

/-- Forward propagation of a `∀` marker along the closure. -/
theorem marker_fwd {L : Rol} {M : Con}
    (h2 : ∀ x y, I.role L x y → I.conc M x → I.conc M y) {x y : D}
    (hxy : Relation.ReflTransGen (I.role L) x y) (hx : I.conc M x) : I.conc M y := by
  induction hxy with
  | refl => exact hx
  | tail _ hyz ih => exact h2 _ _ hyz ih

theorem close_clause {O : List (OClause F Con Rol)} (hI : Model I O) {oc : OClause F Con Rol}
    (hoc : oc ∈ O) (hadm : AdmC 𝒯 O oc) (d : D) (e : ℕ → D)
    (hb : ∀ a ∈ oc.body, holdsO (closeI 𝒯 I) d e a) : ∃ a ∈ oc.head, holdsO (closeI 𝒯 I) d e a := by
  have hJ : (closeI 𝒯 I).conc = I.conc := rfl
  rcases hadm with hfree | ⟨Gs, Cs, Ds, T, P, hT, rfl, h1, h2, h3⟩ | ⟨T, S, hT, hS, rfl | rfl⟩ |
    ⟨Gs, Ds, Cs, L, M, hL, rfl, hprop, hM, hG⟩
  · obtain ⟨a, ha, hh⟩ := hI oc hoc d e (fun a ha => (holdsO_close_iff (hfree a ha)).1 (hb a ha))
    exact ⟨a, ha, holdsO_close_of hh⟩
  · -- existential consumer
    have hP2 : ∀ x y, I.role T x y → I.conc P y → I.conc P x := by
      intro x y hxy hy
      obtain ⟨a, ha, hh⟩ := hI _ h2 x (fun _ => y) (by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rintro a (rfl | rfl)
        · exact hxy
        · exact hy)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hP1 : ∀ x y, I.role T x y → (∀ C ∈ Cs, I.conc C y) → I.conc P x := by
      intro x y hxy hy
      obtain ⟨a, ha, hh⟩ := hI _ h1 x (fun _ => y) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hxy
        · exact (holds_onZ I Cs x (fun _ => y)).2 hy a ha)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hG : ∀ G ∈ Gs, I.conc G d :=
      (holds_onX (closeI 𝒯 I) Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha))
    have hTr : Relation.TransGen (I.role T) d (e 0) :=
      (role_close_in hT).1 (hb (.out T (.z 0)) (List.mem_append_right _ (List.mem_cons_self ..)))
    have hC : ∀ C ∈ Cs, I.conc C (e 0) := (holds_onZ (closeI 𝒯 I) Cs d e).1
      (fun a ha => hb a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    obtain ⟨b, hdb, hbe⟩ := Relation.TransGen.tail'_iff.1 hTr
    have hPd : I.conc P d := marker_back hP2 hdb (hP1 b (e 0) hbe hC)
    rcases h3 with h3 | h3
    · rw [h3]; exact ⟨.cx P, List.mem_singleton_self _, hPd⟩
    · obtain ⟨a, ha, hh⟩ := hI _ h3 d e (by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact (holds_onX I Gs d e).2 hG a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact hPd)
      exact ⟨a, ha, holdsO_close_of hh⟩
  · -- inclusion
    have hinc : ∀ x y, I.role T x y → I.role S x y := by
      intro x y hxy
      obtain ⟨a, ha, hh⟩ := hI _ hoc x (fun _ => y) (by
        simp only [List.mem_singleton, forall_eq]; exact hxy)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hTr : Relation.TransGen (I.role T) d (e 0) :=
      (role_close_in hT).1 (hb _ (List.mem_singleton_self _))
    exact ⟨_, List.mem_singleton_self _, (role_close_in hS).2 (Relation.TransGen.mono hinc hTr)⟩
  · -- inverse bridge
    have hinc : ∀ x y, I.role T x y → I.role S y x := by
      intro x y hxy
      obtain ⟨a, ha, hh⟩ := hI _ hoc x (fun _ => y) (by
        simp only [List.mem_singleton, forall_eq]; exact hxy)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hTr : Relation.TransGen (I.role T) d (e 0) :=
      (role_close_in hT).1 (hb _ (List.mem_singleton_self _))
    have hsw : ∀ x y, Relation.TransGen (I.role T) x y → Relation.TransGen (I.role S) y x := by
      intro x y h
      induction h with
      | single h => exact Relation.TransGen.single (hinc _ _ h)
      | tail _ hbc ih => exact Relation.TransGen.head (hinc _ _ hbc) ih
    exact ⟨_, List.mem_singleton_self _, (role_close_in hS).2 (hsw _ _ hTr)⟩
  · -- universal
    have hMprop : ∀ x y, I.role L x y → I.conc M x → I.conc M y := by
      intro x y hxy hx
      obtain ⟨a, ha, hh⟩ := hI _ hprop x (fun _ => y) (by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rintro a (rfl | rfl)
        · exact hx
        · exact hxy)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hGd : ∀ G ∈ Gs, I.conc G d :=
      (holds_onX (closeI 𝒯 I) Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha))
    have hMd : I.conc M d := by
      rcases hG with rfl | hG
      · exact hGd M (List.mem_singleton_self _)
      · obtain ⟨a, ha, hh⟩ := hI _ hG d e ((holds_onX I Gs d e).2 hGd)
        simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hTr : Relation.TransGen (I.role L) d (e 0) :=
      (role_close_in hL).1 (hb (.out L (.z 0)) (List.mem_append_right _ (List.mem_cons_self ..)))
    have hD : ∀ C ∈ Ds, I.conc C (e 0) := (holds_onZ (closeI 𝒯 I) Ds d e).1
      (fun a ha => hb a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    obtain ⟨b, hdb, hbe⟩ := Relation.TransGen.tail'_iff.1 hTr
    have hMb : I.conc M b := marker_fwd hMprop hdb hMd
    obtain ⟨a, ha, hh⟩ := hI _ hM b (fun _ => e 0) (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · simp only [onX, List.map_cons, List.map_nil, List.mem_singleton] at ha
        subst ha; exact hMb
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hbe
        · exact (holds_onZ I Ds b (fun _ => e 0)).2 hD a ha)
    obtain ⟨C, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨_, ha, hh⟩

/-- **The closure of a model of the encoded clauses is a model** in which
every role of `𝒯` is transitive, with the same concepts. -/
theorem close_model {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmC 𝒯 O oc)
    (hI : Model I O) :
    Model (closeI 𝒯 I) O ∧ (∀ T, 𝒯 T → Transitive (closeI 𝒯 I) T) ∧ (closeI 𝒯 I).conc = I.conc :=
  ⟨fun oc hoc => close_clause hI hoc (hadm oc hoc),
    fun T hT a b c hab hbc => (role_close_in hT).2
      (Relation.TransGen.trans ((role_close_in hT).1 hab) ((role_close_in hT).1 hbc)), rfl⟩

/-- **Dropping the transitivity axioms loses no answer**: over concept
names, the encoded clause set has the same consequences with and without
the transitivity of the roles of `𝒯`. -/
theorem entails_trans_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmC 𝒯 O oc)
    (A B : Con) :
    Entails O A B ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O →
      (∀ T, 𝒯 T → Transitive I T) → ∀ d, I.conc A d → I.conc B d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, htr, -⟩ := close_model (𝒯 := 𝒯) hadm hI
    exact h D _ hm htr d hA

theorem unsat_trans_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmC 𝒯 O oc) (A : Con) :
    Unsat O A ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O →
      (∀ T, 𝒯 T → Transitive I T) → ∀ d, ¬ I.conc A d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, htr, -⟩ := close_model (𝒯 := 𝒯) hadm hI
    exact h D _ hm htr d hA

end Closure

end ContextCalculus.CBAlg.FrontTrans
