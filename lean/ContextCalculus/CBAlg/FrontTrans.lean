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

end ContextCalculus.CBAlg.FrontTrans
