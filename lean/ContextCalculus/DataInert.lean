import ContextCalculus.TwoSortedDL

/-!
# Data that never forces a value can be erased (`docs/CB-ALGORITHM-PROOF.md` section 4.60)

115 of the 437 corpus inputs with data properties (section 0) use data only
in positions that never force a data value: no data assertion, no
`∃u.R`, no `≥ n u.R` with `n ≥ 1` at positive polarity, no `∀u.R` or
`≤ n u.R` at negative polarity (data domains, ranges, sub-properties,
functionality and disjointness are of this kind). For such an ontology
(`InertAx`) every data construct can be replaced by its value under empty
data roles (`erase`: `∃` and `≥ n+1` become `⊥`, `∀`, `≤ n` and `≥ 0`
become `⊤`) and the data-property axioms dropped, and the two ontologies
have the same class answers, over real models (`IsReal`) as over any
class of two-sorted interpretations closed under emptying the data roles
(KM's clause models with abstract data nodes are such a class).

* **`eval_erase_mono`**: at positive polarity an inert concept implies its
  erasure, at negative polarity its erasure implies it, in every
  interpretation; so **`models_erase`**: a model of `O` is a model of
  `eraseO O`.
* **`eval_erase_empty`**: with empty data roles a concept and its erasure
  agree; so **`models_of_erase`**: emptying the data roles of a model of
  `eraseO O` gives a model of `O` (same object part, same data labels, so
  real models stay real).
* **`real_subsumption_iff`**, **`real_consistent_iff`**: the class answers
  of `O` and `eraseO O` over real models coincide; `clause_subsumption_iff`,
  `clause_consistent_iff`: the same over all two-sorted interpretations.
* Non-vacuity: `nv_inert` (`A ⊑ ∀u.R`, `∃u.⊤ ⊑ B`, `(∃u.⊤) ⊔ A ⊑ C`: a
  data range, a data domain, a negative `∃u` inside a union), `nv_entails`
  (`A ⊑ C` in every real model, read off the erased ontology),
  `nv_not_inert` (`A ⊑ ∃u.⊤` is not inert, and erasing it would be wrong:
  the erasure makes `A` empty, a real model does not).
-/

namespace ContextCalculus.DataInert

open ContextCalculus.TwoSortedDL

variable {Cls OR DR Ind DN : Type}

/-- The concept never forces a data value at polarity `p` (`true`:
positive). -/
def Inert : Bool → Concept Cls OR DR Ind DN → Prop
  | _, .top => True
  | _, .bot => True
  | _, .atom _ => True
  | _, .nominal _ => True
  | _, .oself _ => True
  | p, .not c => Inert (!p) c
  | p, .and c d => Inert p c ∧ Inert p d
  | p, .or c d => Inert p c ∧ Inert p d
  | p, .oex _ c => Inert p c
  | p, .oall _ c => Inert p c
  | p, .oge _ _ c => Inert p c
  | p, .ole _ _ c => Inert (!p) c
  | p, .dex _ _ => p = false
  | p, .dall _ _ => p = true
  | p, .dge n _ _ => p = false ∨ n = 0
  | p, .dle _ _ _ => p = true

/-- The value of every data construct under empty data roles. -/
def erase : Concept Cls OR DR Ind DN → Concept Cls OR DR Ind DN
  | .top => .top
  | .bot => .bot
  | .atom a => .atom a
  | .nominal i => .nominal i
  | .oself r => .oself r
  | .not c => .not (erase c)
  | .and c d => .and (erase c) (erase d)
  | .or c d => .or (erase c) (erase d)
  | .oex r c => .oex r (erase c)
  | .oall r c => .oall r (erase c)
  | .oge n r c => .oge n r (erase c)
  | .ole n r c => .ole n r (erase c)
  | .dex _ _ => .bot
  | .dall _ _ => .top
  | .dge 0 _ _ => .top
  | .dge (_ + 1) _ _ => .bot
  | .dle _ _ _ => .top

/-- No data assertion; every class axiom inert. -/
def InertAx : Axiom Cls OR DR Ind DN → Prop
  | .sub c d => Inert false c ∧ Inert true d
  | .cassert c _ => Inert true c
  | .dassert _ _ _ => False
  | _ => True

/-- The erased axiom; data-property axioms become `⊤ ⊑ ⊤`. -/
def eraseAx : Axiom Cls OR DR Ind DN → Axiom Cls OR DR Ind DN
  | .sub c d => .sub (erase c) (erase d)
  | .cassert c a => .cassert (erase c) a
  | .dassert _ _ _ => .sub .top .top
  | .dsub _ _ => .sub .top .top
  | .ddisj _ _ => .sub .top .top
  | ax => ax

def eraseO (O : List (Axiom Cls OR DR Ind DN)) : List (Axiom Cls OR DR Ind DN) := O.map eraseAx

section Sem

variable {Obj Dat : Type}

/-- The interpretation with empty data roles. -/
def empty (I : Interp Cls OR DR Ind DN Obj Dat) : Interp Cls OR DR Ind DN Obj Dat :=
  { I with drole := fun _ _ _ => False }

theorem atLeast_succ_exists {α : Type} {n : Nat} {P : α → Prop} (h : AtLeast (n + 1) P) : ∃ y, P y := by
  obtain ⟨f, -, hp⟩ := h
  exact ⟨f 0, hp 0⟩

theorem not_atLeast_succ_false {α : Type} (n : Nat) : ¬ AtLeast (n + 1) (fun _ : α => False) := by
  intro h; obtain ⟨y, hy⟩ := atLeast_succ_exists h; exact hy

/-- **Polarity monotonicity of the erasure.** -/
theorem eval_erase_mono (I : Interp Cls OR DR Ind DN Obj Dat) :
    ∀ (c : Concept Cls OR DR Ind DN) (p : Bool), Inert p c → ∀ x,
      (p = true → eval I c x → eval I (erase c) x) ∧ (p = false → eval I (erase c) x → eval I c x) := by
  intro c
  induction c with
  | top => intro p _ x; simp [eval, erase]
  | bot => intro p _ x; simp [eval, erase]
  | atom a => intro p _ x; simp [eval, erase]
  | nominal i => intro p _ x; simp [eval, erase]
  | oself r => intro p _ x; simp [eval, erase]
  | not c ih =>
    intro p h x
    have ih' := ih (!p) h x
    cases p
    · exact ⟨fun e => absurd e (by decide), fun _ hn hc => hn (ih'.1 rfl hc)⟩
    · exact ⟨fun _ hn hc => hn (ih'.2 rfl hc), fun e => absurd e (by decide)⟩
  | and c d ih1 ih2 =>
    intro p h x
    have h1 := ih1 p h.1 x
    have h2 := ih2 p h.2 x
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or c d ih1 ih2 =>
    intro p h x
    have h1 := ih1 p h.1 x
    have h2 := ih2 p h.2 x
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | oex r c ih =>
    intro p h x
    constructor
    · rintro rfl ⟨y, hr, hy⟩; exact ⟨y, hr, (ih true h y).1 rfl hy⟩
    · rintro rfl ⟨y, hr, hy⟩; exact ⟨y, hr, (ih false h y).2 rfl hy⟩
  | oall r c ih =>
    intro p h x
    constructor
    · rintro rfl hA y hr; exact (ih true h y).1 rfl (hA y hr)
    · rintro rfl hA y hr; exact (ih false h y).2 rfl (hA y hr)
  | oge n r c ih =>
    intro p h x
    constructor
    · rintro rfl hA
      exact AtLeast.mono (fun y hy => ⟨hy.1, (ih true h y).1 rfl hy.2⟩) hA
    · rintro rfl hA
      exact AtLeast.mono (fun y hy => ⟨hy.1, (ih false h y).2 rfl hy.2⟩) hA
  | ole n r c ih =>
    intro p h x
    constructor
    · rintro rfl hA hB
      exact hA (AtLeast.mono (fun y hy => ⟨hy.1, (ih false h y).2 rfl hy.2⟩) hB)
    · rintro rfl hA hB
      exact hA (AtLeast.mono (fun y hy => ⟨hy.1, (ih true h y).1 rfl hy.2⟩) hB)
  | dex u R =>
    intro p h x
    simp only [Inert] at h; subst h
    simp [eval, erase]
  | dall u R =>
    intro p h x
    simp only [Inert] at h; subst h
    simp [eval, erase]
  | dge n u R =>
    intro p h x
    rcases h with rfl | rfl
    · cases n
      · simp only [erase, eval]
        exact ⟨fun h => absurd h (by decide), fun _ _ => AtLeast.zero _⟩
      · simp [eval, erase]
    · simp only [erase]
      constructor
      · intro _ _; trivial
      · intro _ _; exact AtLeast.zero _
  | dle n u R =>
    intro p h x
    simp only [Inert] at h; subst h
    simp [eval, erase]

/-- **With empty data roles a concept and its erasure agree.** -/
theorem eval_erase_empty (I : Interp Cls OR DR Ind DN Obj Dat) :
    ∀ (c : Concept Cls OR DR Ind DN) x, eval (empty I) c x ↔ eval (empty I) (erase c) x := by
  intro c
  induction c with
  | top => intro x; simp [eval, erase]
  | bot => intro x; simp [eval, erase]
  | atom a => intro x; simp [eval, erase]
  | nominal i => intro x; simp [eval, erase]
  | oself r => intro x; simp [eval, erase]
  | not c ih => intro x; simp only [eval, erase]; rw [ih]
  | and c d ih1 ih2 => intro x; simp only [eval, erase]; rw [ih1, ih2]
  | or c d ih1 ih2 => intro x; simp only [eval, erase]; rw [ih1, ih2]
  | oex r c ih => intro x; simp only [eval, erase]; simp only [ih]
  | oall r c ih => intro x; simp only [eval, erase]; simp only [ih]
  | oge n r c ih => intro x; simp only [eval, erase]; simp only [ih]
  | ole n r c ih => intro x; simp only [eval, erase]; simp only [ih]
  | dex u R => intro x; simp [eval, erase, empty]
  | dall u R => intro x; simp [eval, erase, empty]
  | dge n u R =>
    intro x
    cases n with
    | zero => simp only [erase, eval]; exact ⟨fun _ => trivial, fun _ => AtLeast.zero _⟩
    | succ n =>
      simp only [erase, eval]
      constructor
      · intro h; obtain ⟨y, hy, -⟩ := atLeast_succ_exists h; exact hy
      · intro h; exact h.elim
  | dle n u R =>
    intro x
    simp only [erase, eval]
    constructor
    · intro _; trivial
    · intro _ h; obtain ⟨y, hy, -⟩ := atLeast_succ_exists h; exact hy

/-- The erasure does not read data roles. -/
theorem eval_erase_drole (I : Interp Cls OR DR Ind DN Obj Dat) :
    ∀ (c : Concept Cls OR DR Ind DN) x, eval (empty I) (erase c) x ↔ eval I (erase c) x := by
  intro c
  induction c with
  | top => intro x; simp [eval, erase]
  | bot => intro x; simp [eval, erase]
  | atom a => intro x; simp [eval, erase, empty]
  | nominal i => intro x; simp [eval, erase, empty]
  | oself r => intro x; simp [eval, erase, empty]
  | not c ih => intro x; simp only [eval, erase] at *; rw [ih]
  | and c d ih1 ih2 => intro x; simp only [eval, erase] at *; rw [ih1, ih2]
  | or c d ih1 ih2 => intro x; simp only [eval, erase] at *; rw [ih1, ih2]
  | oex r c ih => intro x; simp only [eval, erase] at *; simp only [ih]; rfl
  | oall r c ih => intro x; simp only [eval, erase] at *; simp only [ih]; rfl
  | oge n r c ih => intro x; simp only [eval, erase] at *; simp only [ih]; rfl
  | ole n r c ih => intro x; simp only [eval, erase] at *; simp only [ih]; rfl
  | dex u R => intro x; simp [eval, erase]
  | dall u R => intro x; simp [eval, erase]
  | dge n u R => intro x; cases n <;> simp [eval, erase]
  | dle n u R => intro x; simp [eval, erase]

theorem eval_empty_erase (I : Interp Cls OR DR Ind DN Obj Dat) (c : Concept Cls OR DR Ind DN) (x : Obj) :
    eval (empty I) c x ↔ eval I (erase c) x :=
  (eval_erase_empty I c x).trans (eval_erase_drole I c x)

variable {O : List (Axiom Cls OR DR Ind DN)}

/-- **A model of an inert ontology is a model of its erasure.** -/
theorem models_erase (hO : ∀ ax ∈ O, InertAx ax) {I : Interp Cls OR DR Ind DN Obj Dat}
    (hm : Models I O) : Models I (eraseO O) := by
  intro ax hax
  obtain ⟨ax, h, rfl⟩ := List.mem_map.1 hax
  have hi := hO ax h
  have hs := hm ax h
  cases ax with
  | sub c d =>
    intro x hx
    exact (eval_erase_mono I d true hi.2 x).1 rfl (hs x ((eval_erase_mono I c false hi.1 x).2 rfl hx))
  | cassert c a => exact (eval_erase_mono I c true hi _).1 rfl hs
  | dassert u a v => exact hi.elim
  | dsub u w => intro x hx; exact hx
  | ddisj u w => intro x hx; exact hx
  | oassert r a b => exact hs
  | osub r t => exact hs
  | same a b => exact hs
  | diff a b => exact hs

/-- **Emptying the data roles of a model of the erasure gives a model of
the ontology.** -/
theorem models_of_erase (hO : ∀ ax ∈ O, InertAx ax) {I : Interp Cls OR DR Ind DN Obj Dat}
    (hm : Models I (eraseO O)) : Models (empty I) O := by
  intro ax h
  have hi := hO ax h
  have hs := hm (eraseAx ax) (List.mem_map.2 ⟨ax, h, rfl⟩)
  cases ax with
  | sub c d =>
    intro x hx
    exact (eval_empty_erase I d x).2 (hs x ((eval_empty_erase I c x).1 hx))
  | cassert c a => exact (eval_empty_erase I c _).2 hs
  | dassert u a v => exact hi.elim
  | dsub u w => intro x y h; exact h.elim
  | ddisj u w => intro x y h; exact h.elim
  | oassert r a b => exact hs
  | osub r t => exact hs
  | same a b => exact hs
  | diff a b => exact hs

end Sem

/-! ## Class answers -/

variable {O : List (Axiom Cls OR DR Ind DN)}

/-- **Subsumption between class names over real models.** -/
theorem real_subsumption_iff {Val : Type} (den : DN → Val → Prop) (hO : ∀ ax ∈ O, InertAx ax)
    (A B : Cls) :
    (∀ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Val), I.IsReal den → Models I O →
        ∀ x, I.cls A x → I.cls B x) ↔
      (∀ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Val), I.IsReal den → Models I (eraseO O) →
        ∀ x, I.cls A x → I.cls B x) := by
  constructor
  · intro h Obj I hr hm x hx
    exact h Obj (empty I) hr (models_of_erase hO hm) x hx
  · intro h Obj I hr hm x hx
    exact h Obj I hr (models_erase hO hm) x hx

/-- **Consistency over real models.** -/
theorem real_consistent_iff {Val : Type} (den : DN → Val → Prop) (hO : ∀ ax ∈ O, InertAx ax) :
    (∃ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Val), Nonempty Obj ∧ I.IsReal den ∧ Models I O) ↔
      (∃ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Val), Nonempty Obj ∧ I.IsReal den ∧
        Models I (eraseO O)) := by
  constructor
  · rintro ⟨Obj, I, hn, hr, hm⟩; exact ⟨Obj, I, hn, hr, models_erase hO hm⟩
  · rintro ⟨Obj, I, hn, hr, hm⟩; exact ⟨Obj, empty I, hn, hr, models_of_erase hO hm⟩

/-- **Subsumption between class names over all two-sorted interpretations**
(KM's clause models with abstract data nodes among them). -/
theorem clause_subsumption_iff {Dat : Type} (hO : ∀ ax ∈ O, InertAx ax) (A B : Cls) :
    (∀ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Dat), Models I O → ∀ x, I.cls A x → I.cls B x) ↔
      (∀ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Dat), Models I (eraseO O) →
        ∀ x, I.cls A x → I.cls B x) := by
  constructor
  · intro h Obj I hm x hx; exact h Obj (empty I) (models_of_erase hO hm) x hx
  · intro h Obj I hm x hx; exact h Obj I (models_erase hO hm) x hx

theorem clause_consistent_iff {Dat : Type} (hO : ∀ ax ∈ O, InertAx ax) :
    (∃ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Dat), Nonempty Obj ∧ Models I O) ↔
      (∃ (Obj : Type) (I : Interp Cls OR DR Ind DN Obj Dat), Nonempty Obj ∧ Models I (eraseO O)) := by
  constructor
  · rintro ⟨Obj, I, hn, hm⟩; exact ⟨Obj, I, hn, models_erase hO hm⟩
  · rintro ⟨Obj, I, hn, hm⟩; exact ⟨Obj, empty I, hn, models_of_erase hO hm⟩

/-! ## Non-vacuity -/

namespace NV

/-- Class names `0 = A`, `1 = B`, `2 = C`, one object role, one data role,
one data concept `R`: `A ⊑ ∀u.R`, `∃u.⊤ ⊑ B`, `(∃u.⊤) ⊔ A ⊑ C`. -/
abbrev C3 := Fin 3

def O1 : List (Axiom C3 Unit Unit Unit Unit) :=
  [.sub (.atom 0) (.dall () (.name ())), .sub (.dex () .top) (.atom 1),
    .sub (.or (.dex () .top) (.atom 0)) (.atom 2)]

theorem nv_inert : ∀ ax ∈ O1, InertAx ax := by
  intro ax h
  simp only [O1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [InertAx, Inert]

/-- `A ⊑ C` holds in every real model, and it is read off the erased
ontology (where it is the axiom `⊥ ⊔ A ⊑ C`). -/
theorem nv_entails {Val : Type} (den : Unit → Val → Prop) :
    ∀ (Obj : Type) (I : Interp C3 Unit Unit Unit Unit Obj Val), I.IsReal den → Models I O1 →
      ∀ x, I.cls 0 x → I.cls 2 x := by
  refine (real_subsumption_iff den nv_inert 0 2).2 ?_
  intro Obj I _ hm x hx
  have := hm _ (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)), rfl⟩) x
  simp only [erase, eval] at this
  exact this (Or.inr hx)

/-- `A ⊑ ∃u.⊤` is not inert, and erasing it would be wrong: it would make
`A` empty, while a real model with a data value has `A` nonempty. -/
theorem nv_not_inert :
    ¬ InertAx (.sub (.atom 0) (.dex () .top) : Axiom C3 Unit Unit Unit Unit) ∧
      (∃ (I : Interp C3 Unit Unit Unit Unit Unit Unit),
        Models I [.sub (.atom 0) (.dex () .top)] ∧ I.cls 0 ()) ∧
      ∀ (Obj : Type) (I : Interp C3 Unit Unit Unit Unit Obj Unit),
        Models I (eraseO [.sub (.atom 0) (.dex () .top)]) → ∀ x, ¬ I.cls 0 x := by
  refine ⟨by simp [InertAx, Inert], ⟨⟨fun _ _ => True, fun _ _ _ => False, fun _ _ _ => True,
    fun _ => (), fun _ _ => True⟩, ?_, trivial⟩, ?_⟩
  · intro ax h
    simp only [List.mem_singleton] at h; subst h
    intro x _; exact ⟨(), trivial, trivial⟩
  · intro Obj I hm x hx
    have := hm _ (List.mem_singleton_self _) x
    simp only [erase, eval] at this
    exact this hx

end NV

end ContextCalculus.DataInert
