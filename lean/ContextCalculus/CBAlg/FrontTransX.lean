import ContextCalculus.CBAlg.FrontTrans

/-!
# The transitive closure of a clause model, for KM's actual clause lists

`FrontTrans.close_model` takes clauses in one fixed atom order and the four
shapes of `AdmC`.  KM's clause lists put the atoms in another order (`C(z₀) ∧
T(x,z₀)` for `T(x,z₀) ∧ C(z₀)`) and also hold domain and range clauses of
transitive roles (`T(x,z₀) → A(x)`, `T(x,z₀) → A(z₀)`).  `AdmX` admits a
clause when it is a permutation of an `AdmC` clause over permutations of
clauses of the list, or a first-step clause (body `Γ(x) ∧ T(x,z₀)`, head over
`x`: true on the first edge of a `T`-path) or a last-step clause (body
`T(x,z₀) ∧ ⋀C(z₀)`, head over `z₀`: true on its last edge).
`close_modelX`: the closure of a model is a model in which every role of
`𝒯` is transitive.  `admB` decides `AdmX` (`admB_sound`) for the shapes KM
emits; untrusted candidates are recomputed, every claim checked.
-/

namespace ContextCalculus.CBAlg.FrontTrans

open ContextCalculus.CBAlg

variable {F Con Rol : Type} [DecidableEq Con]

/-- Same body and head up to order. -/
def PermC (a b : OClause F Con Rol) : Prop := a.body.Perm b.body ∧ a.head.Perm b.head

/-- A clause of `O` up to order. -/
def MemP (O : List (OClause F Con Rol)) (c : OClause F Con Rol) : Prop := ∃ c₀ ∈ O, PermC c₀ c

section Sem

variable {D : Type}

theorem sat_perm (I : Interp F Con Rol D) {a b : OClause F Con Rol} (h : PermC a b) (d : D) (e : ℕ → D)
    (ha : (∀ x ∈ a.body, holdsO I d e x) → ∃ x ∈ a.head, holdsO I d e x) :
    (∀ x ∈ b.body, holdsO I d e x) → ∃ x ∈ b.head, holdsO I d e x := by
  intro hb
  obtain ⟨x, hx, hxt⟩ := ha (fun x hx => hb x (h.1.mem_iff.1 hx))
  exact ⟨x, h.2.mem_iff.1 hx, hxt⟩

theorem model_memP {I : Interp F Con Rol D} {O : List (OClause F Con Rol)} (hI : Model I O)
    {c : OClause F Con Rol} (h : MemP O c) : Model I [c] := by
  obtain ⟨c₀, hc₀, hp⟩ := h
  intro oc hoc d e
  rw [List.mem_singleton] at hoc
  subst hoc
  exact sat_perm I hp d e (hI c₀ hc₀ d e)

end Sem

/-- Admissible clauses, up to atom order. -/
def AdmX (𝒯 : Rol → Prop) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Prop :=
  (∃ (O' : List (OClause F Con Rol)) (oc' : OClause F Con Rol), (∀ c ∈ O', MemP O c) ∧ oc' ∈ O' ∧
    PermC oc' oc ∧ AdmC 𝒯 O' oc') ∨
  (∃ Gs T, 𝒯 T ∧ oc.body.Perm (onX Gs ++ [.out T (.z 0)]) ∧ ∀ a ∈ oc.head, ∃ B, a = .cx B) ∨
  (∃ Cs T, 𝒯 T ∧ oc.body.Perm (.out T (.z 0) :: onZ Cs) ∧ ∀ a ∈ oc.head, ∃ B, a = .cn B (.z 0))

section Closure

variable {D : Type} {𝒯 : Rol → Prop} {I : Interp F Con Rol D}

theorem close_clauseX {O : List (OClause F Con Rol)} (hI : Model I O) {oc : OClause F Con Rol}
    (hoc : oc ∈ O) (hadm : AdmX 𝒯 O oc) (d : D) (e : ℕ → D)
    (hb : ∀ a ∈ oc.body, holdsO (closeI 𝒯 I) d e a) : ∃ a ∈ oc.head, holdsO (closeI 𝒯 I) d e a := by
  rcases hadm with ⟨O', oc', hO', hoc', hp, hA⟩ | ⟨Gs, T, hT, hbp, hh⟩ | ⟨Cs, T, hT, hbp, hh⟩
  · have hI' : Model I O' := by
      intro c hc
      exact model_memP hI (hO' c hc) c (List.mem_singleton_self _)
    exact sat_perm (closeI 𝒯 I) hp d e (close_clause hI' hoc' hA d e) hb
  · -- first step of a `T`-path
    have hmem : ∀ a, a ∈ oc.body ↔ a ∈ onX Gs ++ [.out T (.z 0)] := fun a => hbp.mem_iff
    have hTr : Relation.TransGen (I.role T) d (e 0) :=
      (role_close_in hT).1 (hb (.out T (.z 0)) ((hmem _).2 (by simp)))
    obtain ⟨b, hdb, -⟩ := Relation.TransGen.head'_iff.1 hTr
    obtain ⟨a, ha, hat⟩ := hI oc hoc d (fun _ => b) (by
      intro a ha
      rcases List.mem_append.1 ((hmem a).1 ha) with h1 | h1
      · obtain ⟨G, -, rfl⟩ := List.mem_map.1 h1
        exact hb _ ha
      · rw [List.mem_singleton] at h1; subst h1; exact hdb)
    obtain ⟨B, rfl⟩ := hh a ha
    exact ⟨_, ha, hat⟩
  · -- last step of a `T`-path
    have hmem : ∀ a, a ∈ oc.body ↔ a ∈ .out T (.z 0) :: onZ Cs := fun a => hbp.mem_iff
    have hTr : Relation.TransGen (I.role T) d (e 0) :=
      (role_close_in hT).1 (hb (.out T (.z 0)) ((hmem _).2 (by simp)))
    obtain ⟨b, -, hbe⟩ := Relation.TransGen.tail'_iff.1 hTr
    obtain ⟨a, ha, hat⟩ := hI oc hoc b e (by
      intro a ha
      rcases List.mem_cons.1 ((hmem a).1 ha) with h1 | h1
      · subst h1; exact hbe
      · obtain ⟨C, -, rfl⟩ := List.mem_map.1 h1
        exact hb _ ha)
    obtain ⟨B, rfl⟩ := hh a ha
    exact ⟨_, ha, hat⟩

/-- **The closure of a model of KM's clause list is a model** in which every
role of `𝒯` is transitive, with the same concepts. -/
theorem close_modelX {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmX 𝒯 O oc)
    (hI : Model I O) :
    Model (closeI 𝒯 I) O ∧ (∀ T, 𝒯 T → Transitive (closeI 𝒯 I) T) ∧ (closeI 𝒯 I).conc = I.conc :=
  ⟨fun oc hoc => close_clauseX hI hoc (hadm oc hoc),
    fun T hT a b c hab hbc => (role_close_in hT).2
      (Relation.TransGen.trans ((role_close_in hT).1 hab) ((role_close_in hT).1 hbc)), rfl⟩

end Closure

/-! ## The decision -/

section Dec

variable [DecidableEq F] [DecidableEq Rol]

def permB (a b : OClause F Con Rol) : Bool := a.body.isPerm b.body && a.head.isPerm b.head

theorem permB_sound {a b : OClause F Con Rol} (h : permB a b = true) : PermC a b := by
  simp only [permB, Bool.and_eq_true, List.isPerm_iff] at h
  exact h

def memPB (O : List (OClause F Con Rol)) (c : OClause F Con Rol) : Bool := O.any (fun c₀ => permB c₀ c)

theorem memPB_sound {O : List (OClause F Con Rol)} {c : OClause F Con Rol} (h : memPB O c = true) :
    MemP O c := by
  obtain ⟨c₀, hc, hp⟩ := List.any_eq_true.1 h
  exact ⟨c₀, hc, permB_sound hp⟩

def cxC : OA F Con Rol → Option Con
  | .cx B => some B
  | _ => none

def cnZ0 : OA F Con Rol → Option Con
  | .cn B (.z 0) => some B
  | _ => none

def isCx (a : OA F Con Rol) : Bool := (cxC a).isSome
def isCnZ0 (a : OA F Con Rol) : Bool := (cnZ0 a).isSome

/-- The transitive role of a body atom `T(x,z₀)`. -/
def outZ0 (Ts : List Rol) : OA F Con Rol → Option Rol
  | .out T (.z 0) => if T ∈ Ts then some T else none
  | _ => none

def roleNotIn (Ts : List Rol) (a : OA F Con Rol) : Bool :=
  match roleOf a with
  | some R => !(Ts.contains R)
  | none => true

def marker1 (Cs : List Con) (T : Rol) (P : Con) : OClause F Con Rol := ⟨.out T (.z 0) :: onZ Cs, [.cx P]⟩
def marker2 (T : Rol) (P : Con) : OClause F Con Rol := ⟨[.out T (.z 0), .cn P (.z 0)], [.cx P]⟩
def marker3 (Gs Ds : List Con) (P : Con) : OClause F Con Rol := ⟨onX Gs ++ [.cx P], onX Ds⟩

/-- A consumer `Γ(x) ∧ T(x,z₀) ∧ ⋀C(z₀) → Δ(x)` with its marker `P`. -/
def consB (O : List (OClause F Con Rol)) (Gs Cs Ds : List Con) (T : Rol) (P : Con) : Bool :=
  memPB O (marker1 Cs T P) && memPB O (marker2 T P) &&
    ((Gs.isEmpty && Ds == [P]) || memPB O (marker3 Gs Ds P))

/-- Decide `AdmX` for one clause. -/
def admB (Ts : List Rol) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Bool :=
  oc.body.all (roleNotIn Ts) ||
  (match oc.body, oc.head with
    | [.out T (.z 0)], [.out S (.z 0)] => Ts.contains T && Ts.contains S
    | [.out T (.z 0)], [.inn S (.z 0)] => Ts.contains T && Ts.contains S
    | _, _ => false) ||
  match oc.body.findSome? (outZ0 Ts) with
  | none => false
  | some T =>
    let rest := oc.body.erase (.out T (.z 0))
    let Gs := rest.filterMap cxC
    let Cs := rest.filterMap cnZ0
    let Ds := oc.head.filterMap cxC
    -- first step
    (Ts.contains T && oc.body.isPerm (onX Gs ++ [.out T (.z 0)]) && oc.head.all isCx) ||
    -- last step
    (Ts.contains T && oc.body.isPerm (.out T (.z 0) :: onZ Cs) && oc.head.all isCnZ0) ||
    -- consumer with a marker found in `O`
    (Ts.contains T && oc.body.isPerm (onX Gs ++ (.out T (.z 0) :: onZ Cs)) &&
      oc.head.isPerm (onX Ds) &&
      O.any (fun c => match c.head with
        | [.cx P] => permB c (marker1 Cs T P) && consB O Gs Cs Ds T P
        | _ => false))

theorem isCx_spec {a : OA F Con Rol} (h : isCx a = true) : ∃ B, a = .cx B := by
  cases a <;> simp_all [isCx, cxC]

theorem isCnZ0_spec {a : OA F Con Rol} (h : isCnZ0 a = true) : ∃ B, a = .cn B (.z 0) := by
  rcases a with _ | ⟨B, t⟩ | _ | _ <;> simp [isCnZ0, cnZ0] at h
  rcases t with j | j
  · rcases j with _ | j
    · exact ⟨B, rfl⟩
    · simp [cnZ0] at h
  · simp [cnZ0] at h

theorem oc_eta (oc : OClause F Con Rol) : oc = ⟨oc.body, oc.head⟩ := by cases oc; rfl

theorem admB_sound {Ts : List Rol} {O : List (OClause F Con Rol)} {oc : OClause F Con Rol}
    (hoc : oc ∈ O) (h : admB Ts O oc = true) : AdmX (· ∈ Ts) O oc := by
  have self : MemP O oc := ⟨oc, hoc, List.Perm.refl _, List.Perm.refl _⟩
  have selfO : ∀ c ∈ [oc], MemP O c := by
    intro c hc; rw [List.mem_singleton] at hc; subst hc; exact self
  have pself : PermC oc oc := ⟨List.Perm.refl _, List.Perm.refl _⟩
  unfold admB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hfree | hbr) | hrest
  · -- no body atom over a role of `Ts`
    refine Or.inl ⟨[oc], oc, selfO, List.mem_singleton_self _, pself, Or.inl ?_⟩
    intro a ha R hR hT
    have := List.all_eq_true.1 hfree a ha
    simp only [roleNotIn, hR, List.contains_iff_mem, Bool.not_eq_true'] at this
    simp_all
  · -- a role inclusion or inverse bridge between roles of `Ts`
    refine Or.inl ⟨[oc], oc, selfO, List.mem_singleton_self _, pself, Or.inr (Or.inr (Or.inl ?_))⟩
    split at hbr
    · rename_i T S hb hh
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbr
      exact ⟨T, S, hbr.1, hbr.2, Or.inl (by rw [oc_eta oc, hb, hh])⟩
    · rename_i T S hb hh
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbr
      exact ⟨T, S, hbr.1, hbr.2, Or.inr (by rw [oc_eta oc, hb, hh])⟩
    · exact absurd hbr (by simp)
  · split at hrest
    · exact absurd hrest (by simp)
    rename_i T _
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.isPerm_iff,
      List.all_eq_true, List.any_eq_true] at hrest
    rcases hrest with (⟨⟨hT, hp⟩, hh⟩ | ⟨⟨hT, hp⟩, hh⟩) | ⟨⟨⟨hT, hp⟩, hhp⟩, c, -, hc⟩
    · exact Or.inr (Or.inl ⟨_, T, hT, hp, fun a ha => isCx_spec (hh a ha)⟩)
    · exact Or.inr (Or.inr ⟨_, T, hT, hp, fun a ha => isCnZ0_spec (hh a ha)⟩)
    · -- a consumer with its marker
      generalize List.filterMap cxC (oc.body.erase (.out T (.z 0))) = Gs at hp hc
      generalize List.filterMap cnZ0 (oc.body.erase (.out T (.z 0))) = Cs at hp hc
      generalize List.filterMap cxC oc.head = Ds at hhp hc
      split at hc
      · rename_i P hcP
        simp only [consB, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
        obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hc
        have m1 := memPB_sound h1
        have m2 := memPB_sound h2
        rcases h3 with ⟨hG, hD⟩ | h3
        · refine Or.inl ⟨[marker1 Cs T P, marker2 T P], marker1 Cs T P, ?_, List.mem_cons_self .., ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact m1
            · exact m2
          · refine ⟨?_, ?_⟩
            · rw [hG] at hp; exact hp.symm
            · rw [hD] at hhp; exact hhp.symm
          · exact Or.inr (Or.inl ⟨[], Cs, [P], T, P, hT, rfl, List.mem_cons_self .., by simp [marker2], Or.inl rfl⟩)
        · have m3 := memPB_sound h3
          refine Or.inl ⟨[consumer Gs Cs Ds T, marker1 Cs T P, marker2 T P, marker3 Gs Ds P],
            consumer Gs Cs Ds T, ?_, List.mem_cons_self .., ⟨hp.symm, hhp.symm⟩, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact ⟨oc, hoc, hp, hhp⟩
            · exact m1
            · exact m2
            · exact m3
          · exact Or.inr (Or.inl ⟨Gs, Cs, Ds, T, P, hT, rfl, by simp [marker1], by simp [marker2],
              Or.inr (by simp [marker3])⟩)
      · exact absurd hc (by simp)

/-- Admissibility over a list of candidates is admissibility over any list
that holds them. -/
theorem admX_mono {𝒯 : Rol → Prop} {L O : List (OClause F Con Rol)} {oc : OClause F Con Rol}
    (hL : ∀ c ∈ L, c ∈ O) (h : AdmX 𝒯 L oc) : AdmX 𝒯 O oc := by
  rcases h with ⟨O', oc', hO', hoc', hp, hA⟩ | h2 | h3
  · refine Or.inl ⟨O', oc', fun c hc => ?_, hoc', hp, hA⟩
    obtain ⟨c₀, hc₀, hpc⟩ := hO' c hc
    exact ⟨c₀, hL c₀ hc₀, hpc⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

end Dec

end ContextCalculus.CBAlg.FrontTrans
