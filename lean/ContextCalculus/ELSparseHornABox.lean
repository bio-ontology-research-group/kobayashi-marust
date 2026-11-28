import ContextCalculus.ELSparseHorn

/-!
# ABox typing in the sparse-Horn reader (the C5 fix, `flat_nf1.rs`)

After its class-level rounds `classify_sparse_horn_reader` checks the ABox:
every individual's asserted classes are closed under the saturated graph,
the conjunctive rules with a head and the mixed rules without existential
operands; if a headless rule (disjointness, `⊑ ⊥`) fires on the closure the
reader declines, otherwise it publishes `consistent: true` with the
class-level taxonomy. Before the C5 fix the closure ignored conjunctive rules
(`i : A`, `i : B`, `A ⊓ B ⊑ C`, `C ⊓ A ⊑ ⊥` was answered consistent).

The reader admits an ABox only where the closure is enough: class
assertions only without mixed rules with existential operands, and
existential assertions `i : ∃r.F` only without existential-left rules and
without such mixed rules. Existential-left rules are already reflected in the
saturated graph: an individual's role successors come from existential edges
of its classes, and at the fixpoint every such class has the edge to the
rule's head.

`sparseHornABox_consistent`: whenever this reader answers, the rule set with
the ABox has a model. `sparseHornABox_exact`: its published rows are exactly
the subsumptions entailed by the rule set with the ABox.
-/

namespace ContextCalculus.ELSparseHorn

open ContextCalculus
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELFlatDirect (reached mem_reached_iff flatReach_iff)

/-- Class assertions `(individual, class)` and existential assertions
`(individual, role, filler)`. -/
structure ABox where
  cls : List (Nat × Nat)
  exs : List (Nat × Nat × Nat)

/-- A model of the rule set and the ABox, with individuals named by `ind`. -/
structure SatA {D : Type} (sh : SH) (ab : ABox) (M : Model D) (ind : Nat → D) : Prop where
  tbox : Sat sh M
  cls : ∀ a ∈ ab.cls, M.c a.2 (ind a.1)
  exs : ∀ a ∈ ab.exs, ∃ y, M.r a.2.1 (ind a.1) y ∧ M.c a.2.2 y

def EntailsA (sh : SH) (ab : ABox) (a b : Nat) : Prop :=
  ∀ (D : Type) (M : Model D) (ind : Nat → D), SatA sh ab M ind → ∀ x, M.c a x → M.c b x

/-! ## The reader's typing loop -/

/-- Classes one closure step adds to the type `T`. -/
def tyAdds (sh : SH) (G : List (Nat × Nat)) (T : List Nat) : List Nat :=
  ((G.filter fun e => decide (e.1 ∈ T)).map (·.2)) ++
  (sh.horn.filterMap fun h => match h.2 with
    | some hd => if h.1.all (fun b => decide (b ∈ T)) then some hd else none
    | none => none) ++
  ((sh.mixed.filter fun m => m.2.1.isEmpty && m.1.all (fun n => decide (n ∈ T))).map (·.2.2))

/-- Close a type (Rust's stack loop; the fuel only bounds the Lean model). -/
def tyLoop (sh : SH) (G : List (Nat × Nat)) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | n + 1, T =>
      let new := (tyAdds sh G T).filter fun a => decide (a ∉ T)
      if new.isEmpty then some T else tyLoop sh G n (new ++ T)

/-- A headless rule fires on the type. -/
def tyClash (sh : SH) (T : List Nat) : Bool :=
  sh.horn.any fun h => h.2.isNone && h.1.all fun b => decide (b ∈ T)

def asserted (ab : ABox) (i : Nat) : List Nat := (ab.cls.filter fun a => decide (a.1 = i)).map (·.2)

def typeOK (sh : SH) (G : List (Nat × Nat)) (ab : ABox) (i : Nat) : Bool :=
  match tyLoop sh G (sh.V.length + (asserted ab i).length + 1) (asserted ab i) with
  | some T => !tyClash sh T
  | none => false

/-- The ABox shapes the reader admits (the C5 and C7 declines). -/
def aboxAdmitted (sh : SH) (ab : ABox) : Bool :=
  (ab.exs.isEmpty || (sh.exr.isEmpty && sh.mixed.all fun m => m.2.1.isEmpty)) &&
    (ab.cls.isEmpty || sh.mixed.all fun m => m.2.1.isEmpty)

/-- The reader with an ABox: the class-level rounds, then the typing check. -/
def sparseHornABox (sh : SH) (ab : ABox) : Option (Nat → List Nat) :=
  match loop sh (sh.V.length * sh.V.length + 1) sh.E with
  | none => none
  | some G =>
      if aboxAdmitted sh ab && (ab.cls.map (·.1)).all (typeOK sh G ab) then some (reached G)
      else none

/-! ## The closed types -/

theorem tyLoop_spec {sh : SH} {G : List (Nat × Nat)} :
    ∀ (n : Nat) {T0 T : List Nat}, tyLoop sh G n T0 = some T →
      (∀ a ∈ T0, a ∈ T) ∧ ∀ a ∈ tyAdds sh G T, a ∈ T
  | 0, _, _, h => by simp [tyLoop] at h
  | n + 1, T0, T, h => by
      unfold tyLoop at h
      dsimp only at h
      split at h
      · rename_i hnew
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨fun a ha => ha, fun a ha => ?_⟩
        refine Classical.byContradiction fun hn => ?_
        have : a ∈ (tyAdds sh G T0).filter fun a => decide (a ∉ T0) :=
          List.mem_filter.mpr ⟨ha, by simpa using hn⟩
        rw [List.isEmpty_iff.mp hnew] at this
        cases this
      · obtain ⟨h1, h2⟩ := tyLoop_spec n h
        exact ⟨fun a ha => h1 a (List.mem_append_right _ ha), h2⟩

/-- A type closed under the saturated graph, the conjunctive rules with a
head and the mixed rules without existential operands. -/
structure TyClosed (sh : SH) (G : List (Nat × Nat)) (T : Nat → Prop) : Prop where
  edge : ∀ e ∈ G, T e.1 → T e.2
  horn : ∀ h ∈ sh.horn, ∀ hd, h.2 = some hd → (∀ b ∈ h.1, T b) → T hd
  mixed : ∀ m ∈ sh.mixed, m.2.1 = [] → (∀ n ∈ m.1, T n) → T m.2.2

theorem tyClosed_of_adds {sh : SH} {G : List (Nat × Nat)} {T : List Nat}
    (h : ∀ a ∈ tyAdds sh G T, a ∈ T) : TyClosed sh G (· ∈ T) where
  edge e he h1 := h _ (by
    simp only [tyAdds, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨e, ⟨he, h1⟩, rfl⟩))
  horn hr hh hd hsome hb := h _ (by
    simp only [tyAdds, List.mem_append, List.mem_filterMap]
    refine Or.inl (Or.inr ⟨hr, hh, ?_⟩)
    rw [hsome]
    simp only [List.all_eq_true, decide_eq_true_eq]
    rw [if_pos hb])
  mixed m hm hex hn := h _ (by
    simp only [tyAdds, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
      List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨m, ⟨hm, hex, hn⟩, rfl⟩)

theorem TyClosed.reach {sh : SH} {G : List (Nat × Nat)} {T : Nat → Prop} (hT : TyClosed sh G T)
    {x a : Nat} (h : FlatReach G x a) (hx : T x) : T a := by
  induction h with
  | refl => exact hx
  | step _ he ih => exact hT.edge _ he ih

/-! ## The model with individuals -/

section Individuals

variable (sh : SH) (G : List (Nat × Nat)) (ab : ABox) (T : Nat → Nat → Prop)

/-- Role edges out of individual `i`: those of its classes, and its
existential assertions (continued along a transitive role). -/
def indR (ρ i y : Nat) : Prop :=
  (∃ s, T i s ∧ (canon sh G).r ρ s y) ∨
    ∃ f, (i, ρ, f) ∈ ab.exs ∧ (y = f ∨ (ρ ∈ sh.trans ∧ (canon sh G).r ρ f y))

/-- Classes as in the canonical model, plus one element per individual with
its closed type. -/
def aboxModel : Model (Nat ⊕ Nat) where
  c a := fun
    | .inl x => FlatReach G x a
    | .inr i => T i a
  r ρ := fun
    | .inl x, .inl y => (canon sh G).r ρ x y
    | .inr i, .inl y => indR sh G ab T ρ i y
    | _, .inr _ => False

variable {sh G ab T}

theorem aboxModel_sat (hwf : WF sh) (hin : InV sh.V G) (hE : ∀ e ∈ sh.E, e ∈ G)
    (hadd : additions sh G = []) (hcl : clash sh G = false)
    (hT : ∀ i, TyClosed sh G (T i))
    (hTcl : ∀ i, ∀ h ∈ sh.horn, h.2 = none → ¬ ∀ b ∈ h.1, T i b)
    (hexs : ab.exs ≠ [] → sh.exr = [])
    (hmix : (∃ m ∈ sh.mixed, m.2.1 ≠ []) → ab.exs = [] ∧ ∀ i a, ¬ T i a) :
    Sat sh (aboxModel sh G ab T) := by
  have hc := canon_sat hwf hin hE hadd hcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he x hx
    cases x with
    | inl x => exact hc.edge e he x hx
    | inr i => exact (hT i).edge e (hE e he) hx
  · intro e he x hx
    cases x with
    | inl x =>
        obtain ⟨y, hr, hy⟩ := hc.ex e he x hx
        exact ⟨.inl y, hr, hy⟩
    | inr i =>
        refine ⟨.inl e.2.2, Or.inl ⟨e.1, hx, ?_⟩, FlatReach.refl _⟩
        simp only [canon]
        split
        · exact .single ⟨e.1, he, .refl _⟩
        · exact ⟨e.1, he, .refl _⟩
  · intro h hh x hb
    cases x with
    | inl x => exact hc.horn h hh x hb
    | inr i =>
        obtain ⟨body, hd⟩ := h
        cases hd with
        | none => exact hTcl i _ hh rfl hb
        | some hd => exact (hT i).horn _ hh hd rfl hb
  · intro e he x y hr hy
    cases x with
    | inl x =>
        cases y with
        | inl y => exact hc.exr e he x y hr hy
        | inr _ => exact hr.elim
    | inr i =>
        cases y with
        | inr _ => exact hr.elim
        | inl y =>
            rcases hr with ⟨s, hs, hr⟩ | ⟨f, hf, _⟩
            · exact (hT i).reach (hc.exr e he s y hr hy) hs
            · have : sh.exr = [] := hexs (List.ne_nil_of_mem hf)
              rw [this] at he; cases he
  · intro m hm x hN hP
    cases x with
    | inl x =>
        refine hc.mixed m hm x hN fun p hp => ?_
        obtain ⟨y, hr, hy⟩ := hP p hp
        cases y with
        | inl y => exact ⟨y, hr, hy⟩
        | inr _ => exact hr.elim
    | inr i =>
        by_cases hex : m.2.1 = []
        · exact (hT i).mixed m hm hex hN
        · obtain ⟨hexs0, hnoT⟩ := hmix ⟨m, hm, hex⟩
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hex
          obtain ⟨y, hr, _⟩ := hP p hp
          cases y with
          | inr _ => exact hr.elim
          | inl y =>
              rcases hr with ⟨s, hs, _⟩ | ⟨f, hf, _⟩
              · exact (hnoT i s hs).elim
              · rw [hexs0] at hf; cases hf
  · intro ρ hρ x y z h1 h2
    have htr : ∀ {a b c}, (canon sh G).r ρ a b → (canon sh G).r ρ b c → (canon sh G).r ρ a c :=
      fun h1 h2 => hc.trans ρ hρ _ _ _ h1 h2
    cases z with
    | inr _ =>
        cases x <;> cases y <;> exact h2.elim
    | inl z =>
    cases y with
    | inr _ => cases x <;> exact h1.elim
    | inl y =>
    cases x with
    | inl x => exact htr h1 h2
    | inr i =>
        rcases h1 with ⟨s, hs, h1⟩ | ⟨f, hf, rfl | ⟨_, h1⟩⟩
        · exact Or.inl ⟨s, hs, htr h1 h2⟩
        · exact Or.inr ⟨y, hf, Or.inr ⟨hρ, h2⟩⟩
        · exact Or.inr ⟨f, hf, Or.inr ⟨hρ, htr h1 h2⟩⟩

end Individuals

/-! ## The reader with an ABox -/

/-- The types the model gives the individuals: the reader's closure for an
individual with a class assertion, the empty type otherwise. -/
def indType (sh : SH) (G : List (Nat × Nat)) (ab : ABox) (i a : Nat) : Prop :=
  if i ∈ ab.cls.map (·.1) then
    a ∈ (tyLoop sh G (sh.V.length + (asserted ab i).length + 1) (asserted ab i)).getD []
  else False

theorem indType_props {sh : SH} (hwf : WF sh) {G : List (Nat × Nat)} {ab : ABox}
    (hok : (ab.cls.map (·.1)).all (typeOK sh G ab) = true) :
    (∀ i, TyClosed sh G (indType sh G ab i)) ∧
      (∀ i, ∀ h ∈ sh.horn, h.2 = none → ¬ ∀ b ∈ h.1, indType sh G ab i b) ∧
      (∀ a ∈ ab.cls, indType sh G ab a.1 a.2) := by
  have hone : ∀ i ∈ ab.cls.map (·.1), ∃ T, tyLoop sh G (sh.V.length + (asserted ab i).length + 1)
      (asserted ab i) = some T ∧ tyClash sh T = false := by
    intro i hi
    have := List.all_eq_true.mp hok i hi
    unfold typeOK at this
    split at this
    · rename_i T hT; exact ⟨T, hT, by simpa using this⟩
    · cases this
  refine ⟨fun i => ?_, fun i h hh hnone hb => ?_, fun a ha => ?_⟩
  · by_cases hi : i ∈ ab.cls.map (·.1)
    · obtain ⟨T, hT, _⟩ := hone i hi
      have hc := tyClosed_of_adds (tyLoop_spec _ hT).2
      have he : indType sh G ab i = (· ∈ T) := by
        funext a; simp only [indType, hi, if_true, hT, Option.getD_some]
      rw [he]; exact hc
    · have he : indType sh G ab i = fun _ => False := by
        funext a; simp only [indType, hi, if_false]
      rw [he]
      refine ⟨fun _ _ h => h, fun h hh _ _ hb => ?_, fun m hm hex hn => ?_⟩
      · obtain ⟨hne, _, _⟩ := hwf.horn _ hh
        obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
        exact hb b hb'
      · obtain ⟨hne, _, _⟩ := hwf.mixed _ hm
        rcases hne with hne | hne
        · obtain ⟨n, hn'⟩ := List.exists_mem_of_ne_nil _ hne
          exact hn n hn'
        · exact absurd hex hne
  · by_cases hi : i ∈ ab.cls.map (·.1)
    · obtain ⟨T, hT, hcl⟩ := hone i hi
      simp only [indType, hi, if_true, hT, Option.getD_some] at hb
      simp only [tyClash, List.any_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none,
        List.all_eq_true, decide_eq_true_eq, not_and] at hcl
      exact hcl h hh hnone hb
    · simp only [indType, hi, if_false] at hb
      obtain ⟨hne, _, _⟩ := hwf.horn _ hh
      obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
      exact hb b hb'
  · have hi : a.1 ∈ ab.cls.map (·.1) := List.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨T, hT, _⟩ := hone a.1 hi
    simp only [indType, hi, if_true, hT, Option.getD_some]
    refine (tyLoop_spec _ hT).1 _ ?_
    simp only [asserted, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨ha, rfl⟩, rfl⟩

theorem sparseHornABox_model {sh : SH} (hwf : WF sh) {ab : ABox} {rows : Nat → List Nat}
    (h : sparseHornABox sh ab = some rows) :
    ∃ G, rows = reached G ∧ (∀ {D : Type} (M : Model D), Sat sh M → SoundG M G) ∧
      SatA sh ab (aboxModel sh G ab (indType sh G ab)) Sum.inr := by
  unfold sparseHornABox at h
  split at h
  · cases h
  rename_i G hl
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hs, hsub, hin, hadd, hcl⟩ := loop_spec hwf _ hl
    simp only [Bool.and_eq_true, aboxAdmitted, Bool.or_eq_true, List.isEmpty_iff,
      List.all_eq_true] at hcond
    obtain ⟨⟨hexA, hclsA⟩, hok⟩ := hcond
    obtain ⟨hT, hTcl, hcls⟩ := indType_props hwf (List.all_eq_true.mpr hok)
    have hexs : ab.exs ≠ [] → sh.exr = [] := by
      intro hne
      rcases hexA with h0 | ⟨h1, _⟩
      · exact absurd h0 hne
      · exact h1
    have hmix : (∃ m ∈ sh.mixed, m.2.1 ≠ []) → ab.exs = [] ∧ ∀ i a, ¬ indType sh G ab i a := by
      rintro ⟨m, hm, hne⟩
      refine ⟨?_, fun i a ha => ?_⟩
      · rcases hexA with h0 | ⟨_, h2⟩
        · exact h0
        · exact absurd (h2 m hm) hne
      · rcases hclsA with h0 | h2
        · simp only [indType, h0, List.map_nil, List.not_mem_nil, if_false] at ha
        · exact absurd (h2 m hm) hne
    refine ⟨G, rfl, fun M hM => hs M hM (fun e he => hM.edge e he), ?_⟩
    exact ⟨aboxModel_sat hwf (hin hwf.edges) hsub hadd hcl hT hTcl hexs hmix,
      fun a ha => hcls a ha,
      fun a ha => ⟨.inl a.2.2, Or.inr ⟨a.2.2, ha, Or.inl rfl⟩, FlatReach.refl _⟩⟩
  · cases h

/-- **ABox consistency (C5).** Whenever the reader answers, the rule set
together with the ABox has a model, so `consistent: true` is right. -/
theorem sparseHornABox_consistent {sh : SH} (hwf : WF sh) {ab : ABox} {rows : Nat → List Nat}
    (h : sparseHornABox sh ab = some rows) :
    ∃ (M : Model (Nat ⊕ Nat)) (ind : Nat → Nat ⊕ Nat), SatA sh ab M ind := by
  obtain ⟨G, _, _, hsat⟩ := sparseHornABox_model hwf h
  exact ⟨_, _, hsat⟩

/-- **Exactness with an ABox.** Whenever the reader answers, its published
rows are exactly the subsumptions entailed by the rule set with the ABox. -/
theorem sparseHornABox_exact {sh : SH} (hwf : WF sh) {ab : ABox} {rows : Nat → List Nat}
    (h : sparseHornABox sh ab = some rows) (a b : Nat) :
    (a = b ∨ b ∈ rows a) ↔ EntailsA sh ab a b := by
  obtain ⟨G, rfl, hs, hsat⟩ := sparseHornABox_model hwf h
  have hread : (a = b ∨ b ∈ reached G a) ↔ FlatReach G a b := by
    rw [flatReach_iff, mem_reached_iff]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · by_cases hab : b = a
        · exact Or.inl hab.symm
        · exact Or.inr ⟨hab, h⟩
  rw [hread]
  constructor
  · intro hr D M ind hM x hx
    exact reach_sound (hs M hM.tbox) hr x hx
  · intro hent
    exact hent _ _ _ hsat (.inl a) (FlatReach.refl a)

#print axioms sparseHornABox_consistent
#print axioms sparseHornABox_exact

end ContextCalculus.ELSparseHorn
