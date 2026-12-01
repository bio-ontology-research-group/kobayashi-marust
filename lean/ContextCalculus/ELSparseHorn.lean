import ContextCalculus.ELFlatDirect

/-!
# The sparse-Horn reader of the flat route (`flat_nf1.rs`)

`classify_sparse_horn_reader` saturates a named Horn layer directly on the
class graph, in rounds. Each round computes, from the current graph:

* conjunctive rules `B1 ⊓ … ⊓ Bn ⊑ H`: every class reaching all `Bi` and not
  `H` gets the edge to `H`; a headless rule (`⊑ ⊥`, disjointness) whose body
  some class reaches makes the reader decline;
* existential-left rules `∃r.F ⊑ H`: the classes with an `r`-successor below
  `F` (an existential edge `s ⊑ ∃r.f` with `x ⊑* s`, `f ⊑* F`; for a
  transitive `r`, also through chains of such edges) get the edge to `H`;
* mixed definitions `H ≡ N1 ⊓ … ⊓ ∃r1.F1 ⊓ …` (the `⊑` direction is stored as
  graph and existential edges): classes satisfying every operand get `H`;

until a round adds nothing; then it publishes the graph closure.

This module models that loop (union definitions, nominals and the ABox are
left out; after the fixes of this branch the reader declines unions together
with any of these rules) and proves it exact for the semantics of the rule
set (`sparseHorn_exact`), with consistency (`sparseHorn_consistent`).
-/

namespace ContextCalculus.ELSparseHorn

open ContextCalculus
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELFlatDirect (reached mem_reached_iff Plus flatReach_iff)

/-- A parsed sparse rule set over class and role identifiers. -/
structure SH where
  V : List Nat
  E : List (Nat × Nat)
  ex : List (Nat × Nat × Nat)
  horn : List (List Nat × Option Nat)
  exr : List (Nat × Nat × Nat)
  mixed : List (List Nat × List (Nat × Nat) × Nat)
  trans : List Nat

/-! ## Semantics -/

structure Model (D : Type) where
  c : Nat → D → Prop
  r : Nat → D → D → Prop

structure Sat {D : Type} (sh : SH) (M : Model D) : Prop where
  edge : ∀ e ∈ sh.E, ∀ x, M.c e.1 x → M.c e.2 x
  ex : ∀ e ∈ sh.ex, ∀ x, M.c e.1 x → ∃ y, M.r e.2.1 x y ∧ M.c e.2.2 y
  horn : ∀ h ∈ sh.horn, ∀ x, (∀ b ∈ h.1, M.c b x) →
    match h.2 with
    | some hd => M.c hd x
    | none => False
  exr : ∀ e ∈ sh.exr, ∀ x y, M.r e.1 x y → M.c e.2.1 y → M.c e.2.2 x
  mixed : ∀ m ∈ sh.mixed, ∀ x, (∀ n ∈ m.1, M.c n x) →
    (∀ p ∈ m.2.1, ∃ y, M.r p.1 x y ∧ M.c p.2 y) → M.c m.2.2 x
  trans : ∀ ρ ∈ sh.trans, ∀ x y z, M.r ρ x y → M.r ρ y z → M.r ρ x z

def Entails (sh : SH) (a b : Nat) : Prop :=
  ∀ (D : Type) (M : Model D), Sat sh M → ∀ x, M.c a x → M.c b x

/-! ## The algorithm -/

/-- Reachability test (the reader's `reverse_reach`/`forward_reach`). -/
def reachB (G : List (Nat × Nat)) (x a : Nat) : Bool :=
  decide (a = x) || decide (a ∈ reached G x)

theorem reachB_iff {G : List (Nat × Nat)} {x a : Nat} : reachB G x a = true ↔ FlatReach G x a := by
  rw [flatReach_iff]
  simp only [reachB, Bool.or_eq_true, decide_eq_true_eq, mem_reached_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · by_cases hax : a = x
      · exact Or.inl hax
      · exact Or.inr ⟨hax, h⟩

/-- For a transitive role, existential edges chain: the search graph adds
`s → f` for every existential edge `s ⊑ ∃ρ.f`. -/
def chainGraph (sh : SH) (G : List (Nat × Nat)) (ρ : Nat) : List (Nat × Nat) :=
  G ++ (if ρ ∈ sh.trans then sh.ex.filterMap fun e => if e.2.1 = ρ then some (e.1, e.2.2) else none
    else [])

/-- `x` has a `ρ`-successor below `F` (Rust `has_target`). -/
def hasTarget (sh : SH) (G : List (Nat × Nat)) (ρ F x : Nat) : Bool :=
  sh.ex.any fun e => decide (e.2.1 = ρ) && reachB (chainGraph sh G ρ) x e.1 && reachB G e.2.2 F

/-- New edges of one round. -/
def additions (sh : SH) (G : List (Nat × Nat)) : List (Nat × Nat) :=
  (sh.horn.flatMap fun h => match h.2 with
    | some hd => (sh.V.filter fun x => h.1.all (reachB G x) && !reachB G x hd).map (·, hd)
    | none => []) ++
  (sh.exr.flatMap fun e =>
    (sh.V.filter fun x => hasTarget sh G e.1 e.2.1 x && !reachB G x e.2.2).map (·, e.2.2)) ++
  (sh.mixed.flatMap fun m =>
    (sh.V.filter fun x => m.1.all (reachB G x) && m.2.1.all (fun p => hasTarget sh G p.1 p.2 x) &&
      !reachB G x m.2.2).map (·, m.2.2))

/-- A headless rule fires at some class: decline. -/
def clash (sh : SH) (G : List (Nat × Nat)) : Bool :=
  sh.horn.any fun h => h.2.isNone && sh.V.any fun x => h.1.all (reachB G x)

def loop (sh : SH) : Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _ => none
  | n + 1, G =>
      if clash sh G then none
      else if (additions sh G).isEmpty then some G
      else loop sh n (additions sh G ++ G)

/-- The reader: saturate (declining on a clash or an exhausted budget), then
publish the search closure of every class. -/
def sparseHorn (sh : SH) : Option (Nat → List Nat) :=
  (loop sh (sh.V.length * sh.V.length + 1) sh.E).map reached

/-! ## Soundness -/

section Soundness

variable {sh : SH} {D : Type} {M : Model D}

def SoundG (M : Model D) (G : List (Nat × Nat)) : Prop := ∀ e ∈ G, ∀ x, M.c e.1 x → M.c e.2 x

theorem reach_sound {G : List (Nat × Nat)} (hG : SoundG M G) {x a : Nat} (h : FlatReach G x a) :
    ∀ v, M.c x v → M.c a v := by
  induction h with
  | refl => exact fun _ h => h
  | step _ he ih => exact fun v hv => hG _ he v (ih v hv)

theorem hasTarget_sound (hs : Sat sh M) {G : List (Nat × Nat)} (hG : SoundG M G)
    {ρ F x : Nat} (h : hasTarget sh G ρ F x = true) :
    ∀ v, M.c x v → ∃ w, M.r ρ v w ∧ M.c F w := by
  simp only [hasTarget, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨s, ρ', f⟩, he, ⟨rfl, hxs⟩, hfF⟩ := h
  simp only at hxs hfF
  have hfF' := reach_sound hG (reachB_iff.mp hfF)
  -- Q m : every instance of m has a ρ'-successor below F
  have hQs : ∀ v, M.c s v → ∃ w, M.r ρ' v w ∧ M.c F w := by
    intro v hv
    obtain ⟨y, hy, hfy⟩ := hs.ex _ he v hv
    exact ⟨y, hy, hfF' y hfy⟩
  let Q : Nat → Prop := fun m => ∀ v, M.c m v → ∃ w, M.r ρ' v w ∧ M.c F w
  have edgeQ : ∀ {mid tgt}, (mid, tgt) ∈ chainGraph sh G ρ' → Q tgt → Q mid := by
    intro mid tgt hedge hq v hv
    simp only [chainGraph, List.mem_append] at hedge
    rcases hedge with hedge | hedge
    · exact hq v (hG _ hedge v hv)
    · split at hedge
      · rename_i htr
        obtain ⟨⟨s', ρ'', f'⟩, he', heq⟩ := List.mem_filterMap.mp hedge
        simp only at heq
        split at heq
        · rename_i hρ
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          subst hρ
          obtain ⟨y, hy, hty⟩ := hs.ex _ he' v hv
          obtain ⟨w, hw, hFw⟩ := hq y hty
          exact ⟨w, hs.trans _ htr v y w hy hw, hFw⟩
        · cases heq
      · cases hedge
  have key : ∀ {m t}, FlatReach (chainGraph sh G ρ') m t → Q t → Q m := by
    intro m t hm
    induction hm with
    | refl => exact id
    | step _ hedge ih => exact fun hq => ih (edgeQ hedge hq)
  exact key (reachB_iff.mp hxs) hQs

theorem additions_sound (hs : Sat sh M) {G : List (Nat × Nat)} (hG : SoundG M G) :
    SoundG M (additions sh G) := by
  intro e he v hv
  simp only [additions, List.mem_append, List.mem_flatMap] at he
  rcases he with (⟨h, hh, he⟩ | ⟨r, hr, he⟩) | ⟨m, hm, he⟩
  · rcases h with ⟨B, hd⟩
    cases hd with
    | none => simp at he
    | some hd =>
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.all_eq_true] at he
        obtain ⟨x, ⟨_, hB, _⟩, rfl⟩ := he
        have := hs.horn _ hh v (fun b hb => reach_sound hG (reachB_iff.mp (hB b hb)) v hv)
        exact this
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true] at he
    obtain ⟨x, ⟨_, ht, _⟩, rfl⟩ := he
    obtain ⟨w, hw, hFw⟩ := hasTarget_sound hs hG ht v hv
    exact hs.exr _ hr v w hw hFw
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.all_eq_true] at he
    obtain ⟨x, ⟨_, ⟨hN, hP⟩, _⟩, rfl⟩ := he
    exact hs.mixed _ hm v (fun n hn => reach_sound hG (reachB_iff.mp (hN n hn)) v hv)
      (fun p hp => hasTarget_sound hs hG (hP p hp) v hv)

end Soundness

/-! ## The loop -/

/-- Endpoints of the graph are classes. -/
def InV (V : List Nat) (G : List (Nat × Nat)) : Prop := ∀ e ∈ G, e.1 ∈ V ∧ e.2 ∈ V

/-- The identifiers of the rule set are classes; rule bodies are non-empty. -/
structure WF (sh : SH) : Prop where
  edges : InV sh.V sh.E
  ex : ∀ e ∈ sh.ex, e.1 ∈ sh.V ∧ e.2.2 ∈ sh.V
  horn : ∀ h ∈ sh.horn, h.1 ≠ [] ∧ (∀ b ∈ h.1, b ∈ sh.V) ∧ ∀ hd, h.2 = some hd → hd ∈ sh.V
  exr : ∀ e ∈ sh.exr, e.2.1 ∈ sh.V ∧ e.2.2 ∈ sh.V
  mixed : ∀ m ∈ sh.mixed, (m.1 ≠ [] ∨ m.2.1 ≠ []) ∧ (∀ n ∈ m.1, n ∈ sh.V) ∧ m.2.2 ∈ sh.V

theorem additions_inV {sh : SH} (hwf : WF sh) (G : List (Nat × Nat)) :
    InV sh.V (additions sh G) := by
  intro e he
  simp only [additions, List.mem_append, List.mem_flatMap] at he
  rcases he with (⟨h, hh, he⟩ | ⟨r, hr, he⟩) | ⟨m, hm, he⟩
  · rcases h with ⟨B, hd⟩
    cases hd with
    | none => simp at he
    | some hd =>
        simp only [List.mem_map, List.mem_filter] at he
        obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
        exact ⟨hx, (hwf.horn _ hh).2.2 hd rfl⟩
  · simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
    exact ⟨hx, (hwf.exr _ hr).2⟩
  · simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
    exact ⟨hx, (hwf.mixed _ hm).2.2⟩

theorem loop_spec {sh : SH} (hwf : WF sh) :
    ∀ (n : Nat) {G G' : List (Nat × Nat)}, loop sh n G = some G' →
      (∀ {D : Type} (M : Model D), Sat sh M → SoundG M G → SoundG M G') ∧
      (∀ e ∈ G, e ∈ G') ∧ (InV sh.V G → InV sh.V G') ∧
      additions sh G' = [] ∧ clash sh G' = false
  | 0, _, _, h => by simp [loop] at h
  | n + 1, G, G', h => by
      unfold loop at h
      split at h
      · cases h
      · rename_i hclash
        split at h
        · rename_i hempty
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨fun _ _ hG => hG, fun _ he => he, id, List.isEmpty_iff.mp hempty,
            by simpa using hclash⟩
        · obtain ⟨hs, hsub, hin, hadd, hcl⟩ := loop_spec hwf n h
          refine ⟨fun M hM hG => hs M hM ?_, fun e he => hsub e (List.mem_append_right _ he),
            fun hG => hin ?_, hadd, hcl⟩
          · intro e he
            rcases List.mem_append.mp he with he | he
            · exact additions_sound hM hG e he
            · exact hG e he
          · intro e he
            rcases List.mem_append.mp he with he | he
            · exact additions_inV hwf G e he
            · exact hG e he

/-! ## Completeness: the canonical model at the fixpoint -/

section Canonical

variable (sh : SH) (G : List (Nat × Nat))

def base (ρ x y : Nat) : Prop := ∃ s, (s, ρ, y) ∈ sh.ex ∧ FlatReach G x s

def canon : Model Nat where
  c a x := FlatReach G x a
  r ρ x y := if ρ ∈ sh.trans then Relation.TransGen (base sh G ρ) x y else base sh G ρ x y

variable {sh G}

theorem FlatReach.trans' {E : List (Nat × Nat)} {x m t : Nat} (h₁ : FlatReach E x m)
    (h₂ : FlatReach E m t) : FlatReach E x t := by
  induction h₂ with
  | refl => exact h₁
  | step _ he ih => exact .step ih he

theorem FlatReach.mono {E E' : List (Nat × Nat)} (hEE : ∀ e ∈ E, e ∈ E') {x t : Nat}
    (h : FlatReach E x t) : FlatReach E' x t := by
  induction h with
  | refl => exact .refl _
  | step _ he ih => exact .step ih (hEE _ he)

theorem reach_off (hin : InV sh.V G) {x a : Nat} (hx : x ∉ sh.V) (h : FlatReach G x a) : a = x := by
  induction h with
  | refl => rfl
  | step _ he ih =>
      subst ih
      exact absurd (hin _ he).1 hx

theorem trans_chain {ρ : Nat} (hρ : ρ ∈ sh.trans) {x b : Nat}
    (h : Relation.TransGen (base sh G ρ) x b) : FlatReach (chainGraph sh G ρ) x b := by
  have hG : ∀ e ∈ G, e ∈ chainGraph sh G ρ := fun e he => List.mem_append_left _ he
  have hstep : ∀ {a c}, base sh G ρ a c → FlatReach (chainGraph sh G ρ) a c := by
    rintro a c ⟨s, hs, has⟩
    refine .step (FlatReach.mono hG has) ?_
    simp only [chainGraph, if_pos hρ, List.mem_append, List.mem_filterMap]
    exact Or.inr ⟨(s, ρ, c), hs, by simp⟩
  induction h with
  | single hb => exact hstep hb
  | tail _ hb ih => exact FlatReach.trans' ih (hstep hb)

theorem hasTarget_complete {ρ F x y : Nat} (hr : (canon sh G).r ρ x y) (hy : FlatReach G y F) :
    hasTarget sh G ρ F x = true := by
  have hG : ∀ e ∈ G, e ∈ chainGraph sh G ρ := fun e he => List.mem_append_left _ he
  simp only [hasTarget, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [canon] at hr
  split at hr
  · rename_i hρ
    -- the last step of the chain is an existential edge into `y`
    cases hr with
    | single hb =>
        obtain ⟨s, hs, hxs⟩ := hb
        exact ⟨(s, ρ, y), hs, ⟨rfl, reachB_iff.mpr (FlatReach.mono hG hxs)⟩, reachB_iff.mpr hy⟩
    | tail hxb hb =>
        obtain ⟨s, hs, hbs⟩ := hb
        exact ⟨(s, ρ, y), hs, ⟨rfl, reachB_iff.mpr (FlatReach.trans' (trans_chain hρ hxb)
          (FlatReach.mono hG hbs))⟩, reachB_iff.mpr hy⟩
  · obtain ⟨s, hs, hxs⟩ := hr
    exact ⟨(s, ρ, y), hs, ⟨rfl, reachB_iff.mpr (FlatReach.mono hG hxs)⟩, reachB_iff.mpr hy⟩

theorem canon_r_source (hwf : WF sh) (hin : InV sh.V G) {ρ x y : Nat}
    (hr : (canon sh G).r ρ x y) : x ∈ sh.V := by
  refine Classical.byContradiction fun hx => ?_
  have hfirst : ∃ z, base sh G ρ x z := by
    simp only [canon] at hr
    split at hr
    · induction hr with
      | single hb => exact ⟨_, hb⟩
      | tail _ _ ih => exact ih
    · exact ⟨_, hr⟩
  obtain ⟨z, s, hs, hxs⟩ := hfirst
  have := reach_off hin hx hxs
  subst this
  exact hx (hwf.ex _ hs).1

/-- **The canonical model.** At a fixpoint without clash, "x is in C iff x
reaches C" with existential edges as roles (transitively closed for
transitive roles) satisfies the whole rule set. -/
theorem canon_sat (hwf : WF sh) (hin : InV sh.V G) (hE : ∀ e ∈ sh.E, e ∈ G)
    (hadd : additions sh G = []) (hcl : clash sh G = false) : Sat sh (canon sh G) := by
  have hnoadd : ∀ e, e ∉ additions sh G := by rw [hadd]; exact fun _ h => by cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he x hx
    exact .step hx (hE e he)
  · intro e he x hx
    refine ⟨e.2.2, ?_, .refl _⟩
    simp only [canon]
    split
    · exact .single ⟨e.1, he, hx⟩
    · exact ⟨e.1, he, hx⟩
  · intro h hh x hB
    rcases h with ⟨B, hd⟩
    obtain ⟨hne, hBV, hhd⟩ := hwf.horn _ hh
    have hxV : x ∈ sh.V := by
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hne
      refine Classical.byContradiction fun hx => ?_
      have := reach_off hin hx (hB b hb)
      subst this
      exact hx (hBV _ hb)
    cases hd with
    | some hd =>
        refine Classical.byContradiction fun hnot => ?_
        apply hnoadd (x, hd)
        simp only [additions, List.mem_append, List.mem_flatMap]
        refine Or.inl (Or.inl ⟨(B, some hd), hh, ?_⟩)
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_true']
        refine ⟨x, ⟨hxV, fun b hb => reachB_iff.mpr (hB b hb), ?_⟩, rfl⟩
        cases hrb : reachB G x hd
        · rfl
        · exact absurd (reachB_iff.mp hrb) hnot
    | none =>
        simp only [clash, List.any_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none,
          List.all_eq_true, not_and] at hcl
        exact hcl _ hh rfl (List.any_eq_true.mpr ⟨x, hxV,
          List.all_eq_true.mpr fun b hb => reachB_iff.mpr (hB b hb)⟩)
  · intro e he x y hr hy
    have hxV := canon_r_source hwf hin hr
    have ht := hasTarget_complete hr hy
    refine Classical.byContradiction fun hnot => ?_
    apply hnoadd (x, e.2.2)
    simp only [additions, List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inr ⟨e, he, ?_⟩)
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨x, ⟨hxV, ht, ?_⟩, rfl⟩
    cases hrb : reachB G x e.2.2
    · rfl
    · exact absurd (reachB_iff.mp hrb) hnot
  · intro m hm x hN hP
    obtain ⟨hne, hNV, _⟩ := hwf.mixed _ hm
    have hxV : x ∈ sh.V := by
      rcases hne with hne | hne
      · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
        refine Classical.byContradiction fun hx => ?_
        have := reach_off hin hx (hN n hn)
        subst this
        exact hx (hNV _ hn)
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨y, hr, _⟩ := hP p hp
        exact canon_r_source hwf hin hr
    refine Classical.byContradiction fun hnot => ?_
    apply hnoadd (x, m.2.2)
    simp only [additions, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨m, hm, ?_⟩
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true']
    refine ⟨x, ⟨hxV, ⟨fun n hn => reachB_iff.mpr (hN n hn), fun p hp => ?_⟩, ?_⟩, rfl⟩
    · obtain ⟨y, hr, hy⟩ := hP p hp
      exact hasTarget_complete hr hy
    · cases hrb : reachB G x m.2.2
      · rfl
      · exact absurd (reachB_iff.mp hrb) hnot
  · intro ρ hρ x y z h1 h2
    simp only [canon, if_pos hρ] at h1 h2 ⊢
    exact Relation.TransGen.trans h1 h2

end Canonical

/-! ## Exactness -/

/-- **Exactness of the sparse-Horn reader.** If it answers, then for all
classes `a`, `b` the published reading `a = b ∨ b ∈ row a` is exactly
entailment by the rule set. -/
theorem sparseHorn_exact {sh : SH} (hwf : WF sh) {rows : Nat → List Nat}
    (h : sparseHorn sh = some rows) (a b : Nat) :
    (a = b ∨ b ∈ rows a) ↔ Entails sh a b := by
  unfold sparseHorn at h
  rcases hl : loop sh (sh.V.length * sh.V.length + 1) sh.E with _ | G
  · simp [hl] at h
  · simp only [hl, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hs, hsub, hin, hadd, hcl⟩ := loop_spec hwf _ hl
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
    · intro hr D M hM x hx
      exact reach_sound (hs M hM (fun e he => hM.edge e he)) hr x hx
    · intro hent
      exact hent Nat (canon sh G) (canon_sat hwf (hin hwf.edges) hsub hadd hcl) a (.refl a)

/-- **Consistency.** Whenever the reader answers, the rule set has a model in
which every class is non-empty. -/
theorem sparseHorn_consistent {sh : SH} (hwf : WF sh) {rows : Nat → List Nat}
    (h : sparseHorn sh = some rows) :
    ∃ M : Model Nat, Sat sh M ∧ ∀ a, M.c a a := by
  unfold sparseHorn at h
  rcases hl : loop sh (sh.V.length * sh.V.length + 1) sh.E with _ | G
  · simp [hl] at h
  · obtain ⟨_, hsub, hin, hadd, hcl⟩ := loop_spec hwf _ hl
    exact ⟨canon sh G, canon_sat hwf (hin hwf.edges) hsub hadd hcl, fun a => .refl a⟩

#print axioms sparseHorn_exact
#print axioms sparseHorn_consistent

end ContextCalculus.ELSparseHorn
