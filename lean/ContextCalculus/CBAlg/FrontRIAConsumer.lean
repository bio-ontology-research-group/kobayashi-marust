import ContextCalculus.CBAlg.FrontRIARep

/-!
# KM's chain-consumer automata over letters (`chain_consumer_automaton_clauses`)

`chain_consumer_automaton_clauses` (engine/src/frontend/preprocess.rs)
encodes consumers that read a non-simple role in either direction (ranges,
`∀`, consumers over inverse copies such as `__inv__t`).  Its automaton runs
over **letters** `(r, true)` (an `r`-edge read forward) and `(r, false)` (an
`r`-edge read backwards).  The inclusions of the clause stream are
same-orientation inclusions `u ⊑ v`, inverse inclusions `u ⊑ v⁻` and chains
`r ∘ s ⊑ t` (`Trans(t)` is the chain `t ∘ t ⊑ t`).  Over letters they form
an ordinary RBox (`letRb`):

* `u ⊑ v` gives `(u,b) ⊑ (v,b)` for both `b`;
* `u ⊑ v⁻` gives `(u,b) ⊑ (v,¬b)` for both `b`;
* `r ∘ s ⊑ t` gives `(r,T) (s,T) ⊑ (t,T)` and `(s,F) (r,F) ⊑ (t,F)`.

The engine now builds the automaton exactly as `regular_role_automaton_clauses`
does, but over this letter RBox: one representative per class of letters that
include each other, unfolding the sub-letters and chains of every member
mapped to representatives, a chain inside one class as transitivity, and
failing closed on every cut (`repCfg`, `nc`/`rcut` of `FrontRIARep`).  The
old builder cut equivalent letters off with a case analysis (`lossy_cut`)
that refused, among others, every transitive role with a chain whose inverse
is used (`Trans(t)`, `r ∘ s ⊑ t`, `∀t⁻.C`, probe `univ_probes/u6.ofn`): the
inverse copy `it` of `t` is transitive too, and its letter `(it,T)` and
`(t,F)` form one class with two transitive members.

* `letGen_sound`: in every interpretation that satisfies the inclusions, a
  path spelling a letter word of `l` is an `l`-edge (forward or reversed).
* `letGen_mirror`: the words of `(t,F)` are the reversed, flipped words of
  `(t,T)`, so the letter RBox describes the converse correctly.
* `km_consumer_lang`: **when no unfolding meets its stack** (the Rust flag
  `recursive` is unset; `nc_of_rcut`), the automaton for the representative
  of a letter `l` accepts every letter word of `l`, every move reads every
  letter word of its letter, and every accepted word is a letter word of
  `l`.  This is `km_rep_lang` for `letRb`; no regularity or rank hypothesis.
* `km_consumer_sound`: every word the automaton accepts, spelled by a path
  of a model, is an `l`-edge (any fuel, cut or not).
* Non-vacuity (`u6`): `Trans(t)`, `r ∘ s ⊑ t` and the inverse copy `it`
  (`t ⊑ it⁻`, `it ⊑ t⁻`, `Trans(it)`) meet every hypothesis; the flag is
  unset, and the automaton for `(it,T)` accepts `s⁻ r⁻ s⁻ r⁻`, the word that
  derives `A ⊑ C4` in `u6`.
-/

namespace ContextCalculus.CBAlg.FrontRIA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.CBAlg FrontTrans

variable {Rol : Type} [DecidableEq Rol]

/-- The role inclusions of the clause stream: same-orientation inclusions
`u ⊑ v`, inverse inclusions `u ⊑ v⁻` and chains `r ∘ s ⊑ t`
(`Trans(t)` is the chain `(t, t, t)`). -/
structure IRBox (Rol : Type) where
  sub : List (Rol × Rol)
  inv : List (Rol × Rol)
  chain : List (Rol × Rol × Rol)

/-- The other orientation of a letter. -/
def flipL (l : Rol × Bool) : Rol × Bool := (l.1, !l.2)

@[simp] theorem flipL_flipL (l : Rol × Bool) : flipL (flipL l) = l := by
  simp [flipL]

/-- The letter RBox. -/
def letRb (I : IRBox Rol) : RBox (Rol × Bool) :=
  ⟨I.sub.flatMap (fun p => [((p.1, true), (p.2, true)), ((p.1, false), (p.2, false))]) ++
    I.inv.flatMap (fun p => [((p.1, true), (p.2, false)), ((p.1, false), (p.2, true))]),
   I.chain.flatMap (fun c => [((c.1, true), (c.2.1, true), (c.2.2, true)),
     ((c.2.1, false), (c.1, false), (c.2.2, false))])⟩

/-! ## Semantics -/

section Semantics

variable {α : Type}

/-- A letter read in an interpretation of the roles. -/
def lrel (I : Rol → α → α → Prop) : Rol × Bool → α → α → Prop
  | (r, true), x, y => I r x y
  | (r, false), x, y => I r y x

/-- A path spelling a word of letters. -/
inductive LPath (E : Rol × Bool → α → α → Prop) : List (Rol × Bool) → α → α → Prop
  | nil (x : α) : LPath E [] x x
  | cons {l : Rol × Bool} {w : List (Rol × Bool)} {x y z : α} :
      E l x y → LPath E w y z → LPath E (l :: w) x z

theorem lpath_append {E : Rol × Bool → α → α → Prop} {w₁ w₂ : List (Rol × Bool)} :
    ∀ {x z : α}, LPath E (w₁ ++ w₂) x z → ∃ y, LPath E w₁ x y ∧ LPath E w₂ y z := by
  induction w₁ with
  | nil => intro x z h; exact ⟨x, LPath.nil x, h⟩
  | cons l w ih =>
    intro x z h
    cases h with
    | cons he hp =>
      obtain ⟨y, h1, h2⟩ := ih hp
      exact ⟨y, LPath.cons he h1, h2⟩

/-- An interpretation satisfies the inclusions. -/
structure IModel (Ib : IRBox Rol) (I : Rol → α → α → Prop) : Prop where
  sub : ∀ p ∈ Ib.sub, ∀ x y, I p.1 x y → I p.2 x y
  inv : ∀ p ∈ Ib.inv, ∀ x y, I p.1 x y → I p.2 y x
  chain : ∀ c ∈ Ib.chain, ∀ x y z, I c.1 x y → I c.2.1 y z → I c.2.2 x z

/-- **The letter RBox is sound**: a path spelling a letter word of `l` is an
`l`-edge, read in `l`'s orientation. -/
theorem letGen_sound {Ib : IRBox Rol} {I : Rol → α → α → Prop} (hI : IModel Ib I)
    {l : Rol × Bool} {w : List (Rol × Bool)} (hw : Gen (letRb Ib) l w) :
    ∀ x y, LPath (lrel I) w x y → lrel I l x y := by
  induction hw with
  | base R =>
    intro x y h
    cases h with
    | cons he hp => cases hp; exact he
  | @sub S R w hp _ ih =>
    intro x y h
    have e := ih x y h
    simp only [letRb, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨q, hq, hpq | hpq⟩ | ⟨q, hq, hpq | hpq⟩ <;>
      (simp only [Prod.mk.injEq] at hpq; obtain ⟨rfl, rfl⟩ := hpq)
    · exact hI.sub q hq x y e
    · exact hI.sub q hq y x e
    · exact hI.inv q hq x y e
    · exact hI.inv q hq y x e
  | @chain S₁ S₂ R w₁ w₂ hp _ _ ih₁ ih₂ =>
    intro x z h
    obtain ⟨y, h1, h2⟩ := lpath_append h
    have e1 := ih₁ x y h1
    have e2 := ih₂ y z h2
    simp only [letRb, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨c, hc, hpc | hpc⟩ := hp <;>
      (simp only [Prod.mk.injEq] at hpc; obtain ⟨rfl, rfl, rfl⟩ := hpc)
    · exact hI.chain c hc x y z e1 e2
    · exact hI.chain c hc z y x e2 e1

end Semantics

/-! ## The converse -/

theorem letRb_sub_flip {Ib : IRBox Rol} {S R : Rol × Bool} (h : (S, R) ∈ (letRb Ib).sub) :
    (flipL S, flipL R) ∈ (letRb Ib).sub := by
  simp only [letRb, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢
  rcases h with ⟨q, hq, hpq | hpq⟩ | ⟨q, hq, hpq | hpq⟩ <;>
    (simp only [Prod.mk.injEq] at hpq; obtain ⟨rfl, rfl⟩ := hpq)
  · exact Or.inl ⟨q, hq, Or.inr (by simp [flipL])⟩
  · exact Or.inl ⟨q, hq, Or.inl (by simp [flipL])⟩
  · exact Or.inr ⟨q, hq, Or.inr (by simp [flipL])⟩
  · exact Or.inr ⟨q, hq, Or.inl (by simp [flipL])⟩

theorem letRb_chain_flip {Ib : IRBox Rol} {S₁ S₂ R : Rol × Bool}
    (h : (S₁, S₂, R) ∈ (letRb Ib).chain) : (flipL S₂, flipL S₁, flipL R) ∈ (letRb Ib).chain := by
  simp only [letRb, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  obtain ⟨c, hc, hpc | hpc⟩ := h <;>
    (simp only [Prod.mk.injEq] at hpc; obtain ⟨rfl, rfl, rfl⟩ := hpc)
  · exact ⟨c, hc, Or.inr (by simp [flipL])⟩
  · exact ⟨c, hc, Or.inl (by simp [flipL])⟩

/-- **Mirror**: a letter word of `l` reversed and flipped is a letter word of
the flipped letter (the words of `(t,F)` are the converses of those of
`(t,T)`). -/
theorem letGen_mirror {Ib : IRBox Rol} {l : Rol × Bool} {w : List (Rol × Bool)}
    (hw : Gen (letRb Ib) l w) : Gen (letRb Ib) (flipL l) (w.reverse.map flipL) := by
  induction hw with
  | base R => simpa using Gen.base (Rb := letRb Ib) (flipL R)
  | sub hp _ ih => exact Gen.sub (letRb_sub_flip hp) ih
  | chain hp _ _ ih₁ ih₂ =>
    rw [List.reverse_append, List.map_append]
    exact Gen.chain (letRb_chain_flip hp) ih₂ ih₁

theorem letGen_mirror_iff {Ib : IRBox Rol} {l : Rol × Bool} {w : List (Rol × Bool)} :
    Gen (letRb Ib) (flipL l) (w.reverse.map flipL) ↔ Gen (letRb Ib) l w := by
  refine ⟨fun h => ?_, letGen_mirror⟩
  have := letGen_mirror h
  simpa [List.map_reverse, Function.comp_def] using this

/-! ## KM's automaton over letters -/

/-- **KM's chain-consumer automaton loses no word when no unfolding meets its
stack**: for the representative configuration of the letter RBox (what the
Rust `rep_of`/`class_of` compute: `RepOK`), if the unfolding of the
representative of the letter `l` meets no stack (`nc`; implied by the Rust
flag `recursive` being unset, `nc_of_rcut` with fuel `2 · |Rol| + 1`), the
automaton accepts every letter word of `l` from `0` to `1`, every move reads
every letter word of its letter between its states, and every accepted word
is a letter word of `l`. -/
theorem km_consumer_lang {Ib : IRBox Rol} {ns : Rol × Bool → Bool} {rep : Rol × Bool → Rol × Bool}
    (h : RepOK (letRb Ib) ns rep) {n : ℕ} {l : Rol × Bool}
    (hnc : nc (repCfg (letRb Ib) ns rep) n [] (rep l) = true) :
    (∀ w, Gen (letRb Ib) l w → AccW (letRb Ib) (kmAut (repCfg (letRb Ib) ns rep) n (rep l)) 0 w 1) ∧
      (∀ m ∈ (kmAut (repCfg (letRb Ib) ns rep) n (rep l)).moves, ∀ w, Gen (letRb Ib) m.2.1 w →
        AccW (letRb Ib) (kmAut (repCfg (letRb Ib) ns rep) n (rep l)) m.1 w m.2.2) ∧
      (∀ w, AccW (letRb Ib) (kmAut (repCfg (letRb Ib) ns rep) n (rep l)) 0 w 1 →
        Gen (letRb Ib) l w) :=
  km_rep_lang h hnc

/-- The Rust flag decides `nc`: unset flag and fuel above the number of
letters give `nc`. -/
theorem km_consumer_nc [Fintype Rol] {Ib : IRBox Rol} {ns : Rol × Bool → Bool}
    {rep : Rol × Bool → Rol × Bool} {l : Rol × Bool}
    (hr : rcut (repCfg (letRb Ib) ns rep) (Fintype.card (Rol × Bool) + 1) [] (rep l) = false) :
    nc (repCfg (letRb Ib) ns rep) (Fintype.card (Rol × Bool) + 1) [] (rep l) = true :=
  nc_of_rcut (fun _ => rfl) _ [] _ List.nodup_nil (by simp) hr

/-- **Soundness in models**: a word the automaton accepts, spelled by a path
of a model of the inclusions, is an `l`-edge (any fuel, cut or not). -/
theorem km_consumer_sound {α : Type} {Ib : IRBox Rol} {I : Rol → α → α → Prop} (hI : IModel Ib I)
    {ns : Rol × Bool → Bool} {rep : Rol × Bool → Rol × Bool} (h : RepOK (letRb Ib) ns rep)
    {n : ℕ} {l : Rol × Bool} {w : List (Rol × Bool)}
    (hw : AccW (letRb Ib) (kmAut (repCfg (letRb Ib) ns rep) n (rep l)) 0 w 1) :
    ∀ x y, LPath (lrel I) w x y → lrel I l x y :=
  letGen_sound hI (gen_mono (h.down l) (bld_sound (repCfg_ok h) n (rep l) w hw))

/-! ## Witness: probe `u6` -/

set_option maxRecDepth 100000

/-- Probe `u6` (`Trans(t)`, `r ∘ s ⊑ t`, `C1 ⊑ ∀t⁻.C4`, `A ⊑ ∃r.∃s.C1`;
roles `r s t it` = `0 1 2 3`, `it` the inverse copy `__inv__t` that the
frontend adds for `t⁻`, with `t ⊑ it⁻`, `it ⊑ t⁻` and the shared
transitivity). -/
def u6Ib : IRBox (Fin 4) := ⟨[], [(2, 3), (3, 2)], [(0, 1, 2), (2, 2, 2), (3, 3, 3)]⟩

/-- One representative per class: `(it,T) ≡ (t,F)` and `(it,F) ≡ (t,T)`. -/
def u6Rep : Fin 4 × Bool → Fin 4 × Bool
  | (3, b) => (2, !b)
  | l => l

def u6Ns : Fin 4 × Bool → Bool := fun l => decide (2 ≤ l.1.val)

theorem u6_fix : ∀ a b, a ≠ 3 → u6Rep (a, b) = (a, b) := by decide

theorem u6_ok : RepOK (letRb u6Ib) u6Ns u6Rep := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · rintro ⟨a, b⟩
    by_cases e : a = 3
    · subst e
      exact Relation.ReflTransGen.single (by cases b <;> decide)
    · rw [u6_fix a b e]; exact Relation.ReflTransGen.refl
  · rintro ⟨a, b⟩
    by_cases e : a = 3
    · subst e
      exact Relation.ReflTransGen.single (by cases b <;> decide)
    · rw [u6_fix a b e]; exact Relation.ReflTransGen.refl

/-- The Rust flag is not set for the consumer letter `(it,T)` of `u6`
(fuel `|Fin 4 × Bool| + 1 = 9`). -/
theorem u6_rcut : rcut (repCfg (letRb u6Ib) u6Ns u6Rep) 9 [] (u6Rep (3, true)) = false := by
  decide +kernel

theorem u6_nc : nc (repCfg (letRb u6Ib) u6Ns u6Rep) 9 [] (u6Rep (3, true)) = true :=
  km_consumer_nc u6_rcut

/-- Non-vacuity of `km_consumer_lang`: on `u6` every letter word of
`(it,T)` is accepted; in particular `s⁻ r⁻` and `s⁻ r⁻ s⁻ r⁻` (the reversed
chain word and its transitive closure). -/
theorem nv_km_consumer_lang :
    (∀ w, Gen (letRb u6Ib) (3, true) w →
        AccW (letRb u6Ib) (kmAut (repCfg (letRb u6Ib) u6Ns u6Rep) 9 (u6Rep (3, true))) 0 w 1) ∧
      AccW (letRb u6Ib) (kmAut (repCfg (letRb u6Ib) u6Ns u6Rep) 9 (u6Rep (3, true))) 0
        [(1, false), (0, false), (1, false), (0, false)] 1 := by
  have h := km_consumer_lang u6_ok u6_nc
  refine ⟨h.1, h.1 _ ?_⟩
  have hrs : Gen (letRb u6Ib) (2, false) [(1, false), (0, false)] :=
    Gen.chain (by decide) (Gen.base _) (Gen.base _)
  have htt : Gen (letRb u6Ib) (2, false) [(1, false), (0, false), (1, false), (0, false)] :=
    Gen.chain (S₁ := (2, false)) (S₂ := (2, false)) (by decide) hrs hrs
  exact Gen.sub (by decide) htt

end ContextCalculus.CBAlg.FrontRIA
