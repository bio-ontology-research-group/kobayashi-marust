import FlatCore.SparseSat

/-!
# The sparse-Horn reader's rounds, joined to `ELSparseHorn`

`saturate_spec` (partial correctness): if `sh_saturate` returns `true`, the
final graph's edge list `E` contains the start edges, is sound for the rule
set and is a fixpoint without clash. `sparse_rows_exact`: on such a graph,
the published reading `a = b ∨ b ∈ row a` of a row `b ≠ a ∧ a →⁺ b` (what
`reach_row_spec` proves `flat_reach_row` lists) is exactly entailment
`ELSparseHorn.Entails` by the rule set; `sparse_consistent`: the rule set
then has a model with every class non-empty. Both are Lean theorems about
the model's own definitions (this project compiles `ELSparseHorn.lean`).
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {G : Type}

/-- The contract of the `SparseGraph` trait instance on a state `g`: `pred`
returns the list `P v`, `P` is the reversed edge list `E` on `0..n`, and the
lists fit the machine (`K` = number of existential edges). -/
structure SGOK (IS : sparsecore.SparseGraph G) (g : G) (n K : Nat) (E : List (Nat × Nat))
    (P : Nat → List Nat) : Prop where
  pred : ∀ v : U32, v.val < n → WP.spec (IS.pred g v) fun s => vals s.val = P v.val
  pok : PredOK n E P
  size : K + 1 + edges P n + n ≤ Usize.max

/-- The contract of `commit`: the new state holds `E ∪ adds`; `adds` comes
back empty. -/
def CommitOK (IS : sparsecore.SparseGraph G) (n K : Nat) : Prop :=
  ∀ (g : G) (E : List (Nat × Nat)) (P : Nat → List Nat) (adds : alloc.vec.Vec (U32 × U32)),
    SGOK IS g n K E P → (∀ p ∈ vals2 adds.val, p.1 < n ∧ p.2 < n) →
    WP.spec (IS.commit g adds) fun r => r.2.val = [] ∧
      ∃ E' P', SGOK IS r.1 n K E' P' ∧ ∀ e, e ∈ E' ↔ e ∈ vals2 adds.val ∨ e ∈ E

theorem preds_ok {IS : sparsecore.SparseGraph G} {g : G} {n K : Nat} {E : List (Nat × Nat)}
    {P : Nat → List Nat} (h : SGOK IS g n K E P) :
    GraphOK (sparsecore.Preds.Insts.FlatcoreFlatcoreFlatGraph IS) ({ g := g } : sparsecore.Preds G)
      n P :=
  ⟨fun v hv => by
    simp only [sparsecore.Preds.Insts.FlatcoreFlatcoreFlatGraph,
      sparsecore.Preds.Insts.FlatcoreFlatcoreFlatGraph.succ]
    exact h.pred v hv, h.pok.pbnd⟩

/-- Partial-correctness loop rule for Aeneas's `loop` (as `ELCore.loop_dspec`). -/
theorem loop_dspec {α β : Type} (body : α → Result (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop)
    (hbody : ∀ x, inv x → WP.dspec (body x) fun r =>
      match r with
      | .done y => post y
      | .cont x' => inv x')
    (x : α) (hx : inv x) : WP.dspec (loop body x) post := by
  revert x
  refine loop.fixpoint_induct body (fun f => ∀ x, inv x → WP.dspec (f x) post) ?_ ?_
  · apply Lean.Order.admissible_pi; intro x
    apply Lean.Order.admissible_pi; intro _
    exact WP.dspec_func_admissible x post
  · intro f ih x hx
    simp only
    apply WP.dspec_bind (hbody x hx)
    intro r hr
    cases r with
    | cont x' => exact ih x' hr
    | done y => simpa using hr

theorem additions_bnd {n : Nat} {E0 E : List (Nat × Nat)} {ex : Slice sparsecore.SparseExistential}
    {trans : Slice U32} {horn : Slice sparsecore.SparseHornRule}
    {exr : Slice sparsecore.SparseExistentialRule} {mixed : Slice sparsecore.SparseMixedRule}
    (hR : SRulesOK n ex horn exr mixed) {p : Nat × Nat}
    (h : p ∈ additions (shOf n E0 ex trans horn exr mixed) E) : p.1 < n ∧ p.2 < n := by
  rcases (mem_additions_shOf n E0 E ex trans horn exr mixed p).mp h with
    (⟨r, hr, hd, hhd, h2, h1, -⟩ | ⟨r, hr, h2, h1, -⟩) | ⟨r, hr, h2, h1, -⟩
  · exact ⟨h1, h2 ▸ (hR.hornb r hr).2 hd hhd⟩
  · exact ⟨h1, h2 ▸ (hR.exrb r hr).2⟩
  · exact ⟨h1, h2 ▸ (hR.mixedb r hr).2.2⟩

/-- What the saturation loop keeps. -/
def SatInv (IS : sparsecore.SparseGraph G) (n K : Nat) (sh : SH) (E0 : List (Nat × Nat))
    (s : G × Slice Bool × Slice Bool × Slice Bool × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32)) :
    Prop :=
  s.2.1.length = n ∧ s.2.2.1.length = n ∧ s.2.2.2.1.length = n ∧ s.2.2.2.2.2.val = [] ∧
    ∃ E P, SGOK IS s.1 n K E P ∧ (∀ e ∈ E0, e ∈ E) ∧
      ∀ (D : Type) (M : Model D), Sat sh M → SoundG M E

/-- What a `true` answer of `sh_saturate` establishes about the final graph. -/
def SatPost (IS : sparsecore.SparseGraph G) (n K : Nat) (sh : SH) (E0 : List (Nat × Nat))
    (b : Bool) (g : G) : Prop :=
  b = true → ∃ E P, SGOK IS g n K E P ∧ (∀ e ∈ E0, e ∈ E) ∧
    (∀ (D : Type) (M : Model D), Sat sh M → SoundG M E) ∧
    additions sh E = [] ∧ clash sh E = false

/-- **The saturation loop** (partial correctness: if it returns). -/
theorem saturate_spec (IS : sparsecore.SparseGraph G) (n : Nat) (E0 : List (Nat × Nat))
    (ex : Slice sparsecore.SparseExistential) (trans : Slice U32)
    (horn : Slice sparsecore.SparseHornRule) (exr : Slice sparsecore.SparseExistentialRule)
    (mixed : Slice sparsecore.SparseMixedRule) (hR : SRulesOK n ex horn exr mixed)
    (hC : CommitOK IS n ex.length)
    (g : G) (P0 : Nat → List Nat) (hS : SGOK IS g n ex.length E0 P0)
    (common tmp ft : Slice Bool) (hc : common.length = n) (ht : tmp.length = n)
    (hft : ft.length = n) (stack : alloc.vec.Vec U32) :
    WP.dspec (sparsecore.sh_saturate IS g ex trans horn exr mixed common tmp ft stack) fun r =>
      SatPost IS n ex.length (shOf n E0 ex trans horn exr mixed) E0 r.1 r.2.1 := by
  unfold sparsecore.sh_saturate sparsecore.sh_saturate_loop
  apply loop_dspec _ (SatInv IS n ex.length (shOf n E0 ex trans horn exr mixed) E0)
  · rintro ⟨g, c, t, f, st, ad⟩ ⟨hc, ht, hf, had, E, P, hS, hsub, hsound⟩
    simp only at hc ht hf had ⊢
    unfold sparsecore.sh_saturate_loop.body
    apply WP.dspec_bind (WP.spec_dspec _ _ _ (round_spec (preds_ok hS) hS.pok E0 ex trans horn exr
      mixed hR hS.size c t f hc ht hf st ad had))
    rintro ⟨ok1, c1, t1, f1, st1, ad1⟩ ⟨hlc, hlt, hlf, hok⟩
    simp only at hlc hlt hlf hok
    show WP.dspec (if ok1 = true then _ else ok (done (false, g, c1, t1, f1, st1))) _
    by_cases hb : ok1 = true
    · obtain ⟨hcl, hmem⟩ := hok hb
      rw [if_pos hb]
      by_cases h0 : alloc.vec.Vec.len ad1 = 0#usize
      · rw [if_pos h0, WP.dspec_ok]
        intro _
        have hnil : ad1.val = [] := by
          have : (alloc.vec.Vec.len ad1).val = 0 := by rw [h0]; rfl
          rw [alloc.vec.Vec.len_val] at this
          exact List.eq_nil_of_length_eq_zero this
        refine ⟨E, P, hS, hsub, hsound, ?_, hcl⟩
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        have := (hmem p).mpr hp
        rw [hnil] at this; simp [vals2] at this
      · rw [if_neg h0]
        apply WP.dspec_bind (WP.spec_dspec _ _ _ (hC g E P ad1 hS (fun p hp =>
          additions_bnd hR ((hmem p).mp hp))))
        rintro ⟨g1, ad2⟩ ⟨had2, E', P', hS', hE'⟩
        simp only at had2 hS' hE'
        show WP.dspec (ok (cont (g1, c1, t1, f1, st1, ad2))) _
        rw [WP.dspec_ok]
        refine ⟨hlc, hlt, hlf, had2, E', P', hS', fun e he => (hE' e).mpr (Or.inr (hsub e he)), ?_⟩
        intro D M hM e he x hx
        rcases (hE' e).mp he with he | he
        · exact additions_sound hM (hsound D M hM) e ((hmem e).mp he) x hx
        · exact hsound D M hM e he x hx
    · rw [if_neg hb, WP.dspec_ok]
      intro h; simp at h
  · exact ⟨hc, ht, hft, rfl, E0, P0, hS, fun e he => he, fun D M hM e he x hx => hM.edge e he x hx⟩

/-- Forward reachability on the successor lists `S` of `E`. -/
theorem reach0_succ {n : Nat} {E : List (Nat × Nat)} {S : Nat → List Nat}
    (hS : ∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ E) (hb : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {a b : Nat} (ha : a < n) : Reach0 S a b ↔ FlatReach E a b := by
  have hsb : ∀ v, v < n → ∀ w ∈ S v, w < n := fun v hv w hw => (hb _ ((hS v hv w).mp hw)).2
  constructor
  · rintro (rfl | h)
    · exact .refl _
    · induction h with
      | single hw => exact .step (.refl _) ((hS _ ha _).mp hw)
      | tail hm hw ih => exact .step ih ((hS _ (reach_lt hsb ha hm) _).mp hw)
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step _ he ih =>
        have hm := (hb _ he).1
        have hw := (hS _ hm _).mpr he
        rcases ih with h | h
        · rw [h] at hw; exact Or.inr (Relation.TransGen.single hw)
        · exact Or.inr (Relation.TransGen.tail h hw)

/-- **The sparse-Horn rows are exact.** On a graph that `sh_saturate`
answered `true` for (`SatPost`), with successor lists `S` of its edge list
(the `outgoing` table the reader publishes), the reading
`a = b ∨ (b ≠ a ∧ a →⁺ b)` of the row `flat_reach_row` computes
(`reach_row_spec`) is exactly entailment by the rule set. -/
theorem sparse_rows_exact {IS : sparsecore.SparseGraph G} {n K : Nat} {sh : SH}
    {g : G} (hwf : WF sh) (hV : sh.V = List.range n)
    (hpost : SatPost IS n K sh sh.E true g) :
    ∃ E : List (Nat × Nat), (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧
      ∀ S : Nat → List Nat, (∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ E) →
        ∀ a b, a < n → ((a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ Entails sh a b) := by
  obtain ⟨E, P, hS, hsub, hsound, hadd, hcl⟩ := hpost rfl
  refine ⟨E, hS.pok.bnd, fun S hSE a b ha => ?_⟩
  have hin : InV sh.V E := fun e he => by
    rw [hV, List.mem_range, List.mem_range]; exact hS.pok.bnd e he
  have hread : (a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ FlatReach E a b := by
    rw [← reach0_succ hSE hS.pok.bnd ha]
    unfold Reach0
    constructor
    · rintro (rfl | ⟨-, h⟩)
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
    exact reach_sound (hsound D M hM) hr x hx
  · intro hent
    exact hent Nat (canon sh E) (canon_sat hwf hin hsub hadd hcl) a (.refl a)

/-- **Consistency.** When `sh_saturate` answers `true`, the rule set has a
model with every class non-empty, so `consistent: true` is right. -/
theorem sparse_consistent {IS : sparsecore.SparseGraph G} {n K : Nat} {sh : SH}
    {g : G} (hwf : WF sh) (hV : sh.V = List.range n)
    (hpost : SatPost IS n K sh sh.E true g) :
    ∃ M : Model Nat, Sat sh M ∧ ∀ a, M.c a a := by
  obtain ⟨E, P, hS, hsub, -, hadd, hcl⟩ := hpost rfl
  have hin : InV sh.V E := fun e he => by
    rw [hV, List.mem_range, List.mem_range]; exact hS.pok.bnd e he
  exact ⟨canon sh E, canon_sat hwf hin hsub hadd hcl, fun a => .refl a⟩

end FlatCore
