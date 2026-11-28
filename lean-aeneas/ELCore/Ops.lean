import ELCore.Spec

/-!
# The store operations and a generic index loop

`add_sub_ok`, `add_edge_ok`, `push_prop_ok`: adding a derivable fact (or a
sound propagation) through the trait contracts keeps the store good, extends
it (`Grow`), and stores the fact. `foreach_spec`: the shape of every
`while i < n { …; i += 1 }` loop of `elcore.rs`.
-/

namespace ELCore

open Aeneas Aeneas.Std Result ControlFlow
open elcore
open ContextCalculus.ELCompletion

variable {R L K : Type}
  {IL : elcore.CoreLabels L} {IK : elcore.CoreLinks K} {O : Ontology Nat Nat}
  {sub : L → Nat → Nat → Prop} {queue : L → List Item}
  {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}

local notation "S" => stOf sub queue edge prop

theorem add_sub_ok (hL : LabelsOK IL sub queue) (l : L) (k : K) (c d : U32)
    (hgood : Good TOP BOT O (S l k)) (hder : Sub TOP BOT O c.val d.val) :
    WP.spec (IL.add_sub l c d) fun l' =>
      Good TOP BOT O (S l' k) ∧ Grow (S l k) (S l' k) ∧ sub l' c.val d.val := by
  apply WP.spec_mono (hL.add_sub l c d)
  rintro l' ⟨hs, hold, hnew⟩
  have hst : ∀ x, (S l' k).stored x ↔ (S l k).stored x ∨ x = .sub c.val d.val := by
    intro x; cases x <;> simp [St.stored, stOf, hs, and_comm, eq_comm]
  have hq : ∀ x, x ∈ queue l' → x ∈ queue l ∨ x = .sub c.val d.val := by
    intro x hx
    by_cases h : sub l c.val d.val
    · exact Or.inl (by rw [hold h] at hx; exact hx)
    · rw [hnew h] at hx
      rcases List.mem_cons.mp hx with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
  refine ⟨⟨?_, hgood.propSound, ?_⟩, ⟨?_, id, ?_, ?_⟩, (hs _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro x hx
    rcases (hst x).mp hx with h | rfl
    · exact hgood.sound x h
    · exact hder
  · intro x hx
    rcases hq x hx with h | rfl
    · exact (hst x).mpr (Or.inl (hgood.queued x h))
    · exact (hst _).mpr (Or.inr rfl)
  · intro x hx; exact (hst x).mpr (Or.inl hx)
  · intro x hx
    show x ∈ queue l'
    by_cases h : sub l c.val d.val
    · rw [hold h]; exact hx
    · rw [hnew h]; exact List.mem_cons_of_mem _ hx
  · intro x hx hn
    rcases (hst x).mp hx with h | rfl
    · exact absurd h hn
    · show _ ∈ queue l'
      have : ¬ sub l c.val d.val := hn
      rw [hnew this]; exact List.mem_cons_self ..

theorem add_edge_ok (hL : LabelsOK IL sub queue) (hK : LinksOK IK edge prop)
    (l : L) (k : K) (c r d : U32)
    (hgood : Good TOP BOT O (S l k)) (hder : Edge TOP BOT O c.val r.val d.val) :
    WP.spec (elcore.core_add_edge IL IK l k c r d) fun p =>
      Good TOP BOT O (S p.1 p.2) ∧ Grow (S l k) (S p.1 p.2) ∧ edge p.2 c.val r.val d.val := by
  unfold elcore.core_add_edge
  apply WP.spec_bind (hK.insert_edge k c r d)
  rintro ⟨b, k'⟩ ⟨he, hp, hb⟩
  have hst : ∀ x, (S l k').stored x ↔ (S l k).stored x ∨ x = .edge c.val r.val d.val := by
    intro x; cases x <;> simp [St.stored, stOf, he, eq_comm, and_assoc]
  have hnewE : edge k' c.val r.val d.val := (he _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
  have hsound : ∀ x, (S l k').stored x → Derivable TOP BOT O x := by
    intro x hx
    rcases (hst x).mp hx with h | rfl
    · exact hgood.sound x h
    · exact hder
  have hpropS : ∀ {c r e}, (S l k').prop c r e → ∃ x, Sub TOP BOT O c x ∧ Clause.nf4 r x e ∈ O := by
    intro c r e h; exact hgood.propSound (by simpa [stOf, hp] using h)
  cases b with
  | true =>
    apply WP.spec_bind (hL.push_edge_item l c r d)
    rintro l' ⟨hs, hq⟩
    simp only [WP.spec_ok]
    have hst' : ∀ x, (S l' k').stored x ↔ (S l k').stored x := by
      intro x; cases x <;> simp [St.stored, stOf, hs]
    refine ⟨⟨fun x hx => hsound x ((hst' x).mp hx), ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hnewE⟩
    · intro c r e h; exact hpropS (by simpa [stOf] using h)
    · intro x hx
      have : x ∈ queue l' := hx
      rw [hq] at this
      rcases List.mem_cons.mp this with rfl | h
      · exact (hst' _).mpr ((hst _).mpr (Or.inr rfl))
      · exact (hst' _).mpr ((hst _).mpr (Or.inl (hgood.queued x h)))
    · intro x hx; exact (hst' x).mpr ((hst x).mpr (Or.inl hx))
    · intro c r e h; simpa [stOf, hp] using h
    · intro x hx; show x ∈ queue l'; rw [hq]; exact List.mem_cons_of_mem _ hx
    · intro x hx hn
      rcases (hst x).mp ((hst' x).mp hx) with h | rfl
      · exact absurd h hn
      · show _ ∈ queue l'; rw [hq]; exact List.mem_cons_self ..
  | false =>
    show WP.spec (ok (l, k')) _
    rw [WP.spec_ok]
    have hold : edge k c.val r.val d.val := by
      by_contra h; exact absurd (hb.mpr h) (by simp)
    have hst' : ∀ x, (S l k').stored x ↔ (S l k).stored x := by
      intro x; rw [hst x]; constructor
      · rintro (h | rfl)
        · exact h
        · exact hold
      · exact Or.inl
    refine ⟨⟨hsound, hpropS, fun x hx => (hst' x).mpr (hgood.queued x hx)⟩,
      ⟨fun hx => (hst' _).mpr hx, ?_, id, fun hx hn => absurd ((hst' _).mp hx) hn⟩, hnewE⟩
    intro c r e h; simpa [stOf, hp] using h

theorem push_prop_ok (hK : LinksOK IK edge prop) (l : L) (k : K) (c r e : U32)
    (hgood : Good TOP BOT O (S l k))
    (hder : ∃ x, Sub TOP BOT O c.val x ∧ Clause.nf4 r.val x e.val ∈ O) :
    WP.spec (IK.push_prop k c r e) fun k' =>
      Good TOP BOT O (S l k') ∧ Grow (S l k) (S l k') ∧ prop k' c.val r.val e.val ∧
      edge k' = edge k := by
  apply WP.spec_mono (hK.push_prop k c r e)
  rintro k' ⟨he, hp⟩
  have hst : ∀ x, (S l k').stored x ↔ (S l k).stored x := by
    intro x; cases x <;> simp [St.stored, stOf, he]
  refine ⟨⟨fun x hx => hgood.sound x ((hst x).mp hx), ?_, fun x hx => (hst x).mpr (hgood.queued x hx)⟩,
    ⟨fun hx => (hst _).mpr hx, ?_, id, fun hx hn => absurd ((hst _).mp hx) hn⟩,
    (hp _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩), he⟩
  · intro a s x h
    rcases (hp a s x).mp h with h | ⟨rfl, rfl, rfl⟩
    · exact hgood.propSound h
    · exact hder
  · intro a s x h; exact (hp a s x).mpr (Or.inl h)

/-- **Generic index loop.** A loop over states `x` with an index `idx x` and a
store `st x`, whose body, for `idx x < n`, steps to index `idx x + 1` keeping
`I`, extending along `Q` and establishing `P (idx x)`, and for `idx x ≥ n`
stops with the store: it ends with `I`, a `Q`-extension, and `P j` for every
`j ∈ [idx x₀, n)`. -/
theorem foreach_spec {α T : Type} (n : Nat) (idx : α → Nat) (st : α → T)
    (body : α → Result (ControlFlow α T))
    (I : T → Prop) (Q : T → T → Prop) (P : Nat → T → Prop)
    (hrefl : ∀ s, Q s s) (htrans : ∀ a b c, Q a b → Q b c → Q a c)
    (hmono : ∀ j a b, Q a b → P j a → P j b)
    (hstep : ∀ x, I (st x) → idx x < n → WP.spec (body x) fun r =>
      ∃ x', r = cont x' ∧ idx x' = idx x + 1 ∧ I (st x') ∧ Q (st x) (st x') ∧ P (idx x) (st x'))
    (hdone : ∀ x, I (st x) → ¬ idx x < n → WP.spec (body x) fun r => r = done (st x))
    (x0 : α) (hI : I (st x0)) :
    WP.spec (loop body x0) fun s => I s ∧ Q (st x0) s ∧ ∀ j, idx x0 ≤ j → j < n → P j s := by
  apply loop.spec_decr_nat (fun x => n - idx x)
    (fun x => I (st x) ∧ Q (st x0) (st x) ∧ idx x0 ≤ idx x ∧ ∀ j, idx x0 ≤ j → j < idx x → P j (st x))
  · rintro x ⟨hIs, hQ, hle, hP⟩
    by_cases hi : idx x < n
    · apply WP.spec_mono (hstep x hIs hi)
      rintro r ⟨x', rfl, hi', hI', hQ', hP'⟩
      refine ⟨⟨hI', htrans _ _ _ hQ hQ', by omega, ?_⟩, by omega⟩
      intro j hj hj'
      by_cases hji : j < idx x
      · exact hmono j _ _ hQ' (hP j hj hji)
      · have : j = idx x := by omega
        subst this; exact hP'
    · apply WP.spec_mono (hdone x hIs hi)
      rintro r rfl
      exact ⟨hIs, hQ, fun j hj hjn => hP j hj (by omega)⟩
  · exact ⟨hI, hrefl _, le_refl _, fun j hj hj' => absurd hj' (by omega)⟩

/-- `foreach_spec` for a loop that starts at `idx x₀`, whose body may use
`idx x₀ ≤ idx x`. -/
theorem foreach_from_spec {α T : Type} (n : Nat) (idx : α → Nat) (st : α → T)
    (body : α → Result (ControlFlow α T))
    (I : T → Prop) (Q : T → T → Prop) (P : Nat → T → Prop)
    (hrefl : ∀ s, Q s s) (htrans : ∀ a b c, Q a b → Q b c → Q a c)
    (hmono : ∀ j a b, Q a b → P j a → P j b) (x0 : α)
    (hstep : ∀ x, I (st x) → idx x0 ≤ idx x → idx x < n → WP.spec (body x) fun r =>
      ∃ x', r = cont x' ∧ idx x' = idx x + 1 ∧ I (st x') ∧ Q (st x) (st x') ∧ P (idx x) (st x'))
    (hdone : ∀ x, I (st x) → ¬ idx x < n → WP.spec (body x) fun r => r = done (st x))
    (hI : I (st x0)) :
    WP.spec (loop body x0) fun s => I s ∧ Q (st x0) s ∧ ∀ j, idx x0 ≤ j → j < n → P j s := by
  have := foreach_spec n idx st body (fun s => I s) Q P hrefl htrans hmono
  apply loop.spec_decr_nat (fun x => n - idx x)
    (fun x => I (st x) ∧ Q (st x0) (st x) ∧ idx x0 ≤ idx x ∧ ∀ j, idx x0 ≤ j → j < idx x → P j (st x))
  · rintro x ⟨hIs, hQ, hle, hP⟩
    by_cases hi : idx x < n
    · apply WP.spec_mono (hstep x hIs hle hi)
      rintro r ⟨x', rfl, hi', hI', hQ', hP'⟩
      refine ⟨⟨hI', htrans _ _ _ hQ hQ', by omega, ?_⟩, by omega⟩
      intro j hj hj'
      by_cases hji : j < idx x
      · exact hmono j _ _ hQ' (hP j hj hji)
      · have : j = idx x := by omega
        subst this; exact hP'
    · apply WP.spec_mono (hdone x hIs hi)
      rintro r rfl
      exact ⟨hIs, hQ, fun j hj hjn => hP j hj (by omega)⟩
  · exact ⟨hI, hrefl _, le_refl _, fun j hj hj' => absurd hj' (by omega)⟩

/-- Index loop whose body may advance the index by more than one (the NF4
group loop `lo = hi`), establishing `P j` for every skipped `j`. -/
theorem foreach_jump_spec {α T : Type} (n : Nat) (idx : α → Nat) (st : α → T)
    (body : α → Result (ControlFlow α T))
    (I : T → Prop) (Q : T → T → Prop) (P : Nat → T → Prop)
    (hrefl : ∀ s, Q s s) (htrans : ∀ a b c, Q a b → Q b c → Q a c)
    (hmono : ∀ j a b, Q a b → P j a → P j b)
    (hstep : ∀ x, I (st x) → idx x < n → WP.spec (body x) fun r =>
      ∃ x', r = cont x' ∧ idx x < idx x' ∧ I (st x') ∧ Q (st x) (st x') ∧
        ∀ j, idx x ≤ j → j < idx x' → P j (st x'))
    (hdone : ∀ x, I (st x) → ¬ idx x < n → WP.spec (body x) fun r => r = done (st x))
    (x0 : α) (hI : I (st x0)) :
    WP.spec (loop body x0) fun s => I s ∧ Q (st x0) s ∧ ∀ j, idx x0 ≤ j → j < n → P j s := by
  apply loop.spec_decr_nat (fun x => n - idx x)
    (fun x => I (st x) ∧ Q (st x0) (st x) ∧ idx x0 ≤ idx x ∧ ∀ j, idx x0 ≤ j → j < idx x → P j (st x))
  · rintro x ⟨hIs, hQ, hle, hP⟩
    by_cases hi : idx x < n
    · apply WP.spec_mono (hstep x hIs hi)
      rintro r ⟨x', rfl, hi', hI', hQ', hP'⟩
      refine ⟨⟨hI', htrans _ _ _ hQ hQ', by omega, ?_⟩, by omega⟩
      intro j hj hj'
      by_cases hji : j < idx x
      · exact hmono j _ _ hQ' (hP j hj hji)
      · exact hP' j (by omega) hj'
    · apply WP.spec_mono (hdone x hIs hi)
      rintro r rfl
      exact ⟨hIs, hQ, fun j hj hjn => hP j hj (by omega)⟩
  · exact ⟨hI, hrefl _, le_refl _, fun j hj hj' => absurd hj' (by omega)⟩

@[simp] theorem core_bottom_val : (elcore.CORE_BOTTOM).val = BOT := by
  unfold elcore.CORE_BOTTOM; rfl

/-- `i + 1` does not overflow below a slice length. -/
theorem incr_spec (i : Usize) {n : Nat} (hn : n ≤ Usize.max) (hi : i.val < n) :
    WP.spec (i + 1#usize) fun z => z.val = i.val + 1 :=
  Usize.add_spec (by scalar_tac)

theorem slice_len_le {β : Type} (s : Slice β) : s.length ≤ Usize.max := Slice.length_ineq s

theorem arr_len (x : Array U32 2#usize) : x.length = 2 := by
  simp [Array.length, Array.length_eq]

theorem arr_get0 (x : Array U32 2#usize) (h : (0#usize).val < x.length) :
    (x.val[(0#usize).val]'h).val = fst2 x := by
  simp only [fst2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
  rfl

theorem arr_get1 (x : Array U32 2#usize) (h : (1#usize).val < x.length) :
    (x.val[(1#usize).val]'h).val = snd2 x := by
  simp only [snd2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
  rfl

theorem arr_lt0 (x : Array U32 2#usize) : (0#usize).val < x.length := by simp [arr_len]
theorem arr_lt1 (x : Array U32 2#usize) : (1#usize).val < x.length := by simp [arr_len]

end ELCore
