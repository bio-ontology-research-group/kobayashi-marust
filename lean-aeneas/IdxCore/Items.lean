import IdxCore.Fill

/-!
# The table items (`idxcore::ix_items`, `ix_items1`)

`items_spec`: every item of `ix_items nf2 nf3 nf4` comes from an axiom with
the columns of the item table (`Of2`, `Of3`, `Of4`), and every axiom has its
items (NF2 two, under both operands). `items1_spec`: the same for NF1.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- Entry `j` of an axiom triple or pair, as a number. -/
def g3 (a : Array U32 3#usize) (j : Nat) : Nat := (a.val.getD j 0#u32).val
def g2 (a : Array U32 2#usize) (j : Nat) : Nat := (a.val.getD j 0#u32).val

/-- The four columns of an item. -/
def Fl (it : It) (k s x y : Nat) : Prop :=
  ky it 0 = k ∧ ky it 1 = s ∧ (c2 it).val = x ∧ (c3 it).val = y

theorem fl_make (a b c d : U32) :
    Fl (Array.make 4#usize [a, b, c, d]) a.val b.val c.val d.val := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The items an axiom of each kind contributes. -/
def Of2 (a : Array U32 3#usize) (it : It) : Prop :=
  Fl it (3 * g3 a 0) (g3 a 1) (g3 a 1) (g3 a 2) ∨ Fl it (3 * g3 a 1) (g3 a 0) (g3 a 0) (g3 a 2)
def Of3 (a : Array U32 3#usize) (it : It) : Prop := Fl it (3 * g3 a 0 + 1) 0 (g3 a 1) (g3 a 2)
def Of4 (a : Array U32 3#usize) (it : It) : Prop := Fl it (3 * g3 a 1 + 2) (g3 a 0) (g3 a 0) (g3 a 2)
def Of1 (a : Array U32 2#usize) (it : It) : Prop := Fl it (g2 a 0) 0 (g2 a 1) 0

theorem a3_get (a : Array U32 3#usize) (j : Usize) (hj : j.val < 3) :
    WP.spec (Array.index_usize a j) fun x => x.val = g3 a j.val := by
  have hl : j.val < a.length := by have := a.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec a j hl)
  intro x hx; rw [hx, g3, List.getD_eq_getElem]

theorem a2_get (a : Array U32 2#usize) (j : Usize) (hj : j.val < 2) :
    WP.spec (Array.index_usize a j) fun x => x.val = g2 a j.val := by
  have hl : j.val < a.length := by have := a.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec a j hl)
  intro x hx; rw [hx, g2, List.getD_eq_getElem]

/-- Two NF2 orientations. -/
def Of2a (a : Array U32 3#usize) (it : It) : Prop := Fl it (3 * g3 a 0) (g3 a 1) (g3 a 1) (g3 a 2)
def Of2b (a : Array U32 3#usize) (it : It) : Prop := Fl it (3 * g3 a 1) (g3 a 0) (g3 a 0) (g3 a 2)

/-- One pushing loop over a slice of axioms: the shape shared by the four
loops (state: the item vector and the index). -/
structure PInv {α : Type} (OfS OfC OfC' : α → It → Prop) (P K : It → Prop) (base : Nat)
    (s : Slice α) (items : alloc.vec.Vec It) (i : Nat) : Prop where
  le : i ≤ s.val.length
  sound : ∀ it ∈ items.val, P it ∨ ∃ a ∈ s.val.take i, OfS a it
  compl : ∀ a ∈ s.val.take i, (∃ it ∈ items.val, OfC a it) ∧ ∃ it ∈ items.val, OfC' a it
  len : items.val.length ≤ base + 2 * i
  keep : ∀ it, K it → it ∈ items.val

theorem pinv_step {α : Type} {OfS OfC OfC' : α → It → Prop} {P K : It → Prop} {base : Nat}
    {s : Slice α} {items : alloc.vec.Vec It} {i : Nat}
    (hI : PInv OfS OfC OfC' P K base s items i) (hi : i < s.val.length) (new : List It)
    (hnew : ∀ it ∈ new, OfS s.val[i] it) (hlen : new.length ≤ 2)
    (hc1 : ∃ it ∈ new, OfC s.val[i] it) (hc2 : ∃ it ∈ new, OfC' s.val[i] it)
    (items' : alloc.vec.Vec It) (h' : items'.val = items.val ++ new) :
    PInv OfS OfC OfC' P K base s items' (i + 1) := by
  have htake := FlatCore.take_succ_of_lt s.val i hi
  refine ⟨by omega, fun it hit => ?_, fun a ha => ?_, ?_, fun it hk => by
    rw [h']; exact List.mem_append_left _ (hI.keep it hk)⟩
  · rw [h'] at hit
    rcases List.mem_append.mp hit with h | h
    · rcases hI.sound it h with h1 | ⟨a, ha, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨a, by rw [htake]; exact List.mem_append_left _ ha, h2⟩
    · exact Or.inr ⟨s.val[i], by rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _), hnew it h⟩
  · rw [htake] at ha
    have hmono : ∀ it ∈ items.val, it ∈ items'.val := fun it h => by
      rw [h']; exact List.mem_append_left _ h
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨⟨it, h1, h2⟩, ⟨it', h1', h2'⟩⟩ := hI.compl a h
      exact ⟨⟨it, hmono it h1, h2⟩, ⟨it', hmono it' h1', h2'⟩⟩
    · have : a = s.val[i] := by simpa using h
      subst this
      obtain ⟨it, h1, h2⟩ := hc1
      obtain ⟨it', h1', h2'⟩ := hc2
      exact ⟨⟨it, by rw [h']; exact List.mem_append_right _ h1, h2⟩,
        ⟨it', by rw [h']; exact List.mem_append_right _ h1', h2'⟩⟩
  · rw [h', List.length_append]; have := hI.len; omega

/-- A `PInv` loop ends with every axiom covered. -/
theorem pinv_done {α : Type} {OfS OfC OfC' : α → It → Prop} {P K : It → Prop} {base : Nat}
    {s : Slice α} {items : alloc.vec.Vec It} {i : Nat}
    (hI : PInv OfS OfC OfC' P K base s items i) (hge : s.val.length ≤ i) :
    (∀ it ∈ items.val, P it ∨ ∃ a ∈ s.val, OfS a it) ∧
    (∀ a ∈ s.val, (∃ it ∈ items.val, OfC a it) ∧ ∃ it ∈ items.val, OfC' a it) ∧
    items.val.length ≤ base + 2 * s.val.length ∧ ∀ it, K it → it ∈ items.val := by
  have hi : i = s.val.length := le_antisymm hI.le hge
  subst hi
  have h1 := hI.sound
  have h2 := hI.compl
  rw [List.take_length] at h1 h2
  exact ⟨h1, h2, hI.len, hI.keep⟩

/-- The ids of an axiom triple leave room for the keys `3·id + 2`. -/
def HB3 (a : Array U32 3#usize) : Prop := ∀ j, j < 3 → 3 * g3 a j + 2 ≤ U32.max

/-- The common loop skeleton: from `PInv` at `i`, the loop returns `PInv` at the end. -/
theorem pinv_loop {α : Type} {OfS OfC OfC' : α → It → Prop} {P K : It → Prop} {base : Nat}
    (s : Slice α) (body : alloc.vec.Vec It × Usize →
      Result (ControlFlow (alloc.vec.Vec It × Usize) (alloc.vec.Vec It)))
    (hbody : ∀ items (i : Usize), PInv OfS OfC OfC' P K base s items i.val →
      (i.val < s.val.length → WP.spec (body (items, i)) fun r => match r with
        | done _ => False
        | cont (items', i') => i'.val = i.val + 1 ∧ PInv OfS OfC OfC' P K base s items' i'.val) ∧
      (¬ i.val < s.val.length → body (items, i) = ok (done items)))
    (items : alloc.vec.Vec It) (i : Usize) (hI : PInv OfS OfC OfC' P K base s items i.val) :
    WP.spec (loop body (items, i)) fun r => PInv OfS OfC OfC' P K base s r s.val.length := by
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec It × Usize => s.val.length - p.2.val)
    (fun p : alloc.vec.Vec It × Usize => PInv OfS OfC OfC' P K base s p.1 p.2.val)
  · rintro ⟨items, i⟩ hI
    simp only at hI
    by_cases hlt : i.val < s.val.length
    · apply WP.spec_mono ((hbody items i hI).1 hlt)
      intro r h
      cases r with
      | done y => exact h.elim
      | cont x =>
          obtain ⟨items', i'⟩ := x
          simp only at h ⊢
          exact ⟨h.2, by omega⟩
    · rw [(hbody items i hI).2 hlt, WP.spec_ok]
      have : i.val = s.val.length := le_antisymm hI.le (by omega)
      rw [← this]; exact hI
  · exact hI

theorem len_lt (s : Slice α) (i : Usize) (h : i < Slice.len s) : i.val < s.val.length := by
  have : i.val < (Slice.len s).val := h
  rwa [Slice.len_val] at this

theorem not_len_lt (s : Slice α) (i : Usize) (h : ¬ i.val < s.val.length) : ¬ i < Slice.len s :=
  fun h' => h (len_lt s i h')

theorem items_loop0_spec (nf2 : Slice (Array U32 3#usize)) (hb : ∀ a ∈ nf2.val, HB3 a)
    (P K : It → Prop) (base : Nat) (hcap : base + 2 * nf2.val.length < Usize.max)
    (items : alloc.vec.Vec It) (i : Usize) (hI : PInv Of2 Of2a Of2b P K base nf2 items i.val) :
    WP.spec (ix_items_loop0 nf2 items i) fun r => PInv Of2 Of2a Of2b P K base nf2 r nf2.val.length := by
  unfold ix_items_loop0
  apply pinv_loop nf2 _ _ items i hI
  intro items i hI
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · unfold ix_items_loop0.body
    dsimp only
    rw [if_pos (by have : i.val < (Slice.len nf2).val := by rw [Slice.len_val]; exact hlt
                   exact this)]
    apply WP.spec_bind (Slice.index_usize_spec nf2 i hlt)
    rintro a ha
    have hB := hb a (by rw [ha]; exact List.getElem_mem _)
    apply WP.spec_bind (a3_get a 0#usize (by simp))
    rintro x0 hx0
    apply WP.spec_bind (UScalar.mul_spec (x := 3#u32) (y := x0) (by
      have := hB 0 (by omega); simp at hx0 ⊢; rw [hx0]; omega))
    rintro k0 hk0
    apply WP.spec_bind (a3_get a 1#usize (by simp))
    rintro x1 hx1
    apply WP.spec_bind (a3_get a 2#usize (by simp))
    rintro x2 hx2
    have hl1 := hI.len
    apply WP.spec_bind (alloc.vec.Vec.push_spec items _ (by omega))
    rintro items1 h1
    apply WP.spec_bind (UScalar.mul_spec (x := 3#u32) (y := x1) (by
      have := hB 1 (by omega); simp at hx1 ⊢; rw [hx1]; omega))
    rintro k1 hk1
    apply WP.spec_bind (alloc.vec.Vec.push_spec items1 _ (by rw [h1]; simp; omega))
    rintro items2 h2
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
      have := Slice.length_ineq nf2; simp [Slice.length] at hlt ⊢; scalar_tac))
    rintro i' hi'
    replace hi' : i'.val = i.val + 1 := by simpa using hi'
    rw [WP.spec_ok]
    have hai : a = nf2.val[i.val] := ha
    refine ⟨hi', ?_⟩
    rw [hi']
    have f1 := fl_make k0 x1 x1 x2
    have f2 := fl_make k1 x0 x0 x2
    rw [hk0, hx0, hx1, hx2, hai] at f1
    rw [hk1, hx0, hx1, hx2, hai] at f2
    have h3 : (3#u32 : U32).val = 3 := rfl
    rw [h3] at f1 f2
    exact pinv_step hI hlt [_, _] (fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact Or.inl f1
        · exact Or.inr f2) (by simp)
      ⟨_, List.mem_cons_self .., f1⟩ ⟨_, List.mem_cons.mpr (Or.inr (List.mem_singleton_self _)), f2⟩
      items2 (by rw [h2, h1]; simp)
  · unfold ix_items_loop0.body
    dsimp only
    rw [if_neg (not_len_lt nf2 i hlt)]

theorem items_loop1_spec (nf : Slice (Array U32 3#usize)) (hb : ∀ a ∈ nf.val, HB3 a)
    (P K : It → Prop) (base : Nat) (hcap : base + 2 * nf.val.length < Usize.max)
    (items : alloc.vec.Vec It) (i : Usize) (hI : PInv Of3 Of3 Of3 P K base nf items i.val) :
    WP.spec (ix_items_loop1 nf items i) fun r => PInv Of3 Of3 Of3 P K base nf r nf.val.length := by
  unfold ix_items_loop1
  apply pinv_loop nf _ _ items i hI
  intro items i hI
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · unfold ix_items_loop1.body
    dsimp only
    rw [if_pos (by have : i.val < (Slice.len nf).val := by rw [Slice.len_val]; exact hlt
                   exact this)]
    apply WP.spec_bind (Slice.index_usize_spec nf i hlt)
    rintro a ha
    have hB := hb a (by rw [ha]; exact List.getElem_mem _)
    apply WP.spec_bind (a3_get a 0#usize (by simp))
    rintro x0 hx0
    apply WP.spec_bind (UScalar.mul_spec (x := 3#u32) (y := x0) (by
      have := hB 0 (by omega); simp at hx0 ⊢; rw [hx0]; omega))
    rintro k0 hk0
    apply WP.spec_bind (U32.add_spec (x := k0) (y := 1#u32) (by
      have := hB 0 (by omega); simp at hx0 hk0 ⊢; rw [hk0, hx0]; omega))
    rintro k1 hk1
    apply WP.spec_bind (a3_get a 1#usize (by simp))
    rintro x1 hx1
    apply WP.spec_bind (a3_get a 2#usize (by simp))
    rintro x2 hx2
    have hl1 := hI.len
    apply WP.spec_bind (alloc.vec.Vec.push_spec items _ (by omega))
    rintro items1 h1
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
      have := Slice.length_ineq nf; simp at hlt ⊢; scalar_tac))
    rintro i' hi'
    replace hi' : i'.val = i.val + 1 := by simpa using hi'
    rw [WP.spec_ok]
    have hai : a = nf.val[i.val] := ha
    refine ⟨hi', ?_⟩
    rw [hi']
    have f1 := fl_make k1 0#u32 x1 x2
    have h3 : (3#u32 : U32).val = 3 := rfl
    have hc : (1#u32 : U32).val = 1 := rfl
    rw [hk1, hk0, hx0, hx1, hx2, hai, h3, hc] at f1
    have hz : (0#u32 : U32).val = 0 := rfl
    try rw [hz] at f1
    exact pinv_step hI hlt [_] (fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl; exact f1) (by simp)
      ⟨_, List.mem_cons_self .., f1⟩ ⟨_, List.mem_cons_self .., f1⟩
      items1 h1
  · unfold ix_items_loop1.body
    dsimp only
    rw [if_neg (not_len_lt nf i hlt)]

theorem items_loop2_spec (nf : Slice (Array U32 3#usize)) (hb : ∀ a ∈ nf.val, HB3 a)
    (P K : It → Prop) (base : Nat) (hcap : base + 2 * nf.val.length < Usize.max)
    (items : alloc.vec.Vec It) (i : Usize) (hI : PInv Of4 Of4 Of4 P K base nf items i.val) :
    WP.spec (ix_items_loop2 nf items i) fun r => PInv Of4 Of4 Of4 P K base nf r nf.val.length := by
  unfold ix_items_loop2
  apply pinv_loop nf _ _ items i hI
  intro items i hI
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · unfold ix_items_loop2.body
    dsimp only
    rw [if_pos (by have : i.val < (Slice.len nf).val := by rw [Slice.len_val]; exact hlt
                   exact this)]
    apply WP.spec_bind (Slice.index_usize_spec nf i hlt)
    rintro a ha
    have hB := hb a (by rw [ha]; exact List.getElem_mem _)
    apply WP.spec_bind (a3_get a 1#usize (by simp))
    rintro x0 hx0
    apply WP.spec_bind (UScalar.mul_spec (x := 3#u32) (y := x0) (by
      have := hB 1 (by omega); simp at hx0 ⊢; rw [hx0]; omega))
    rintro k0 hk0
    apply WP.spec_bind (U32.add_spec (x := k0) (y := 2#u32) (by
      have := hB 1 (by omega); simp at hx0 hk0 ⊢; rw [hk0, hx0]; omega))
    rintro k1 hk1
    apply WP.spec_bind (a3_get a 0#usize (by simp))
    rintro x1 hx1
    apply WP.spec_bind (a3_get a 2#usize (by simp))
    rintro x2 hx2
    have hl1 := hI.len
    apply WP.spec_bind (alloc.vec.Vec.push_spec items _ (by omega))
    rintro items1 h1
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
      have := Slice.length_ineq nf; simp at hlt ⊢; scalar_tac))
    rintro i' hi'
    replace hi' : i'.val = i.val + 1 := by simpa using hi'
    rw [WP.spec_ok]
    have hai : a = nf.val[i.val] := ha
    refine ⟨hi', ?_⟩
    rw [hi']
    have f1 := fl_make k1 x1 x1 x2
    have h3 : (3#u32 : U32).val = 3 := rfl
    have hc : (2#u32 : U32).val = 2 := rfl
    rw [hk1, hk0, hx0, hx1, hx2, hai, h3, hc] at f1
    have hz : (0#u32 : U32).val = 0 := rfl
    try rw [hz] at f1
    exact pinv_step hI hlt [_] (fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl; exact f1) (by simp)
      ⟨_, List.mem_cons_self .., f1⟩ ⟨_, List.mem_cons_self .., f1⟩
      items1 h1
  · unfold ix_items_loop2.body
    dsimp only
    rw [if_neg (not_len_lt nf i hlt)]

theorem items1_loop_spec (nf : Slice (Array U32 2#usize)) (K : It → Prop) (base : Nat)
    (hcap : base + 2 * nf.val.length < Usize.max)
    (items : alloc.vec.Vec It) (i : Usize) (hI : PInv Of1 Of1 Of1 (fun _ => False) K base nf items i.val) :
    WP.spec (ix_items1_loop nf items i) fun r =>
      PInv Of1 Of1 Of1 (fun _ => False) K base nf r nf.val.length := by
  unfold ix_items1_loop
  apply pinv_loop nf _ _ items i hI
  intro items i hI
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · unfold ix_items1_loop.body
    dsimp only
    rw [if_pos (by have : i.val < (Slice.len nf).val := by rw [Slice.len_val]; exact hlt
                   exact this)]
    apply WP.spec_bind (Slice.index_usize_spec nf i hlt)
    rintro a ha
    apply WP.spec_bind (a2_get a 0#usize (by simp))
    rintro x0 hx0
    apply WP.spec_bind (a2_get a 1#usize (by simp))
    rintro x1 hx1
    have hl1 := hI.len
    apply WP.spec_bind (alloc.vec.Vec.push_spec items _ (by omega))
    rintro items1 h1
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
      have := Slice.length_ineq nf; simp at hlt ⊢; scalar_tac))
    rintro i' hi'
    replace hi' : i'.val = i.val + 1 := by simpa using hi'
    rw [WP.spec_ok]
    have hai : a = nf.val[i.val] := ha
    refine ⟨hi', ?_⟩
    rw [hi']
    have f1 := fl_make x0 0#u32 x1 0#u32
    have hz : (0#u32 : U32).val = 0 := rfl
    rw [hx0, hx1, hai, hz] at f1
    exact pinv_step hI hlt [_] (fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl; exact f1) (by simp)
      ⟨_, List.mem_cons_self .., f1⟩ ⟨_, List.mem_cons_self .., f1⟩
      items1 h1
  · unfold ix_items1_loop.body
    dsimp only
    rw [if_neg (not_len_lt nf i hlt)]

theorem pinv_start {α : Type} {OfS OfC OfC' : α → It → Prop} {P : It → Prop}
    (s : Slice α) (items : alloc.vec.Vec It) (hP : ∀ it ∈ items.val, P it) :
    PInv OfS OfC OfC' P (· ∈ items.val) items.val.length s items 0 :=
  ⟨by simp, fun it h => Or.inl (hP it h), fun a h => by simp at h, by simp, fun _ h => h⟩

/-- What `ix_items` returns. -/
structure ItemsOK (nf2 nf3 nf4 : Slice (Array U32 3#usize)) (items : alloc.vec.Vec It) : Prop where
  sound : ∀ it ∈ items.val, (∃ a ∈ nf2.val, Of2 a it) ∨ (∃ a ∈ nf3.val, Of3 a it) ∨
    ∃ a ∈ nf4.val, Of4 a it
  c2 : ∀ a ∈ nf2.val, (∃ it ∈ items.val, Of2a a it) ∧ ∃ it ∈ items.val, Of2b a it
  c3 : ∀ a ∈ nf3.val, ∃ it ∈ items.val, Of3 a it
  c4 : ∀ a ∈ nf4.val, ∃ it ∈ items.val, Of4 a it
  len : items.val.length ≤ 2 * (nf2.val.length + nf3.val.length + nf4.val.length)

/-- **`ix_items`.** -/
theorem items_spec (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (hb2 : ∀ a ∈ nf2.val, HB3 a) (hb3 : ∀ a ∈ nf3.val, HB3 a) (hb4 : ∀ a ∈ nf4.val, HB3 a)
    (hcap : 2 * (nf2.val.length + nf3.val.length + nf4.val.length) < Usize.max) :
    WP.spec (ix_items nf2 nf3 nf4) fun r => ItemsOK nf2 nf3 nf4 r := by
  unfold ix_items
  have hz : (alloc.vec.Vec.new It).val.length = 0 := rfl
  have h0 := pinv_start (OfS := Of2) (OfC := Of2a) (OfC' := Of2b) (P := fun _ => False) nf2
    (alloc.vec.Vec.new It) (fun it h => by simp [alloc.vec.Vec.new] at h)
  apply WP.spec_bind (items_loop0_spec nf2 hb2 _ _ _ (by rw [hz]; omega) _ 0#usize h0)
  rintro it1 hI1
  obtain ⟨s1, c1, l1, -⟩ := pinv_done hI1 (le_refl _)
  rw [hz] at l1
  have h1 := pinv_start (OfS := Of3) (OfC := Of3) (OfC' := Of3)
    (P := fun it => ∃ a ∈ nf2.val, Of2 a it) nf3 it1
    (fun it h => (s1 it h).resolve_left id)
  apply WP.spec_bind (items_loop1_spec nf3 hb3 _ _ _ (by omega)
    _ 0#usize h1)
  rintro it2 hI2
  obtain ⟨s2, c2, l2, k2⟩ := pinv_done hI2 (le_refl _)
  have h2 := pinv_start (OfS := Of4) (OfC := Of4) (OfC' := Of4)
    (P := fun it => (∃ a ∈ nf2.val, Of2 a it) ∨ ∃ a ∈ nf3.val, Of3 a it) nf4 it2
    (fun it h => (s2 it h))
  apply WP.spec_mono (items_loop2_spec nf4 hb4 _ _ _ (by omega)
    _ 0#usize h2)
  intro it3 hI3
  obtain ⟨s3, c3, l3, k3⟩ := pinv_done hI3 (le_refl _)
  refine ⟨fun it h => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => (c3 a ha).1, ?_⟩
  · rcases s3 it h with (h' | h') | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · obtain ⟨⟨x, hx, fx⟩, ⟨y, hy, fy⟩⟩ := c1 a ha
    exact ⟨⟨x, k3 x (k2 x hx), fx⟩, ⟨y, k3 y (k2 y hy), fy⟩⟩
  · obtain ⟨⟨x, hx, fx⟩, -⟩ := c2 a ha
    exact ⟨x, k3 x hx, fx⟩
  · omega

/-- What `ix_items1` returns. -/
structure Items1OK (nf1 : Slice (Array U32 2#usize)) (items : alloc.vec.Vec It) : Prop where
  sound : ∀ it ∈ items.val, ∃ a ∈ nf1.val, Of1 a it
  compl : ∀ a ∈ nf1.val, ∃ it ∈ items.val, Of1 a it
  len : items.val.length ≤ 2 * nf1.val.length

/-- **`ix_items1`.** -/
theorem items1_spec (nf1 : Slice (Array U32 2#usize)) (hcap : 2 * nf1.val.length < Usize.max) :
    WP.spec (ix_items1 nf1) fun r => Items1OK nf1 r := by
  unfold ix_items1
  have hz : (alloc.vec.Vec.new It).val.length = 0 := rfl
  have h0 := pinv_start (OfS := Of1) (OfC := Of1) (OfC' := Of1) (P := fun _ => False) nf1
    (alloc.vec.Vec.new It) (fun it h => by simp [alloc.vec.Vec.new] at h)
  apply WP.spec_mono (items1_loop_spec nf1 _ _ (by rw [hz]; omega) _ 0#usize h0)
  intro r hI
  obtain ⟨s1, c1, l1, -⟩ := pinv_done hI (le_refl _)
  rw [hz] at l1
  exact ⟨fun it h => (s1 it h).resolve_left id, fun a ha => (c1 a ha).1, by omega⟩

end IdxCore
