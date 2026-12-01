import FlatCore.Row

/-!
# The role hierarchy of the EL index (`rolecore.rs`)

* `graph_spec`: **`rc_graph`** builds the NF6 graph: entry `v` lists the
  super-roles `b` of the axioms `[v, b]`, in axiom order (`S6`).
* `vv_graphOK`: the `Vec<Vec<u32>>` impl of `FlatGraph` meets `GraphOK` for
  every table whose entries are the lists `S`.
* `build_spec`: **`rc_build`** stores, for every id `r` below the width,
  a segment holding exactly `r` and the ids strictly reachable from `r`.
* `supers_spec`: **`rc_supers`** returns that segment (empty beyond the width).
* `refl_spec`: **`rc_reflexive`** lists exactly the ids reachable in zero or
  more steps from a listed role below the width.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical

/-- A pair of `u32`. -/
abbrev P2 := Array U32 2#usize

/-- Entry `j` of a pair (0 outside). -/
def e2 (a : P2) (j : Nat) : Nat := (a.val.getD j 0#u32).val

/-- The NF6 successors of `v` in the axiom list `L`, in order. -/
def S6 (L : List (P2)) (v : Nat) : List Nat :=
  (L.filter (fun a => decide (e2 a 0 = v))).map (fun a => e2 a 1)

theorem e2_get (a : P2) (j : Usize) (hj : j.val < 2) :
    WP.spec (Array.index_usize a j) fun x => x.val = e2 a j.val := by
  have hl : j.val < a.length := by have := a.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec a j hl)
  intro x hx; rw [hx, e2, List.getD_eq_getElem]

theorem S6_snoc (L : List (P2)) (a : P2) (v : Nat) :
    S6 (L ++ [a]) v = S6 L v ++ (if e2 a 0 = v then [e2 a 1] else []) := by
  unfold S6
  rw [List.filter_append, List.map_append]
  split
  · next h => simp [h]
  · next h => simp [h]

/-- The table of empty lists, then the axiom loop. -/
theorem graph_loop0_spec (n : Usize) (g : alloc.vec.Vec (alloc.vec.Vec U32))
    (hg : g.val.length ≤ n.val) (he : ∀ v (h : v < g.val.length), (g.val[v]).val = []) :
    WP.spec (rolecore.rc_graph_loop0 n g) fun g' =>
      g'.val.length = n.val ∧ ∀ v (h : v < g'.val.length), (g'.val[v]).val = [] := by
  unfold rolecore.rc_graph_loop0
  apply loop.spec_decr_nat (fun g : alloc.vec.Vec (alloc.vec.Vec U32) => n.val - g.val.length)
    (fun g : alloc.vec.Vec (alloc.vec.Vec U32) =>
      g.val.length ≤ n.val ∧ ∀ v (h : v < g.val.length), (g.val[v]).val = [])
  · intro g ⟨hl, hv⟩
    unfold rolecore.rc_graph_loop0.body
    by_cases hlt : alloc.vec.Vec.len g < n
    · have hlt' : g.val.length < n.val := by
        have : (alloc.vec.Vec.len g).val < n.val := hlt
        rwa [alloc.vec.Vec.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (alloc.vec.Vec.push_spec g (alloc.vec.Vec.new U32) (by scalar_tac))
      rintro g' hg'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by rw [hg']; simp; omega, fun v h => ?_⟩, by rw [hg']; simp; omega⟩
      simp only [hg', List.getElem_append] at h ⊢
      split
      · exact hv v _
      · rw [List.getElem_singleton]; rfl
    · have : ¬ g.val.length < n.val := by
        intro h; apply hlt; show (alloc.vec.Vec.len g).val < n.val; rwa [alloc.vec.Vec.len_val]
      rw [if_neg hlt, WP.spec_ok]
      exact ⟨by omega, hv⟩
  · exact ⟨hg, he⟩

theorem graph_loop1_spec (nf6 : Slice (P2)) (n : Nat)
    (hb : ∀ a ∈ nf6.val, e2 a 0 < n) (hm : nf6.val.length < Usize.max)
    (g : alloc.vec.Vec (alloc.vec.Vec U32)) (i : Usize) (hi : i.val ≤ nf6.val.length)
    (hl : g.val.length = n)
    (hv : ∀ v (h : v < g.val.length), vals (g.val[v]).val = S6 (nf6.val.take i.val) v) :
    WP.spec (rolecore.rc_graph_loop1 nf6 g i) fun g' =>
      g'.val.length = n ∧ ∀ v (h : v < g'.val.length), vals (g'.val[v]).val = S6 nf6.val v := by
  unfold rolecore.rc_graph_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec (alloc.vec.Vec U32) × Usize => nf6.val.length - p.2.val)
    (fun p : alloc.vec.Vec (alloc.vec.Vec U32) × Usize => p.2.val ≤ nf6.val.length ∧
      p.1.val.length = n ∧
      ∀ v (h : v < p.1.val.length), vals (p.1.val[v]).val = S6 (nf6.val.take p.2.val) v)
  · rintro ⟨g, i⟩ ⟨hi, hl, hv⟩
    simp only at hi hl hv ⊢
    unfold rolecore.rc_graph_loop1.body
    by_cases hlt : i < Slice.len nf6
    · have hlt' : i.val < nf6.val.length := by
        have : i.val < (Slice.len nf6).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec nf6 i hlt')
      rintro a rfl
      apply WP.spec_bind (e2_get _ 0#usize (by simp))
      rintro x0 hx0
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize x0 (by scalar_tac))
      rintro k hk
      have hkv : k.val = e2 nf6.val[i.val] 0 := by rw [hk, hx0]; rfl
      have hkn : k.val < g.val.length := by
        rw [hl, hkv]; exact hb _ (List.getElem_mem _)
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec g k hkn)
      rintro ⟨y, back⟩ ⟨rfl, rfl⟩
      apply WP.spec_bind (e2_get _ 1#usize (by simp))
      rintro x1 hx1
      have hylen : (g.val[k.val]).val.length < Usize.max := by
        have h1 := congrArg List.length (hv k.val hkn)
        simp only [vals, List.length_map, S6] at h1
        have h2 : ((nf6.val.take i.val).filter (fun a => decide (e2 a 0 = k.val))).length ≤
            nf6.val.length :=
          (List.length_filter_le _ _).trans (by simp)
        omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ x1 hylen)
      rintro y1 hy1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      have hset : (g.set k y1).val = g.val.set k.val y1 := by simp [alloc.vec.Vec.set_val_eq]
      refine ⟨⟨by omega, by rw [hset]; simp [hl], fun v h => ?_⟩, by omega⟩
      have htake : nf6.val.take i'.val = nf6.val.take i.val ++ [nf6.val[i.val]] := by
        rw [hi']; exact take_succ_of_lt _ _ hlt'
      rw [htake, S6_snoc]
      have h' : v < g.val.length := by rw [hset] at h; simpa using h
      simp only [hset, List.getElem_set]
      split
      · next hkv' =>
        subst hkv'
        rw [hy1, vals_append, hv _ hkn, if_pos hkv.symm]
        simp [vals, hx1]
      · next hne =>
        rw [hv v h', if_neg (fun h => hne (by rw [hkv]; exact h))]
        simp
    · have hge : ¬ i.val < nf6.val.length := by
        intro h; apply hlt; show i.val < (Slice.len nf6).val; rwa [Slice.len_val]
      rw [if_neg hlt, WP.spec_ok]
      have : i.val = nf6.val.length := by omega
      refine ⟨hl, fun v h => ?_⟩
      rw [hv v h, this, List.take_length]
  · exact ⟨hi, hl, hv⟩

/-- **`rc_graph`.** -/
theorem graph_spec (nf6 : Slice (P2)) (n : Usize)
    (hb : ∀ a ∈ nf6.val, e2 a 0 < n.val) (hm : nf6.val.length < Usize.max) :
    WP.spec (rolecore.rc_graph nf6 n) fun g =>
      g.val.length = n.val ∧ ∀ v (h : v < g.val.length), vals (g.val[v]).val = S6 nf6.val v := by
  unfold rolecore.rc_graph
  apply WP.spec_bind (graph_loop0_spec n (alloc.vec.Vec.new _) (by simp) (by simp))
  rintro g ⟨hl, he⟩
  apply graph_loop1_spec nf6 n.val hb hm g 0#usize (by simp) hl
  intro v h
  rw [he v h]
  simp [S6]

theorem rc_deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- The `Vec<Vec<u32>>` impl of `FlatGraph` on a table of the lists `S`. -/
theorem vv_graphOK (g : alloc.vec.Vec (alloc.vec.Vec U32)) (n : Nat) (S : Nat → List Nat)
    (hl : g.val.length = n) (hv : ∀ v (h : v < g.val.length), vals (g.val[v]).val = S v)
    (hb : ∀ v, v < n → ∀ w ∈ S v, w < n) :
    GraphOK alloc.vec.VecVecU32.Insts.FlatcoreFlatcoreFlatGraph g n S := by
  refine ⟨fun v hv' => ?_, hb⟩
  show WP.spec (alloc.vec.VecVecU32.Insts.FlatcoreFlatcoreFlatGraph.succ g v) _
  unfold alloc.vec.VecVecU32.Insts.FlatcoreFlatcoreFlatGraph.succ
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize v (by scalar_tac))
  rintro k hk
  have hkv : k.val = v.val := by rw [hk]; try rfl
  rw [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec g k (by
    show k.val < g.val.length; rw [hkv, hl]; exact hv'))
  rintro y rfl
  rw [WP.spec_ok]
  show vals (alloc.vec.Vec.deref g.val[k.val]).val = _
  have := hv v.val (by rw [hl]; exact hv')
  simp only [hkv]
  rw [rc_deref_val]; exact this

/-- The NF6 edge count is at most the number of axioms. -/
theorem edges_S6_le (L : List (P2)) (n : Nat) : edges (S6 L) n ≤ L.length := by
  unfold edges
  induction L with
  | nil => simp [S6]
  | cons a L ih =>
    have hsplit : ∀ v, (S6 (a :: L) v).length = (if e2 a 0 = v then 1 else 0) + (S6 L v).length := by
      intro v; unfold S6; by_cases h : e2 a 0 = v <;> simp [h] <;> omega
    simp only [hsplit, Finset.sum_add_distrib]
    have : (∑ v ∈ Finset.range n, if e2 a 0 = v then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]; split <;> simp
    simp only [List.length_cons]
    omega

/-! ## The closure table -/

/-- Entry `q` of a `usize` vector (0 outside). -/
def ov (off : alloc.vec.Vec Usize) (q : Nat) : Nat := (off.val.getD q 0#usize).val

/-- The table of `rc_build` after the ids below `r`. -/
structure RcInv (S : Nat → List Nat) (N r : Nat) (off : alloc.vec.Vec Usize)
    (data : alloc.vec.Vec U32) : Prop where
  len : off.val.length = r + 1
  last : ov off r = data.val.length
  mono : ∀ q, q < r → ov off q ≤ ov off (q + 1)
  wid : ∀ q, q < r → ov off (q + 1) ≤ ov off q + N
  seg : ∀ q, q < r → ∀ x,
    x ∈ vals (data.val.slice (ov off q) (ov off (q + 1))) ↔ x = q ∨ Reach S q x
  bnd : data.val.length ≤ r * N

theorem rc_chain {S : Nat → List Nat} {N r : Nat} {off : alloc.vec.Vec Usize}
    {data : alloc.vec.Vec U32} (hI : RcInv S N r off data) :
    ∀ j, j ≤ r → ov off j ≤ data.val.length := by
  intro j hj
  induction h : r - j generalizing j with
  | zero => rw [show j = r by omega, hI.last]
  | succ m ih => exact (hI.mono j (by omega)).trans (ih (j + 1) (by omega) (by omega))

theorem slice_append_left {α : Type} (l m : List α) (a b : Nat) (hb : b ≤ l.length) :
    (l ++ m).slice a b = l.slice a b := by
  unfold List.slice
  by_cases ha : a ≤ l.length
  · rw [List.drop_append_of_le_length ha, List.take_append_of_le_length (by simp; omega)]
  · rw [show b - a = 0 by omega]; simp

theorem slice_append_right {α : Type} (l m : List α) :
    (l ++ m).slice l.length (l ++ m).length = m := by
  unfold List.slice
  simp

theorem ov_snoc (off : alloc.vec.Vec Usize) (x : Usize) (q : Nat) (hq : q < off.val.length) :
    ((off.val ++ [x]).getD q 0#usize).val = ov off q := by
  unfold ov
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hq, List.getElem_append_left]

theorem ov_snoc_last (off : alloc.vec.Vec Usize) (x : Usize) :
    ((off.val ++ [x]).getD off.val.length 0#usize).val = x.val := by
  simp

/-- The copy of `out[i..k]` onto `data`. -/
theorem copy_loop_spec (out data : alloc.vec.Vec U32) (k i : Usize) (hk : k.val ≤ out.val.length)
    (hi : i.val ≤ k.val) (hm : data.val.length + (k.val - i.val) ≤ Usize.max) :
    WP.spec (rolecore.rc_build_loop0_loop0 out data k i) fun d =>
      d.val = data.val ++ (out.val.take k.val).drop i.val := by
  unfold rolecore.rc_build_loop0_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => k.val - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.2.val ≤ k.val ∧
      p.1.val.length + (k.val - p.2.val) = data.val.length + (k.val - i.val) ∧
      p.1.val ++ (out.val.take k.val).drop p.2.val = data.val ++ (out.val.take k.val).drop i.val)
  · rintro ⟨d, j⟩ ⟨hj, hl, hv⟩
    simp only at hj hl hv ⊢
    unfold rolecore.rc_build_loop0_loop0.body
    by_cases hlt : j < k
    · have hlt' : j.val < k.val := hlt
      rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec out j (by
        show j.val < out.val.length; omega))
      rintro x rfl
      apply WP.spec_bind (alloc.vec.Vec.push_spec d _ (by omega))
      rintro d' hd'
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; scalar_tac))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by rw [hd']; simp; omega, ?_⟩, by omega⟩
      rw [← hv, hd', hj', List.drop_eq_getElem_cons (show j.val < (out.val.take k.val).length by
        simp; omega)]
      simp
    · have : ¬ j.val < k.val := hlt
      rw [if_neg hlt, WP.spec_ok]
      have hjk : j.val = k.val := by omega
      rw [← hv, hjk]
      simp
  · exact ⟨hi, rfl, rfl⟩

variable {S : Nat → List Nat} {N : Nat}

theorem rc_loop_spec (g : alloc.vec.Vec (alloc.vec.Vec U32))
    (hG : GraphOK alloc.vec.VecVecU32.Insts.FlatcoreFlatcoreFlatGraph g N S)
    (hE : edges S N + N ≤ Usize.max) (hN : N ≤ U32.max + 1) (hNN : N * N + 1 ≤ Usize.max)
    (seen : Slice U32) (stack out : alloc.vec.Vec U32) (n : Usize) (hn : n.val = N)
    (off : alloc.vec.Vec Usize) (data : alloc.vec.Vec U32) (gen : U32) (r : Usize)
    (hs : seen.length = N) (hle : MarksLe seen gen) (hr : r.val ≤ N)
    (hI : RcInv S N r.val off data) :
    WP.spec (rolecore.rc_build_loop0 g seen stack out n off data gen r) fun p =>
      RcInv S N N p.2.2.2.1 p.2.2.2.2 := by
  unfold rolecore.rc_build_loop0
  apply loop.spec_decr_nat
    (fun p : Slice U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32 × U32 × Usize => N - p.2.2.2.2.2.2.val)
    (fun p : Slice U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32 × U32 × Usize =>
      p.1.length = N ∧ MarksLe p.1 p.2.2.2.2.2.1 ∧ p.2.2.2.2.2.2.val ≤ N ∧
      RcInv S N p.2.2.2.2.2.2.val p.2.2.2.1 p.2.2.2.2.1)
  · rintro ⟨seen, stack, out, off, data, gen, r⟩ ⟨hs, hle, hr, hI⟩
    simp only at hs hle hr hI ⊢
    unfold rolecore.rc_build_loop0.body
    by_cases hlt : r < n
    · have hlt' : r.val < N := by have : r.val < n.val := hlt; omega
      rw [if_pos hlt]
      apply WP.spec_bind (UScalar.cast_inBounds_spec .U32 r (by scalar_tac))
      rintro i hi
      have hiv : i.val = r.val := by rw [hi]; try rfl
      apply WP.spec_bind (reach_row_spec hG hE i (by omega) seen hs gen hle stack out)
      rintro ⟨⟨next, k⟩, seen1, stack1, out1⟩ ⟨hs1, hle1, -, hk, hnd, hmem⟩
      simp only at hs1 hle1 hk hnd hmem
      -- the row has at most N - 1 entries
      have hk1 : k.val + 1 ≤ N := by
        have hl := nodup_len_le hnd (show i.val < N by omega) (fun x hx => by
          have := (hmem x).mp hx
          exact ⟨reach_lt hG.bnd (by omega) this.2, this.1⟩)
        have : (vals (out1.val.take k.val)).length = k.val := by
          simp [vals]; omega
        omega
      have hrN : r.val * N + N ≤ N * N := by
        have := Nat.mul_le_mul_right N (show r.val + 1 ≤ N by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hdl := hI.bnd
      apply WP.spec_bind (UScalar.cast_inBounds_spec .U32 r (by scalar_tac))
      rintro i1 hi1
      have hi1v : i1.val = r.val := by rw [hi1]; try rfl
      apply WP.spec_bind (alloc.vec.Vec.push_spec data i1 (by omega))
      rintro data1 hd1
      apply WP.spec_bind (copy_loop_spec out1 data1 k 0#usize hk (by simp) (by
        rw [hd1]; simp; omega))
      rintro data2 hd2
      apply WP.spec_bind (alloc.vec.Vec.push_spec off (alloc.vec.Vec.len data2) (by
        rw [hI.len]; omega))
      rintro off1 ho1
      apply WP.spec_bind (Usize.add_spec (x := r) (y := 1#usize) (by simp; omega))
      rintro r' hr'
      replace hr' : r'.val = r.val + 1 := by simpa using hr'
      rw [WP.spec_ok]
      simp only
      have hd2' : data2.val = data.val ++ i1 :: out1.val.take k.val := by
        rw [hd2, hd1]; simp
      have hk' : k.val ≤ out1.val.length := hk
      have hd2l : data2.val.length = data.val.length + 1 + k.val := by
        rw [hd2']; simp; omega
      have hol : off.val.length = r.val + 1 := hI.len
      have hov : ∀ q, q ≤ r.val → ov off1 q = ov off q := by
        intro q hq; unfold ov; rw [ho1]; exact ov_snoc off _ q (by omega)
      have hovl : ov off1 (r.val + 1) = data2.val.length := by
        unfold ov; rw [ho1, ← hol, ov_snoc_last, alloc.vec.Vec.len_val]
      have hch := rc_chain hI
      refine ⟨⟨hs1, hle1, by omega, ?_⟩, by omega⟩
      rw [hr']
      refine ⟨by rw [ho1]; simp [hol], hovl, fun q hq => ?_, fun q hq => ?_, fun q hq x => ?_, ?_⟩
      · by_cases hqr : q < r.val
        · rw [hov q (by omega), hov (q + 1) (by omega)]; exact hI.mono q hqr
        · rw [show q = r.val by omega, hov _ (le_refl _), hovl, hI.last]; omega
      · by_cases hqr : q < r.val
        · rw [hov q (by omega), hov (q + 1) (by omega)]; exact hI.wid q hqr
        · rw [show q = r.val by omega, hov _ (le_refl _), hovl, hI.last]; omega
      · by_cases hqr : q < r.val
        · rw [hov q (by omega), hov (q + 1) (by omega), hd2',
            slice_append_left _ _ _ _ (hch (q + 1) (by omega))]
          exact hI.seg q hqr x
        · have hq : q = r.val := by omega
          subst hq
          rw [hov _ (le_refl _), hovl, hI.last]
          have hsl : data2.val.slice data.val.length data2.val.length = i1 :: out1.val.take k.val := by
            rw [hd2']; exact slice_append_right _ _
          rw [hsl, vals_cons, List.mem_cons, hmem, hi1v, hiv]
          constructor
          · rintro (h | ⟨-, h⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · by_cases hx : x = r.val
              · exact Or.inl hx
              · exact Or.inr ⟨hx, h⟩
      · rw [hd2l, Nat.add_mul, Nat.one_mul]; omega
    · have : ¬ r.val < N := by intro h; apply hlt; show r.val < n.val; omega
      rw [if_neg hlt, WP.spec_ok]
      simp only
      have hrN : r.val = N := by omega
      rw [hrN] at hI
      exact hI
  · exact ⟨hs, hle, hr, hI⟩

theorem marksLe_max (seen : Slice U32) : MarksLe seen core.num.U32.MAX := by
  intro v x _
  have hmv : (core.num.U32.MAX).val = 4294967295 := by
    simp [core.num.U32.MAX, U32.rMax, U32.max_eq]
  rw [hmv]
  have := x.hBounds
  simp [U32.max_eq] at *
  scalar_tac

/-- **`rc_build`.** On the NF6 graph of `S`, the table holds for every id
`r < N` a segment with exactly `r` and the ids strictly reachable from `r`. -/
theorem rc_build_spec (g : alloc.vec.Vec (alloc.vec.Vec U32))
    (hG : GraphOK alloc.vec.VecVecU32.Insts.FlatcoreFlatcoreFlatGraph g N S)
    (hE : edges S N + N ≤ Usize.max) (hN : N ≤ U32.max + 1) (hNN : N * N + 1 ≤ Usize.max)
    (seen : Slice U32) (hs : seen.length = N) (stack out : alloc.vec.Vec U32) :
    WP.spec (rolecore.rc_build g seen stack out) fun p => RcInv S N N p.1.off p.1.data := by
  unfold rolecore.rc_build
  apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize (by simp; scalar_tac))
  rintro off hoff
  apply WP.spec_bind (rc_loop_spec g hG hE hN hNN seen stack out (Slice.len seen)
    (by rw [Slice.len_val]; exact hs) off (alloc.vec.Vec.new U32) core.num.U32.MAX 0#usize hs
    (marksLe_max seen) (by simp) ⟨by rw [hoff]; simp, by unfold ov; rw [hoff]; simp,
      fun q h => absurd h (by simp), fun q h => absurd h (by simp), fun q h => absurd h (by simp),
      by simp⟩)
  rintro ⟨seen1, stack1, out1, off1, data1⟩ hI
  show WP.spec (ok (rolecore.RoleClosure.mk off1 data1, seen1, stack1, out1)) _
  rw [WP.spec_ok]
  exact hI

theorem vec_range_spec' {β : Type} (v : alloc.vec.Vec β) (a b : Usize) (h0 : a.val ≤ b.val)
    (h1 : b.val ≤ v.val.length) :
    WP.spec (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice β) v
      { start := a, «end» := b }) fun s => s.val = v.val.slice a.val b.val := by
  apply WP.spec_mono (alloc.vec.Vec.index_Range_spec v _ h0 h1)
  intro s hs; exact hs.1

/-- **`rc_supers`.** -/
theorem rc_supers_spec (rc : rolecore.RoleClosure) (hI : RcInv S N N rc.off rc.data) (r : U32) :
    WP.spec (rolecore.rc_supers rc r) fun s =>
      (r.val < N → ∀ x, x ∈ vals s.val ↔ x = r.val ∨ Reach S r.val x) ∧
      (¬ r.val < N → s.val = []) ∧ s.val.length ≤ N := by
  unfold rolecore.rc_supers
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize r (by scalar_tac))
  rintro k hk
  have hkv : k.val = r.val := by rw [hk]; try rfl
  have hol := hI.len
  have hch := rc_chain hI
  have hlv : (alloc.vec.Vec.len rc.off).val = N + 1 := by
    rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
  apply WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len rc.off) (y := 1#usize) (by simp; omega))
  rintro m hm
  replace hm : m.val = N := by
    have h1 : m.val = (alloc.vec.Vec.len rc.off).val - (1#usize).val := hm.1
    rw [hlv] at h1; simpa using h1
  by_cases hlt : k < m
  · have hlt' : r.val < N := by have : k.val < m.val := hlt; omega
    rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec rc.off k (by
      show k.val < rc.off.val.length; omega))
    rintro a rfl
    apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; scalar_tac))
    rintro i hi
    replace hi : i.val = k.val + 1 := by simpa using hi
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec rc.off i (by
      show i.val < rc.off.val.length; omega))
    rintro b rfl
    have hav : (rc.off.val[k.val]'(by omega)).val = ov rc.off r.val := by
      unfold ov; rw [List.getD_eq_getElem _ _ (by omega)]; simp only [hkv]
    have hbv : (rc.off.val[i.val]'(by omega)).val = ov rc.off (r.val + 1) := by
      unfold ov; rw [List.getD_eq_getElem _ _ (by omega)]; simp only [hi, hkv]
    apply WP.spec_mono (vec_range_spec' rc.data _ _ (by rw [hav, hbv]; exact hI.mono _ hlt')
      (by rw [hbv]; exact hch _ (by omega)))
    intro s hs
    rw [hs, hav, hbv]
    refine ⟨fun _ x => hI.seg _ hlt' x, fun h => absurd hlt' h, ?_⟩
    rw [List.slice_length]
    have := hI.wid _ hlt'
    omega
  · have hge : ¬ r.val < N := by
      intro h; apply hlt; show k.val < m.val; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec' rc.data 0#usize 0#usize (by simp) (by simp))
    intro s hs
    rw [hs]
    refine ⟨fun h => absurd h hge, fun _ => by simp [List.slice], by simp [List.slice]⟩

theorem refl_inner_spec (s : Slice U32) (v : alloc.vec.Vec U32) (j : Usize)
    (hj : j.val ≤ s.val.length) (hm : v.val.length + (s.val.length - j.val) ≤ Usize.max) :
    WP.spec (rolecore.rc_reflexive_loop0_loop0 v s j) fun w => w.val = v.val ++ s.val.drop j.val := by
  unfold rolecore.rc_reflexive_loop0_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => s.val.length - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.2.val ≤ s.val.length ∧
      p.1.val.length + (s.val.length - p.2.val) = v.val.length + (s.val.length - j.val) ∧
      p.1.val ++ s.val.drop p.2.val = v.val ++ s.val.drop j.val)
  · rintro ⟨w, i⟩ ⟨hi, hl, hv⟩
    simp only at hi hl hv ⊢
    unfold rolecore.rc_reflexive_loop0_loop0.body
    by_cases hlt : i < Slice.len s
    · have hlt' : i.val < s.val.length := by
        have : i.val < (Slice.len s).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec s i hlt')
      rintro x rfl
      apply WP.spec_bind (alloc.vec.Vec.push_spec w _ (by omega))
      rintro w' hw'
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by rw [hw']; simp; omega, ?_⟩, by omega⟩
      rw [← hv, hw', hi', List.drop_eq_getElem_cons hlt']
      simp
    · have hge : ¬ i.val < s.val.length := by
        intro h; apply hlt; show i.val < (Slice.len s).val; rwa [Slice.len_val]
      rw [if_neg hlt, WP.spec_ok]
      rw [← hv, show i.val = s.val.length by omega]
      simp
  · exact ⟨hj, rfl, rfl⟩

/-- **`rc_reflexive`.** The list holds exactly the ids reachable in zero or
more steps from a listed id below `N`. -/
theorem rc_reflexive_spec (rc : rolecore.RoleClosure) (hI : RcInv S N N rc.off rc.data)
    (refl : Slice U32) (hm : refl.val.length * N ≤ Usize.max) :
    WP.spec (rolecore.rc_reflexive rc refl) fun v =>
      ∀ x, x ∈ vals v.val ↔ ∃ r0 ∈ refl.val, r0.val < N ∧ (x = r0.val ∨ Reach S r0.val x) := by
  unfold rolecore.rc_reflexive rolecore.rc_reflexive_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => refl.val.length - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.2.val ≤ refl.val.length ∧
      p.1.val.length ≤ p.2.val * N ∧
      ∀ x, x ∈ vals p.1.val ↔ ∃ r0 ∈ refl.val.take p.2.val, r0.val < N ∧
        (x = r0.val ∨ Reach S r0.val x))
  · rintro ⟨v, i⟩ ⟨hi, hl, hv⟩
    simp only at hi hl hv ⊢
    unfold rolecore.rc_reflexive_loop0.body
    by_cases hlt : i < Slice.len refl
    · have hlt' : i.val < refl.val.length := by
        have : i.val < (Slice.len refl).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec refl i hlt')
      rintro r0 rfl
      apply WP.spec_bind (rc_supers_spec rc hI _)
      rintro s ⟨hs1, hs2, hs3⟩
      have hbnd : (i.val + 1) * N ≤ refl.val.length * N := Nat.mul_le_mul_right N (by omega)
      apply WP.spec_bind (refl_inner_spec s v 0#usize (by simp) (by
        simp; rw [Nat.add_mul, Nat.one_mul] at hbnd; omega))
      rintro w hw
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by rw [hw, hi']; simp [Nat.add_mul]; omega, fun x => ?_⟩, by omega⟩
      rw [hw, hi', take_succ_of_lt _ _ hlt']
      simp only [List.drop_zero, vals_append, List.mem_append, hv, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro (⟨r1, hr1, h⟩ | h)
        · exact ⟨r1, Or.inl hr1, h⟩
        · by_cases hlt2 : (refl.val[i.val]).val < N
          · exact ⟨_, Or.inr rfl, hlt2, (hs1 hlt2 x).mp h⟩
          · rw [hs2 hlt2] at h; simp at h
      · rintro ⟨r1, (hr1 | rfl), h⟩
        · exact Or.inl ⟨r1, hr1, h⟩
        · exact Or.inr ((hs1 h.1 x).mpr h.2)
    · have hge : ¬ i.val < refl.val.length := by
        intro h; apply hlt; show i.val < (Slice.len refl).val; rwa [Slice.len_val]
      rw [if_neg hlt, WP.spec_ok]
      intro x
      rw [hv, show i.val = refl.val.length by omega, List.take_length]
  · exact ⟨by simp, by simp, fun x => by simp [vals]⟩

end FlatCore
