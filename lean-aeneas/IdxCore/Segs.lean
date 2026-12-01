import IdxCore.Placed

/-!
# Segments of the two-pass table

From `Placed` of both passes and `ItemsOK`: the segment of key `3·d`
(`3·d + 1`, `3·d + 2`) of the pair table holds exactly the NF2 candidates
(NF3 edges, NF4 axioms) of `d`, the NF2 segment sorted by partner.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- An axiom triple `(x, y, z)` of a slice. -/
def Tr (nf : Slice (Array U32 3#usize)) (x y z : Nat) : Prop :=
  ∃ a ∈ nf.val, g3 a 0 = x ∧ g3 a 1 = y ∧ g3 a 2 = z

/-- The two entries of a pair. -/
def p0 (x : Array U32 2#usize) : Nat := (x.val.getD 0 0#u32).val
def p1 (x : Array U32 2#usize) : Nat := (x.val.getD 1 0#u32).val

/-- The pair an item is written as. -/
def pj (it : It) : Array U32 2#usize := Array.make 2#usize [c2 it, c3 it]

theorem p0_pj (it : It) : p0 (pj it) = (c2 it).val := rfl
theorem p1_pj (it : It) : p1 (pj it) = (c3 it).val := rfl

theorem arr2_ext (x y : Array U32 2#usize) (h0 : p0 x = p0 y) (h1 : p1 x = p1 y) : x = y := by
  apply Aeneas.Std.Array.ext
  have hx := Array.length_eq x
  have hy := Array.length_eq y
  match hlx : x.val, hly : y.val with
  | [a, b], [c, d] =>
      simp only [p0, p1, hlx, hly, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      rw [UScalar.eq_of_val_eq h0, UScalar.eq_of_val_eq h1]
  | [], _ => rw [hlx] at hx; simp at hx
  | [_], _ => rw [hlx] at hx; simp at hx
  | _ :: _ :: _ :: _, _ => rw [hlx] at hx; simp at hx
  | _, [] => rw [hly] at hy; simp at hy
  | _, [_] => rw [hly] at hy; simp at hy
  | _, _ :: _ :: _ :: _ => rw [hly] at hy; simp at hy

/-- The item at an output position, through its segment. -/
theorem placed_at {O β : Type} {Vf : O → List β} {o : O} {proj : It → β} {L : List It} {c W : Nat}
    (hP : Placed Vf proj L c W o) (hk : ∀ it ∈ L, ky it c < W) {p : Nat}
    (hp : p < (Vf o).length) :
    ∃ k j, k < W ∧ cntLt L c k ≤ p ∧ p < cntLt L c (k + 1) ∧ j < L.length ∧ kyAt L c j = k ∧
      (Vf o)[p]? = (L[j]?).map proj := by
  have hW : cntLt L c W = L.length := cntLt_all L c W hk
  have hlen := hP.len
  obtain ⟨k, hkW, hk1, hk2⟩ := seg_exists (cntLt L c) (fun k => cntLt_mono L c (by omega)) p W
    (by rw [cntLt_zero]; omega) (by rw [hW]; omega)
  obtain ⟨j, hj, hkj, hv⟩ := placed_key hP hkW hk1 hk2
  exact ⟨k, j, hkW, hk1, hk2, hj, hkj, hv⟩

/-- Pass 1 output is sorted by the sort column. -/
theorem placed_sorted {O : Type} {Vf : O → List It} {o : O} {L : List It} {c W : Nat}
    (hP : Placed Vf id L c W o) (hk : ∀ it ∈ L, ky it c < W) {i j : Nat} (hij : i < j)
    (hj : j < (Vf o).length) :
    ky ((Vf o)[i]'(by omega)) c ≤ ky ((Vf o)[j]'hj) c := by
  obtain ⟨k, a, hkW, h1, h2, ha, hka, hva⟩ := placed_at hP hk (show i < (Vf o).length by omega)
  obtain ⟨k', b, hkW', h1', h2', hb, hkb, hvb⟩ := placed_at hP hk hj
  have ei : (Vf o)[i]'(by omega) = L[a] := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ha] at hva
    simpa using hva
  have ej : (Vf o)[j]'hj = L[b] := by
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hb] at hvb
    simpa using hvb
  rw [ei, ej, ← kyAt_get _ _ _ ha, ← kyAt_get _ _ _ hb, hka, hkb]
  by_contra hlt
  have := cntLt_mono L c (show k' + 1 ≤ k by omega)
  omega

/-- The segment of key `k` holds exactly the projections of the items with key `k`. -/
theorem seg_mem {O β : Type} {Vf : O → List β} {o : O} {proj : It → β} {S : List It} {c W : Nat}
    (hP : Placed Vf proj S c W o) {k : Nat} (hkW : k < W) (x : β) :
    (∃ p, cntLt S c k ≤ p ∧ p < cntLt S c (k + 1) ∧ (Vf o)[p]? = some x) ↔
      ∃ it ∈ S, ky it c = k ∧ proj it = x := by
  obtain ⟨σ, hs1, hs2, -⟩ := hP.sig
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    obtain ⟨a1, a2, a3⟩ := hs1 k hkW p h1 h2
    rw [List.getElem?_eq_getElem a1] at a3
    rw [h3] at a3
    simp only [Option.map_some, Option.some.injEq] at a3
    exact ⟨S[σ p], List.getElem_mem _, by rw [← kyAt_get _ _ _ a1, a2], a3.symm⟩
  · rintro ⟨it, hit, hk, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
    have hkj : kyAt S c j = k := by rw [kyAt_get _ _ _ hj, hk]
    obtain ⟨p, b1, b2, b3⟩ := hs2 j hj
    rw [hkj] at b1 b2
    obtain ⟨-, -, a3⟩ := hs1 k hkW p b1 b2
    refine ⟨p, b1, b2, ?_⟩
    rw [a3, b3, List.getElem?_eq_getElem hj]; rfl

/-- Positions in one segment come from items in input order. -/
theorem seg_order {O β : Type} {Vf : O → List β} {o : O} {proj : It → β} {S : List It} {c W : Nat}
    (hP : Placed Vf proj S c W o) {k : Nat} (hkW : k < W) {p q : Nat}
    (h1 : cntLt S c k ≤ p) (hpq : p < q) (h3 : q < cntLt S c (k + 1)) :
    ∃ a b, ∃ ha : a < S.length, ∃ hb : b < S.length, a < b ∧
      (Vf o)[p]? = some (proj S[a]) ∧ (Vf o)[q]? = some (proj S[b]) ∧
      ky S[a] c = k ∧ ky S[b] c = k := by
  obtain ⟨σ, hs1, -, hs3⟩ := hP.sig
  obtain ⟨a1, a2, a3⟩ := hs1 k hkW p h1 (by omega)
  obtain ⟨b1, b2, b3⟩ := hs1 k hkW q (by omega) h3
  refine ⟨σ p, σ q, a1, b1, hs3 k hkW p q h1 hpq h3, ?_, ?_, ?_, ?_⟩
  · rw [a3, List.getElem?_eq_getElem a1]; rfl
  · rw [b3, List.getElem?_eq_getElem b1]; rfl
  · rw [← kyAt_get _ _ _ a1, a2]
  · rw [← kyAt_get _ _ _ b1, b2]

end IdxCore
