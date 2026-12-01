import NfCore.ClassifySpec
import NfCore.Final

/-!
# The output lists of `nfcore` read as numbers; the `NfAux` contract

`absO o` is the `Ab` of the Rust vectors of `o` (column order of
`engine/src/nfcore.rs`); `tot o` the sum of the lengths of its fourteen
vectors (the vector-length bound: `Vec::push` fails at `usize::MAX`).
`AuxOK inst A`: the string layer's `nf_sort` returns a permutation of its
argument and `nf_aux` returns `A prefix` (the contract of `NfNames`).
`chain_spec`: `nf_chain` appends the NF2 chain `chain A p t` of a
permutation `p` of the body's concepts.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

def h2 (a : Array U32 2#usize) : Nat × Nat := ((a.val.getD 0 0#u32).val, (a.val.getD 1 0#u32).val)
def h3 (a : Array U32 3#usize) : T3 :=
  ((a.val.getD 0 0#u32).val, (a.val.getD 1 0#u32).val, (a.val.getD 2 0#u32).val)

theorem h2_make (x y : U32) : h2 (Array.make 2#usize [x, y]) = (x.val, y.val) := rfl
theorem h3_make (x y z : U32) : h3 (Array.make 3#usize [x, y, z]) = (x.val, y.val, z.val) := rfl

/-- The lists `nf_emit` writes, as numbers. -/
def absO (o : NfOut) : Ab where
  nf1 := o.nf1.val.map h2
  nf2 := o.nf2.val.map h3
  nf4 := o.nf4.val.map h3
  nf5 := o.nf5.val.map (·.val)
  nf6 := o.nf6.val.map h2
  nf7 := o.nf7.val.map h3
  refl := o.refl.val.map (·.val)
  roles := o.roles.val.map h3
  fills := o.fills.val.map h3

/-- The total length of the fourteen vectors. -/
def tot (o : NfOut) : Nat :=
  o.nf1.val.length + o.nf2.val.length + o.nf3.val.length + o.nf4.val.length +
  o.nf5.val.length + o.nf6.val.length + o.nf7.val.length + o.refl.val.length +
  o.roles.val.length + o.fills.val.length + o.res.val.length + o.cn.val.length +
  o.rn.val.length + o.sk.val.length

theorem ab_ext {x y : Ab} (h1 : x.nf1 = y.nf1) (h2 : x.nf2 = y.nf2) (h4 : x.nf4 = y.nf4)
    (h5 : x.nf5 = y.nf5) (h6 : x.nf6 = y.nf6) (h7 : x.nf7 = y.nf7) (hr : x.refl = y.refl)
    (hro : x.roles = y.roles) (hf : x.fills = y.fills) : x = y := by
  cases x; cases y; simp_all

theorem app_empty (x : Ab) : x.app {} = x := by
  apply ab_ext <;> simp [Ab.app]

theorem empty_app (x : Ab) : Ab.app {} x = x := by
  apply ab_ext <;> simp [Ab.app]

theorem app_assoc (x y z : Ab) : (x.app y).app z = x.app (y.app z) := by
  apply ab_ext <;> simp [Ab.app]

theorem sum_append (xs ys : List Ab) : Ab.sum (xs ++ ys) = (Ab.sum xs).app (Ab.sum ys) := by
  induction xs with
  | nil => simp [Ab.sum, empty_app]
  | cons d ds ih => simp [Ab.sum, ih, app_assoc]

theorem sum_snoc (xs : List Ab) (d : Ab) : Ab.sum (xs ++ [d]) = (Ab.sum xs).app d := by
  rw [sum_append]; simp [Ab.sum, app_empty]

/-- The contract of the string layer (`elcomplete::NfNames`). -/
structure AuxOK {S : Type} (inst : NfAux S) (A : List Nat → Nat) : Prop where
  sort : ∀ s v, WP.spec (inst.nf_sort s v) fun r => r.2.val.Perm v.val
  aux : ∀ s p, WP.spec (inst.nf_aux s p) fun r => r.1.val = A (p.val.map (·.val))

/-! ### Small facts -/

theorem seg_snoc {α : Type} (l : List α) (lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi < l.length) :
    seg l lo (hi + 1) = seg l lo hi ++ [l[hi]] := by
  unfold seg
  have : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [this, List.take_succ]
  congr
  rw [List.getElem?_drop, show lo + (hi - lo) = hi by omega, List.getElem?_eq_getElem h2]
  rfl

theorem seg_self {α : Type} (l : List α) (lo : Nat) : seg l lo lo = [] := by simp [seg]

theorem seg_length {α : Type} (l : List α) (lo hi : Nat) (h : hi ≤ l.length) :
    (seg l lo hi).length = hi - lo := by
  simp [seg]; omega

def gl1 (a : At) : U32 := a.val.getD 1 0#u32

theorem a8_get1 (a : At) : Array.index_usize a 1#usize ⦃ x => x = gl1 a ⦄ := by
  have hl : (1#usize).val < a.length := by have := a.property; simp [Array.length] at *
  apply WP.spec_mono (Array.index_usize_spec a 1#usize hl)
  intro x hx; rw [hx, gl1, List.getD_eq_getElem]; rfl

theorem bodyIds_eq (atoms : List At) (b0 b1 : Nat) :
    bodyIds atoms b0 b1 = ((seg atoms b0 b1).map gl1).map (·.val) := by
  simp [bodyIds, gl1, g, Function.comp_def]

/-! ### `nf_chain` -/

theorem chain_loop0_spec (atoms : Slice At) (b1 : Usize) (buf : alloc.vec.Vec U32) (i : Usize)
    (hib : i.val ≤ b1.val) (hb : b1.val ≤ atoms.val.length)
    (hcap : buf.val.length + (b1.val - i.val) ≤ Usize.max) :
    nf_chain_loop0 atoms b1 buf i ⦃ r => r.val = buf.val ++ (seg atoms.val i.val b1.val).map gl1 ⦄ := by
  unfold nf_chain_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => b1.val - p.2.val)
    (fun p => i.val ≤ p.2.val ∧ p.2.val ≤ b1.val ∧
      p.1.val = buf.val ++ (seg atoms.val i.val p.2.val).map gl1)
  · rintro ⟨bf, j⟩ ⟨hij, hjb, hbf⟩
    unfold nf_chain_loop0.body
    simp only at hij hjb hbf ⊢
    by_cases hlt : j < b1
    · rw [if_pos hlt]
      have hlt' : j.val < b1.val := hlt
      apply WP.spec_bind (Slice.index_usize_spec atoms j (show j.val < atoms.val.length by omega))
      rintro a ha
      apply WP.spec_bind (a8_get1 a)
      rintro x hx
      have hbl : bf.val.length < Usize.max := by
        rw [hbf, List.length_append, List.length_map, seg_length _ _ _ (by omega)]; omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec bf x hbl)
      rintro bf1 hbf1
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rintro j1 hj1
      rw [WP.spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1
      simp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hbf1, hj1', seg_snoc _ _ _ hij (by omega), hbf, hx, ha]
      simp
    · rw [if_neg hlt, WP.spec_ok]
      have : j.val = b1.val := by have : ¬ j.val < b1.val := hlt; omega
      rw [← this]; exact hbf
  · exact ⟨le_refl _, hib, by simp [seg_self]⟩

theorem chainGo_step (A : List Nat → Nat) (p : List Nat) (j : Nat) (acc t : Nat)
    (hj : j + 1 < p.length) :
    chainGo A (p.take j) acc (p.drop j) t =
      (acc, p[j]'(by omega), A (p.take (j + 1))) ::
        chainGo A (p.take (j + 1)) (A (p.take (j + 1))) (p.drop (j + 1)) t := by
  have hd : p.drop j = p[j]'(by omega) :: p[j + 1]'hj :: p.drop (j + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
  have hd1 : p.drop (j + 1) = p[j + 1]'hj :: p.drop (j + 2) := List.drop_eq_getElem_cons hj
  rw [hd, hd1, chainGo, List.take_succ, List.getElem?_eq_getElem (by omega)]
  rfl

theorem chainGo_last (A : List Nat → Nat) (p : List Nat) (acc t n : Nat) (hn : n + 1 = p.length) :
    chainGo A (p.take n) acc (p.drop n) t = [(acc, p[n]'(by omega), t)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), chainGo]

theorem chain_start (A : List Nat → Nat) (p : List Nat) (t : Nat) (hk : 1 ≤ p.length) :
    chain A p t = chainGo A (p.take 1) (p[0]'(by omega)) (p.drop 1) t := by
  cases p with
  | nil => simp at hk
  | cons p0 tl => simp [chain]

/-- The chain loop's invariant: `out'` is `out` with entries appended to
`nf2` and `cn`; `L` the chain entries so far. -/
structure CInv (A : List Nat → Nat) (out : NfOut) (p : List Nat) (t : Nat)
    (out' : NfOut) (acc : Nat) (j : Nat) : Prop where
  j1 : 1 ≤ j
  jk : j + 1 ≤ p.length
  shape : out' = { out with nf2 := out'.nf2, cn := out'.cn }
  nf2 : ∃ L, out'.nf2.val.map h3 = out.nf2.val.map h3 ++ L ∧
    L ++ chainGo A (p.take j) acc (p.drop j) t = chain A p t
  len2 : out'.nf2.val.length = out.nf2.val.length + (j - 1)
  len3 : out'.cn.val.length = out.cn.val.length + 3 * (j - 1)

theorem chain_loop1_spec {S : Type} (inst : NfAux S) (A : List Nat → Nat) (hA : AuxOK inst A)
    (buf : alloc.vec.Vec U32) (t : Nat) (out : NfOut) (k : Usize) (hk : k.val = buf.val.length)
    (hcap : tot out + 4 * buf.val.length ≤ Usize.max)
    (out0 : NfOut) (s : S) (acc : U32) (j : Usize)
    (hI : CInv A out (buf.val.map (·.val)) t out0 acc.val j.val) :
    nf_chain_loop1 inst out0 s buf k acc j ⦃ r =>
      CInv A out (buf.val.map (·.val)) t r.1 r.2.2.val (buf.val.length - 1) ⦄ := by
  unfold nf_chain_loop1
  apply loop.spec_decr_nat (fun q : NfOut × S × U32 × Usize => buf.val.length - q.2.2.2.val)
    (fun q => CInv A out (buf.val.map (·.val)) t q.1 q.2.2.1.val q.2.2.2.val)
  · rintro ⟨o, sa, ac, jj⟩ hI
    simp only at hI ⊢
    unfold nf_chain_loop1.body
    have hl := hI.jk
    simp only [List.length_map] at hl
    apply WP.spec_bind (Usize.add_spec (x := jj) (y := 1#usize) (by scalar_tac))
    rintro i hi
    have hi' : i.val = jj.val + 1 := by simpa using hi
    by_cases hlt : i < k
    · rw [if_pos hlt]
      have hlt' : jj.val + 1 < buf.val.length := by
        have : i.val < k.val := hlt
        omega
      apply WP.spec_bind (alloc.vec.Vec.index_Range_spec buf { start := 0#usize, «end» := i }
        (by simp) (by simp; omega))
      rintro sl ⟨hsl, _⟩
      apply WP.spec_bind (hA.aux sa sl)
      rintro ⟨sup, sa1⟩ hsup
      simp only at hsup
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec buf jj (show jj.val < buf.val.length by omega))
      rintro b hb
      have h2 := hI.len2
      have h3 := hI.len3
      have hj1 := hI.j1
      have hsh := hI.shape
      have htot : tot o = tot out + (jj.val - 1) + 3 * (jj.val - 1) := by
        rw [hsh]; simp only [tot]; rw [h2, h3]; omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec o.nf2 _ (by unfold tot at htot hcap; omega))
      rintro v hv
      apply WP.spec_bind (alloc.vec.Vec.push_spec o.cn _ (by unfold tot at htot hcap; omega))
      rintro v1 hv1
      apply WP.spec_bind (alloc.vec.Vec.push_spec v1 _ (by rw [hv1]; simp; unfold tot at htot hcap; omega))
      rintro v2 hv2
      apply WP.spec_bind (alloc.vec.Vec.push_spec v2 _ (by rw [hv2, hv1]; simp; unfold tot at htot hcap; omega))
      rintro v3 hv3
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by simp; omega, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hsh]
      · obtain ⟨L, hL1, hL2⟩ := hI.nf2
        have hsv : sl.val.map (·.val) = (buf.val.map (·.val)).take (jj.val + 1) := by
          rw [hsl, hi']; simp [List.slice, List.map_take]
        refine ⟨L ++ [(ac.val, b.val, sup.val)], ?_, ?_⟩
        · rw [hv]; simp [hL1, h3_make]
        · rw [← hL2, hi', chainGo_step A _ jj.val ac.val t (by simp; omega)]
          simp [hb, hsup, hsv]
      · rw [hv]; simp only [List.length_append, List.length_singleton, h2]; omega
      · rw [hv3, hv2, hv1]; simp only [List.length_append, List.length_singleton, h3]; omega
    · rw [if_neg hlt, WP.spec_ok]
      have : jj.val = buf.val.length - 1 := by
        have : ¬ i.val < k.val := hlt
        omega
      rw [← this]; exact hI
  · exact hI

theorem chain_spec {S : Type} (inst : NfAux S) (A : List Nat → Nat) (hA : AuxOK inst A)
    (atoms : Slice At) (b0 b1 : Usize) (target : U32) (out : NfOut) (s : S)
    (h01 : b0.val + 2 ≤ b1.val) (hb : b1.val ≤ atoms.val.length)
    (hcap : tot out + 4 * (b1.val - b0.val) ≤ Usize.max) :
    nf_chain inst atoms b0 b1 target out s ⦃ r => ∃ p, p.Perm (bodyIds atoms.val b0.val b1.val) ∧
      r.1 = { out with nf2 := r.1.nf2, cn := r.1.cn } ∧
      r.1.nf2.val.map h3 = out.nf2.val.map h3 ++ chain A p target.val ∧
      tot r.1 = tot out + 4 * (b1.val - b0.val - 1) ⦄ := by
  unfold nf_chain
  apply WP.spec_bind (chain_loop0_spec atoms b1 (alloc.vec.Vec.new U32) b0 (by omega) hb
    (by simp; omega))
  rintro buf hbuf
  replace hbuf : buf.val = (seg atoms.val b0.val b1.val).map gl1 := by rw [hbuf]; rfl
  apply WP.spec_bind (hA.sort s buf)
  rintro ⟨s1, buf1⟩ hperm
  simp only at hperm
  dsimp only
  have hlen : buf1.val.length = b1.val - b0.val := by
    rw [hperm.length_eq, hbuf, List.length_map, seg_length _ _ _ hb]
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec buf1 0#usize (by simp; omega))
  rintro a0 ha0
  have hI0 : CInv A out (buf1.val.map (·.val)) target.val out a0.val (1#usize).val := by
    refine ⟨by simp, by simp; omega, rfl, ⟨[], by simp, ?_⟩, by simp, by simp⟩
    rw [chain_start A _ _ (by simp; omega)]
    simp [ha0]
  apply WP.spec_bind (chain_loop1_spec inst A hA buf1 target.val out (alloc.vec.Vec.len buf1)
    (by simp) (by rw [hlen]; omega) out s1 a0 1#usize hI0)
  rintro ⟨out1, s2, acc1⟩ hI
  simp only at hI
  apply WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len buf1) (y := 1#usize) (by simp; omega))
  rintro km hkm
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec buf1 km (by simp at hkm ⊢; omega))
  rintro last hlast
  have h2 := hI.len2
  have h3' := hI.len3
  have hsh := hI.shape
  have htot : tot out1 = tot out + (buf1.val.length - 1 - 1) + 3 * (buf1.val.length - 1 - 1) := by
    rw [hsh]; simp only [tot]; rw [h2, h3']; omega
  apply WP.spec_bind (alloc.vec.Vec.push_spec out1.nf2 _ (by unfold tot at htot hcap; omega))
  rintro v hv
  apply WP.spec_bind (alloc.vec.Vec.push_spec out1.cn _ (by unfold tot at htot hcap; omega))
  rintro v1 hv1
  apply WP.spec_bind (alloc.vec.Vec.push_spec v1 _ (by rw [hv1]; simp; unfold tot at htot hcap; omega))
  rintro v2 hv2
  apply WP.spec_bind (alloc.vec.Vec.push_spec v2 _ (by rw [hv2, hv1]; simp; unfold tot at htot hcap; omega))
  rintro v3 hv3
  rw [WP.spec_ok]
  refine ⟨buf1.val.map (·.val), ?_, ?_, ?_, ?_⟩
  · rw [bodyIds_eq, ← hbuf]; exact hperm.map _
  · simp only
    rw [hsh]
  · simp only
    obtain ⟨L, hL1, hL2⟩ := hI.nf2
    rw [hv, List.map_append, hL1, List.append_assoc, ← hL2]
    have hkm' : km.val = buf1.val.length - 1 := by have := hkm; simp at this; omega
    rw [chainGo_last A _ _ _ _ (by simp; omega)]
    simp [h3_make, hlast, hkm']
  · simp only [tot] at htot ⊢
    rw [hv, hv3, hv2, hv1]
    simp only [List.length_append, List.length_singleton]
    rw [hlen] at htot
    have := hsh
    omega

end NfCore

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

/-! ### `nf_emit` -/

theorem top_val : nfcore.NF_TOP.val = 0 := by unfold nfcore.NF_TOP; rfl
theorem bot_val : nfcore.NF_BOTTOM.val = 1 := by unfold nfcore.NF_BOTTOM; rfl

theorem g4_get (code : Array U32 4#usize) (j : Usize) (hj : j.val < 4) :
    Array.index_usize code j ⦃ x => x.val = g4 code j.val ⦄ := by
  have hl : j.val < code.length := by have := code.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec code j hl)
  intro x hx; rw [hx, g4, List.getD_eq_getElem]

theorem tag_range {ids : List Nat} {t x y z : Nat} (h : tagItem ids t x y z ≠ none) :
    1 ≤ t ∧ t ≤ 13 := by
  unfold tagItem at h
  split at h <;> first | omega | (exfalso; exact h rfl) | skip
  all_goals (split at h <;> first | omega | (exfalso; exact h rfl))

theorem bodyIds_length (atoms : List At) (b0 b1 : Nat) (hb : b1 ≤ atoms.length) :
    (bodyIds atoms b0 b1).length = b1 - b0 := by
  simp [bodyIds, seg_length _ _ _ hb]

/-- The chain cases of `Emit`. -/
theorem emit_chain4 {A : List Nat → Nat} {ids p : List Nat} {it : ParsedItem}
    (hit : tagItem ids 4 0 0 0 = some it) (hp : p.Perm ids) :
    Emit A it { nf2 := chain A p 1 } := by
  simp only [tagItem] at hit
  split at hit <;> first | (simp at hit; done) | (simp only [Option.some.injEq] at hit; subst hit; exact ⟨p, hp, rfl⟩)

theorem tag4_len {ids : List Nat} {x y z : Nat} (h : tagItem ids 4 x y z ≠ none) : 2 ≤ ids.length := by
  simp only [tagItem] at h; split at h <;> simp_all

theorem tag4_eq {ids : List Nat} {x y z : Nat} : tagItem ids 4 x y z = tagItem ids 4 0 0 0 := by
  simp [tagItem]

theorem emit_chain7 {A : List Nat → Nat} {ids p : List Nat} {it : ParsedItem} {x y z : Nat}
    (hit : tagItem ids 7 x y z = some it) (hp : p.Perm ids) :
    Emit A it { nf2 := chain A p x } := by
  simp only [tagItem] at hit
  split at hit <;> first | (simp at hit; done) | (simp only [Option.some.injEq] at hit; subst hit; exact ⟨p, hp, rfl⟩)

theorem tag7_len {ids : List Nat} {x y z : Nat} (h : tagItem ids 7 x y z ≠ none) : 3 ≤ ids.length := by
  simp only [tagItem] at h; split at h <;> simp_all

set_option hygiene false in
macro "dfin" : tactic => `(tactic| (
  refine ⟨rfl, rfl, ?_, by simp_all, Or.inr ⟨rfl, _, _, hit, rfl, ?_⟩⟩
  · simp only [tot] at hcap ⊢; simp_all; omega
  · apply ab_ext <;> simp_all [absO, Ab.app, h2_make, h3_make]))

/-- What one `nf_emit` call does to the output. -/
def EmitPost (A : List Nat → Nat) (ids : List Nat) (code : Array U32 4#usize) (i : U32)
    (out o : NfOut) (w : Nat) : Prop :=
  o.nf3 = out.nf3 ∧ o.sk = out.sk ∧ tot o ≤ tot out + w ∧
  o.roles.val.length ≤ out.roles.val.length + 1 ∧
  ((g4 code 0 = 0 ∧ o.res.val = out.res.val ++ [i] ∧ absO o = absO out) ∨
   (o.res = out.res ∧ ∃ it d, codeItem ids code = some it ∧ Emit A it d ∧ absO o = (absO out).app d))

set_option maxHeartbeats 4000000 in
theorem emit_spec {S : Type} (inst : NfAux S) (A : List Nat → Nat) (hA : AuxOK inst A)
    (atoms : Slice At) (b0 b1 h1 : Usize) (i : U32) (code : Array U32 4#usize) (out : NfOut) (s : S)
    (hc : CodeOK atoms.val b0.val b1.val h1.val code) (h01 : b0.val ≤ b1.val)
    (hb : b1.val ≤ atoms.val.length)
    (hcap : tot out + 4 * (b1.val - b0.val) + 4 ≤ Usize.max) :
    nf_emit inst atoms b0 b1 i code out s ⦃ r =>
      EmitPost A (bodyIds atoms.val b0.val b1.val) code i out r.1 (4 * (b1.val - b0.val) + 4) ⦄ := by
  unfold nf_emit
  apply WP.spec_bind (g4_get code 0#usize (by decide)); rintro t ht
  apply WP.spec_bind (g4_get code 1#usize (by decide)); rintro x hx
  apply WP.spec_bind (g4_get code 2#usize (by decide)); rintro y hy
  apply WP.spec_bind (g4_get code 3#usize (by decide)); rintro z hz
  have hci : codeItem (bodyIds atoms.val b0.val b1.val) code =
      tagItem (bodyIds atoms.val b0.val b1.val) t.val x.val y.val z.val := by
    rw [codeItem, ht, hx, hy, hz]; rfl
  have hC : t.val = 0 ∨ ∃ it, codeItem (bodyIds atoms.val b0.val b1.val) code = some it := by
    rcases hc with h | ⟨h, _⟩
    · left; rw [ht]; exact h
    · right; exact Option.ne_none_iff_exists'.mp h
  have hT := top_val
  have hB := bot_val
  unfold tot at hcap
  have l1 : out.nf1.val.length + 4 ≤ Usize.max := by omega
  have l2 : out.nf2.val.length + 4 ≤ Usize.max := by omega
  have l4 : out.nf4.val.length + 4 ≤ Usize.max := by omega
  have l5 : out.nf5.val.length + 4 ≤ Usize.max := by omega
  have l6 : out.nf6.val.length + 4 ≤ Usize.max := by omega
  have l7 : out.nf7.val.length + 4 ≤ Usize.max := by omega
  have lr : out.refl.val.length + 4 ≤ Usize.max := by omega
  have lro : out.roles.val.length + 4 ≤ Usize.max := by omega
  have lf : out.fills.val.length + 4 ≤ Usize.max := by omega
  have lres : out.res.val.length + 4 ≤ Usize.max := by omega
  have lcn : out.cn.val.length + 4 ≤ Usize.max := by omega
  have lrn : out.rn.val.length + 4 ≤ Usize.max := by omega
  by_cases e1 : t = 1#u32
  · rw [if_pos e1]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.topCand x.val) := by
      rw [hci, show t.val = 1 by rw [e1]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e1]
  by_cases e2 : t = 2#u32
  · rw [if_pos e2]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.reflexive x.val) := by
      rw [hci, show t.val = 2 by rw [e2]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e2]
  by_cases e3 : t = 3#u32
  · rw [if_pos e3]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf5 x.val) := by
      rw [hci, show t.val = 3 by rw [e3]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e3]
  by_cases e4 : t = 4#u32
  · rw [if_pos e4]
    obtain ⟨it, hit⟩ : ∃ it, codeItem (bodyIds atoms.val b0.val b1.val) code = some it := by
      rcases hC with h | h
      · rw [e4] at h; exact absurd h (by decide)
      · exact h
    have hitk : tagItem (bodyIds atoms.val b0.val b1.val) 4 x.val y.val z.val = some it := by
      rw [← hit, hci, show t.val = 4 by rw [e4]; rfl]
    have hlen := tag4_len (by rw [hitk]; simp)
    rw [bodyIds_length _ _ _ hb] at hlen
    apply WP.spec_mono (chain_spec inst A hA atoms b0 b1 NF_BOTTOM out s (by omega) hb (by unfold tot; omega))
    rintro ⟨o, s'⟩ ⟨p, hp, hsh, hnf2, htot⟩
    simp only at hsh hnf2 htot
    refine ⟨by rw [hsh], by rw [hsh], by rw [htot]; omega, by rw [hsh]; simp, Or.inr ⟨by rw [hsh], it, _, hit,
      emit_chain4 (by rw [tag4_eq] at hitk; exact hitk) hp, ?_⟩⟩
    rw [hsh]; apply ab_ext <;> simp [absO, Ab.app, hnf2, hB]
  rw [if_neg e4]
  by_cases e5 : t = 5#u32
  · rw [if_pos e5]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf1 x.val y.val) := by
      rw [hci, show t.val = 5 by rw [e5]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e5]
  by_cases e6 : t = 6#u32
  · rw [if_pos e6]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf2 x.val y.val z.val) := by
      rw [hci, show t.val = 6 by rw [e6]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e6]
  by_cases e7 : t = 7#u32
  · rw [if_pos e7]
    obtain ⟨it, hit⟩ : ∃ it, codeItem (bodyIds atoms.val b0.val b1.val) code = some it := by
      rcases hC with h | h
      · rw [e7] at h; exact absurd h (by decide)
      · exact h
    have hitk : tagItem (bodyIds atoms.val b0.val b1.val) 7 x.val y.val z.val = some it := by
      rw [← hit, hci, show t.val = 7 by rw [e7]; rfl]
    have hlen := tag7_len (by rw [hitk]; simp)
    rw [bodyIds_length _ _ _ hb] at hlen
    apply WP.spec_mono (chain_spec inst A hA atoms b0 b1 x out s (by omega) hb (by unfold tot; omega))
    rintro ⟨o, s'⟩ ⟨p, hp, hsh, hnf2, htot⟩
    simp only at hsh hnf2 htot
    refine ⟨by rw [hsh], by rw [hsh], by rw [htot]; omega, by rw [hsh]; simp, Or.inr ⟨by rw [hsh], it, _, hit,
      emit_chain7 hitk hp, ?_⟩⟩
    rw [hsh]; apply ab_ext <;> simp [absO, Ab.app, hnf2, hB]
  rw [if_neg e7]
  by_cases e8 : t = 8#u32
  · rw [if_pos e8]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf4Top x.val y.val) := by
      rw [hci, show t.val = 8 by rw [e8]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e8]
  by_cases e9 : t = 9#u32
  · rw [if_pos e9]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf4 x.val y.val z.val) := by
      rw [hci, show t.val = 9 by rw [e9]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e9]
  by_cases e10 : t = 10#u32
  · rw [if_pos e10]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf3Filler y.val z.val x.val) := by
      rw [hci, show t.val = 10 by rw [e10]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e10]
  by_cases e11 : t = 11#u32
  · rw [if_pos e11]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf3Role y.val z.val x.val) := by
      rw [hci, show t.val = 11 by rw [e11]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e11]
  by_cases e12 : t = 12#u32
  · rw [if_pos e12]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf6 x.val y.val) := by
      rw [hci, show t.val = 12 by rw [e12]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e12]
  by_cases e13 : t = 13#u32
  · rw [if_pos e13]
    have hit : codeItem (bodyIds atoms.val b0.val b1.val) code = some (.nf7 x.val y.val z.val) := by
      rw [hci, show t.val = 13 by rw [e13]; rfl]; rfl
    step*
    all_goals try (simp_all only [List.length_append, List.length_singleton]; omega)
    dfin
  rw [if_neg e13]
  have hv : t.val = 0 := by
    rcases hC with h | ⟨it, h⟩
    · exact h
    · have hr := tag_range (ids := bodyIds atoms.val b0.val b1.val) (t := t.val) (x := x.val)
        (y := y.val) (z := z.val) (by rw [← hci, h]; simp)
      simp only [UScalar.eq_equiv] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
      simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
      omega
  step*
  refine ⟨rfl, rfl, ?_, by simp, Or.inl ⟨by have h0 : g4 code 0 = t.val := by rw [ht]; rfl
                                            omega, by assumption, rfl⟩⟩
  simp only [tot] at hcap ⊢; simp_all; omega

end NfCore
