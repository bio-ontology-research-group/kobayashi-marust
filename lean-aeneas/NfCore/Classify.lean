import NfCore.Read

/-!
# `nfcore::nf_classify` reads each clause as the recogniser does

`classify_spec`: for a clause `atoms[b0..b1] → atoms[b1..h1]` (bounds in
range), the returned code is 0 (residual) or names an item `tagItem` which
is exactly what the recogniser copy's `classifyClause` returns for the
source clause `readC atoms b0 b1 h1`.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

theorem len8 (a : At) : a.val.length = 8 := by have := a.property; simpa using this

theorem gv (a : At) (j : Nat) (h : j < 8) : g a j = (a.val[j]'(by rw [len8]; exact h)).val := by
  have hl : j < a.val.length := by rw [len8]; exact h
  simp [g, List.getElem?_eq_getElem hl]

theorem gv0 (a : At) : g a 0 = (a.val[0]'(by rw [len8]; decide)).val := gv a 0 (by decide)
theorem gv1 (a : At) : g a 1 = (a.val[1]'(by rw [len8]; decide)).val := gv a 1 (by decide)
theorem gv2 (a : At) : g a 2 = (a.val[2]'(by rw [len8]; decide)).val := gv a 2 (by decide)
theorem gv3 (a : At) : g a 3 = (a.val[3]'(by rw [len8]; decide)).val := gv a 3 (by decide)
theorem gv4 (a : At) : g a 4 = (a.val[4]'(by rw [len8]; decide)).val := gv a 4 (by decide)
theorem gv5 (a : At) : g a 5 = (a.val[5]'(by rw [len8]; decide)).val := gv a 5 (by decide)
theorem gv6 (a : At) : g a 6 = (a.val[6]'(by rw [len8]; decide)).val := gv a 6 (by decide)
theorem gv7 (a : At) : g a 7 = (a.val[7]'(by rw [len8]; decide)).val := gv a 7 (by decide)

def g4 (a : Array U32 4#usize) (j : Nat) : Nat := (a.val.getD j 0#u32).val

/-- The item a code names (`nf_classify`'s doc comment); `ids` the body's concepts. -/
def tagItem (ids : List Nat) (t x y z : Nat) : Option ParsedItem :=
  match t with
  | 1 => some (.topCand x)
  | 2 => some (.reflexive x)
  | 3 => some (.nf5 x)
  | 4 => match ids with
    | [a, b] => some (.nf2Bottom a b)
    | a1 :: a2 :: a3 :: rest => some (.naryConjBottom a1 a2 a3 rest)
    | _ => none
  | 5 => some (.nf1 x y)
  | 6 => some (.nf2 x y z)
  | 7 => match ids with
    | a1 :: a2 :: a3 :: rest => some (.naryConj a1 a2 a3 rest x)
    | _ => none
  | 8 => some (.nf4Top x y)
  | 9 => some (.nf4 x y z)
  | 10 => some (.nf3Filler y z x)
  | 11 => some (.nf3Role y z x)
  | 12 => some (.nf6 x y)
  | 13 => some (.nf7 x y z)
  | _ => none

def codeItem (ids : List Nat) (code : Array U32 4#usize) : Option ParsedItem :=
  tagItem ids (g4 code 0) (g4 code 1) (g4 code 2) (g4 code 3)

/-- What `nf_classify` returns: residual, or the recogniser's item. -/
def CodeOK (atoms : List At) (b0 b1 h1 : Nat) (code : Array U32 4#usize) : Prop :=
  g4 code 0 = 0 ∨
  (codeItem (bodyIds atoms b0 b1) code ≠ none ∧
    classifyClause (readC atoms b0 b1 h1) = codeItem (bodyIds atoms b0 b1) code)

/-- A concept atom on the variable `v`. -/
def CVat (a : At) (v : Nat) : Prop := g a 0 = 0 ∧ g a 2 = 0 ∧ g a 3 = v

/-! ### Reading atoms -/

theorem readA_cv {a : At} (h0 : g a 0 = 0) (h2 : g a 2 = 0) :
    readA a = .P (.concept (g a 1) (.var (g a 3 : Int))) := by
  simp [readA, readT, h0, h2]

theorem readA_cf {a : At} (h0 : g a 0 = 0) (h2 : g a 2 = 1) :
    readA a = .P (.concept (g a 1) (.app (g a 3) (.var (g a 4 : Int)))) := by
  simp [readA, readT, h0, h2]

theorem readA_rvv {a : At} (h0 : g a 0 = 1) (h2 : g a 2 = 0) (h5 : g a 5 = 0) :
    readA a = .P (.role (g a 1) (.var (g a 3 : Int)) (.var (g a 6 : Int))) := by
  simp [readA, readT, h0, h2, h5]

theorem readA_rvf {a : At} (h0 : g a 0 = 1) (h2 : g a 2 = 0) (h5 : g a 5 = 1) :
    readA a = .P (.role (g a 1) (.var (g a 3 : Int)) (.app (g a 6) (.var (g a 7 : Int)))) := by
  simp [readA, readT, h0, h2, h5]

theorem seg_zero {α : Type} (l : List α) (b : Nat) : seg l b b = [] := by simp [seg]

theorem seg_cons {α : Type} (l : List α) (lo hi : Nat) (h : lo < hi) (hl : lo < l.length) :
    seg l lo hi = l[lo] :: seg l (lo + 1) hi := by
  simp only [seg]
  rw [List.drop_eq_getElem_cons hl]
  have : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [this, List.take_succ_cons]

theorem seg_one {α : Type} (l : List α) (b : Nat) (h : b < l.length) :
    seg l b (b + 1) = [l[b]] := by
  rw [seg_cons l b (b + 1) (by omega) h, seg_zero]

theorem seg_two {α : Type} (l : List α) (b : Nat) (h : b + 1 < l.length) :
    seg l b (b + 2) = [l[b], l[b + 1]] := by
  rw [seg_cons l b (b + 2) (by omega) (by omega), seg_cons l (b + 1) (b + 2) (by omega) h,
    seg_zero]

theorem seg_len {α : Type} (l : List α) (lo hi : Nat) (h : hi ≤ l.length) :
    (seg l lo hi).length = hi - lo := by
  simp [seg]; omega

/-- A body of concept atoms on one variable reads as `conceptVarLits`. -/
theorem allcv_read (atoms : List At) (v : Nat) :
    ∀ (n lo : Nat), n = hi - lo → hi ≤ atoms.length →
      (∀ k (hk : k < atoms.length), lo ≤ k → k < hi → CVat atoms[k] v) →
      (seg atoms lo hi).map readA = conceptVarLits (v : Int) (bodyIds atoms lo hi)
  | 0, lo, hn, _, _ => by
      have : seg atoms lo hi = [] := by simp [seg]; omega
      simp [this, bodyIds, conceptVarLits]
  | n + 1, lo, hn, hl, hc => by
      have hlt : lo < atoms.length := by omega
      have hs := seg_cons atoms lo hi (by omega) hlt
      have ⟨h0, h2, h3⟩ := hc lo hlt (Nat.le_refl _) (by omega)
      have ih := allcv_read atoms v n (lo + 1) (by omega) hl
        (fun k hk h1 h2 => hc k hk (by omega) h2)
      simp only [bodyIds] at ih ⊢
      rw [hs, List.map_cons, List.map_cons, ih, readA_cv h0 h2, h3]
      simp [conceptVarLits]

theorem extract_cvl (x : Int) :
    ∀ rest : List Nat, (extractConceptVarLits x (conceptVarLits x rest)).map (·.val) = some rest
  | [] => by
      have e : conceptVarLits x [] = [] := rfl
      rw [e, extractConceptVarLits]; rfl
  | c :: rest => by
      have ih := extract_cvl x rest
      have e : conceptVarLits x (c :: rest) = .P (.concept c (.var x)) :: conceptVarLits x rest := rfl
      rw [e, extractConceptVarLits, dif_pos rfl]
      split
      · rename_i r hr heq; rw [heq] at ih; simp at ih; simp [ih]
      · rename_i heq; rw [heq] at ih; simp at ih

/-! ### The helpers -/

@[step]
theorem nf_rvv_spec (a : At) :
    nf_rvv a ⦃ b => (b = true ↔ g a 0 = 1 ∧ g a 2 = 0 ∧ g a 5 = 0) ⦄ := by
  unfold nf_rvv
  step*
  all_goals (simp only [gv a 0 (by decide), gv a 2 (by decide), gv a 5 (by decide)])
  all_goals (subst_vars; simp_all [UScalar.eq_equiv])

@[step]
theorem nf_cv_spec' (a : At) : nf_cv a ⦃ b => (b = true ↔ g a 0 = 0 ∧ g a 2 = 0) ⦄ :=
  nf_cv_spec a

theorem inv_step {atoms : Slice At} {lo i : Nat} {v : Nat}
    (hinv : ∀ k (hk : k < atoms.val.length), lo ≤ k → k < i → CVat atoms.val[k] v)
    (hil : i < atoms.val.length) (hcv : CVat atoms.val[i] v) :
    ∀ k (hk : k < atoms.val.length), lo ≤ k → k < i + 1 → CVat atoms.val[k] v := by
  intro k hk h1 h2
  by_cases hki : k < i
  · exact hinv k hk h1 hki
  · have : k = i := by omega
    subst this; exact hcv

@[step]
theorem all_cv_spec (atoms : Slice At) (lo hi : Usize) (v : U32)
    (hle : hi.val ≤ atoms.val.length) :
    nf_all_cv atoms lo hi v ⦃ b => (b = true ↔
      ∀ k (hk : k < atoms.val.length), lo.val ≤ k → k < hi.val → CVat atoms.val[k] v.val) ⦄ := by
  unfold nf_all_cv nf_all_cv_loop
  apply loop.spec_decr_nat (fun i : Usize => hi.val - i.val)
    (fun i : Usize => lo.val ≤ i.val ∧
      ∀ k (hk : k < atoms.val.length), lo.val ≤ k → k < i.val → CVat atoms.val[k] v.val)
  · rintro i ⟨hlo, hinv⟩
    unfold nf_all_cv_loop.body
    by_cases hlt : i < hi
    · have hil : i.val < atoms.val.length := by
        have : i.val < hi.val := hlt; omega
      rw [if_pos hlt]
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i4_post]
        apply inv_step hinv hil
        subst_vars
        simp_all [CVat, gv, UScalar.eq_equiv]
      all_goals
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hc := hall i.val hil hlo hlt
        subst_vars
        simp_all [CVat, gv, UScalar.eq_equiv]
    · rw [if_neg hlt, WP.spec_ok]
      simp only [true_iff]
      intro k hk h1 h2
      exact hinv k _ h1 (by have : ¬ i.val < hi.val := hlt; omega)
  · exact ⟨Nat.le_refl _, fun k _ h1 h2 => by omega⟩

/-! ### The accepted shapes -/

theorem readC_eq {L : List At} {b0 b1 h1 : Nat} {B H : List At}
    (hB : seg L b0 b1 = B) (hH : seg L b1 h1 = H) :
    readC L b0 b1 h1 = ⟨B.map readA, H.map readA⟩ := by
  simp [readC, hB, hH]

theorem g4_make (a b c d : U32) (h : [a, b, c, d].length = 4) :
    g4 (Array.make 4#usize [a, b, c, d] h) 0 = a.val ∧ g4 (Array.make 4#usize [a, b, c, d] h) 1 = b.val ∧
    g4 (Array.make 4#usize [a, b, c, d] h) 2 = c.val ∧ g4 (Array.make 4#usize [a, b, c, d] h) 3 = d.val := by
  simp [g4, Array.make]

theorem codeok_of {L : List At} {b0 b1 h1 : Nat} {t : Nat} (x y z : U32) (tt : U32) (ht : tt.val = t)
    (h : [tt, x, y, z].length = 4) {it : ParsedItem}
    (hi : tagItem (bodyIds L b0 b1) t x.val y.val z.val = some it)
    (hc : classifyClause (readC L b0 b1 h1) = some it) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [tt, x, y, z] h) := by
  have ⟨e0, e1, e2, e3⟩ := g4_make tt x y z h
  right
  simp only [codeItem, e0, e1, e2, e3, ht, hi, hc]
  simp

theorem codeok_zero {L : List At} {b0 b1 h1 : Nat} :
    CodeOK L b0 b1 h1 (Array.repeat 4#usize 0#u32) := by
  left; simp [g4]

theorem cvl_cons2 (x : Int) (a b : Nat) : conceptVarLits x [a, b] =
    [.P (.concept a (.var x)), .P (.concept b (.var x))] := rfl

theorem cvl_cons3 (x : Int) (a1 a2 a3 : Nat) (rest : List Nat) :
    conceptVarLits x (a1 :: a2 :: a3 :: rest) =
    .P (.concept a1 (.var x)) :: .P (.concept a2 (.var x)) :: .P (.concept a3 (.var x)) ::
      conceptVarLits x rest := rfl

theorem cls_naryConj (x : Int) (a1 a2 a3 d : Nat) (rest : List Nat) :
    classifyClause ⟨conceptVarLits x (a1 :: a2 :: a3 :: rest), [.P (.concept d (.var x))]⟩ =
      some (.naryConj a1 a2 a3 rest d) := by
  have he := extract_cvl x rest
  cases h : extractConceptVarLits x (conceptVarLits x rest) with
  | none => rw [h] at he; simp at he
  | some s =>
      obtain ⟨r, hr⟩ := s
      rw [h] at he; simp at he; subst he
      simp [classifyClause, classifyClauseWithProof, cvl_cons3, h]

theorem cls_naryConjBottom (x : Int) (a1 a2 a3 : Nat) (rest : List Nat) :
    classifyClause ⟨conceptVarLits x (a1 :: a2 :: a3 :: rest), []⟩ =
      some (.naryConjBottom a1 a2 a3 rest) := by
  have he := extract_cvl x rest
  cases h : extractConceptVarLits x (conceptVarLits x rest) with
  | none => rw [h] at he; simp at he
  | some s =>
      obtain ⟨r, hr⟩ := s
      rw [h] at he; simp at he; subst he
      simp [classifyClause, classifyClauseWithProof, cvl_cons3, h]

theorem ids_len {L : List At} {b0 b1 : Nat} (hl : b1 ≤ L.length) :
    (bodyIds L b0 b1).length = b1 - b0 := by
  simp [bodyIds, seg_len L b0 b1 hl]

theorem leaf_conj {L : List At} {b0 b1 h1 : Nat} {v : Nat} (hl : h1 ≤ L.length) (h12 : b1 ≤ h1)
    (hall : ∀ k (hk : k < L.length), b0 ≤ k → k < b1 → CVat L[k] v) :
    (seg L b0 b1).map readA = conceptVarLits (v : Int) (bodyIds L b0 b1) :=
  allcv_read L v (b1 - b0) b0 rfl (by omega) hall

section leaves
variable {L : List At} {b0 b1 h1 : Nat} (x y z : U32)

theorem leaf1 (hb : b1 = b0) (hh : h1 = b1 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0) (hx : x.val = g L[b1] 1)
    (hlen : [1#u32, x, 0#u32, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [1#u32, x, 0#u32, 0#u32] hlen) := by
  subst h1; subst b1
  apply codeok_of x _ _ _ rfl hlen (it := .topCand (g L[b0] 1)) (by simp [tagItem, hx])
  rw [readC_eq (seg_zero L b0) (seg_one L b0 hk)]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2]
  simp [classifyClause, classifyClauseWithProof]

theorem leaf2 (hb : b1 = b0) (hh : h1 = b1 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 1) (h2 : g L[b1] 2 = 0) (h5 : g L[b1] 5 = 0) (h36 : g L[b1] 3 = g L[b1] 6)
    (hx : x.val = g L[b1] 1) (hlen : [2#u32, x, 0#u32, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [2#u32, x, 0#u32, 0#u32] hlen) := by
  subst h1; subst b1
  apply codeok_of x _ _ _ rfl hlen (it := .reflexive (g L[b0] 1)) (by simp [tagItem, hx])
  rw [readC_eq (seg_zero L b0) (seg_one L b0 hk)]
  simp only [List.map_cons, List.map_nil, readA_rvv h0 h2 h5]
  simp [h36, classifyClause, classifyClauseWithProof]

theorem leaf3 (hh : h1 = b1) (hb : b1 = b0 + 1) (hk : b0 < L.length)
    (h0 : g L[b0] 0 = 0) (h2 : g L[b0] 2 = 0) (hx : x.val = g L[b0] 1)
    (hlen : [3#u32, x, 0#u32, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [3#u32, x, 0#u32, 0#u32] hlen) := by
  subst h1; subst b1
  apply codeok_of x _ _ _ rfl hlen (it := .nf5 (g L[b0] 1)) (by simp [tagItem, hx])
  rw [readC_eq (seg_one L b0 hk) (seg_zero L (b0 + 1))]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2]
  simp [classifyClause, classifyClauseWithProof]

theorem leaf4 (hh : h1 = b1) (hb : ¬ b1 - b0 = 0) (hb1 : ¬ b1 - b0 = 1) (h01 : b0 ≤ b1)
    (hl : h1 ≤ L.length)
    (hk0 : b0 < L.length)
    (hall : ∀ k (hk : k < L.length), b0 ≤ k → k < b1 → CVat L[k] (g L[b0] 3))
    (hlen : [4#u32, 0#u32, 0#u32, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [4#u32, 0#u32, 0#u32, 0#u32] hlen) := by
  subst h1
  have hr := leaf_conj (h1 := b1) hl (Nat.le_refl _) hall
  have hn := ids_len (L := L) (b0 := b0) hl
  have hc : readC L b0 b1 b1 = ⟨conceptVarLits ((g L[b0] 3 : Nat) : Int) (bodyIds L b0 b1), []⟩ := by
    rw [readC_eq rfl (seg_zero L b1), List.map_nil, hr]
  generalize hI : bodyIds L b0 b1 = I at hc hn
  match I with
  | [] => simp at hn; omega
  | [_] => simp at hn; omega
  | [a, b] =>
      apply codeok_of 0#u32 0#u32 0#u32 _ rfl hlen (it := .nf2Bottom a b) (by simp [tagItem, hI])
      rw [hc, cvl_cons2]
      simp [classifyClause, classifyClauseWithProof]
  | a1 :: a2 :: a3 :: rest =>
      apply codeok_of 0#u32 0#u32 0#u32 _ rfl hlen (it := .naryConjBottom a1 a2 a3 rest)
        (by simp [tagItem, hI])
      rw [hc]
      exact cls_naryConjBottom _ _ _ _ _

theorem leaf5 (hh : h1 = b1 + 1) (hb : b1 = b0 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)     (hall : ∀ k (hk : k < L.length), b0 ≤ k → k < b1 → CVat L[k] (g L[b1] 3))
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b1] 1)
    (hlen : [5#u32, x, y, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [5#u32, x, y, 0#u32] hlen) := by
  subst h1; subst b1
  have ⟨c0, c2, c3⟩ := hall b0 (by omega) (Nat.le_refl _) (by omega)
  apply codeok_of x y _ _ rfl hlen (it := .nf1 (g L[b0] 1) (g L[b0 + 1] 1)) (by simp [tagItem, hx, hy])
  rw [readC_eq (seg_one L b0 (by omega)) (seg_one L (b0 + 1) hk)]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2, readA_cv c0 c2]
  simp [c3, classifyClause, classifyClauseWithProof]

theorem leaf6 (hh : h1 = b1 + 1) (hb : b1 = b0 + 2) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)     (hall : ∀ k (hk : k < L.length), b0 ≤ k → k < b1 → CVat L[k] (g L[b1] 3))
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b0 + 1] 1) (hz : z.val = g L[b1] 1)
    (hlen : [6#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [6#u32, x, y, z] hlen) := by
  subst h1; subst b1
  have ⟨c0, c2, c3⟩ := hall b0 (by omega) (Nat.le_refl _) (by omega)
  have ⟨d0, d2, d3⟩ := hall (b0 + 1) (by omega) (by omega) (by omega)
  apply codeok_of x y z _ rfl hlen (it := .nf2 (g L[b0] 1) (g L[b0 + 1] 1) (g L[b0 + 2] 1))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_two L b0 (by omega)) (seg_one L (b0 + 2) hk)]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2, readA_cv c0 c2, readA_cv d0 d2]
  simp [c3, d3, classifyClause, classifyClauseWithProof]

theorem leaf7 (hh : h1 = b1 + 1) (h01 : b0 ≤ b1) (hb : ¬ b1 - b0 = 1) (hb2 : ¬ b1 - b0 = 2)
    (hb0 : ¬ b1 - b0 = 0) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)     (hall : ∀ k (hk : k < L.length), b0 ≤ k → k < b1 → CVat L[k] (g L[b1] 3))
    (hx : x.val = g L[b1] 1) (hlen : [7#u32, x, 0#u32, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [7#u32, x, 0#u32, 0#u32] hlen) := by
  subst h1
  have hr := leaf_conj (h1 := b1) (by omega) (Nat.le_refl _) hall
  have hn := ids_len (L := L) (b0 := b0) (by omega : b1 ≤ L.length)
  have hc : readC L b0 b1 (b1 + 1) =
      ⟨conceptVarLits ((g L[b1] 3 : Nat) : Int) (bodyIds L b0 b1), [.P (.concept (g L[b1] 1) (.var ((g L[b1] 3 : Nat) : Int)))]⟩ := by
    rw [readC_eq rfl (seg_one L b1 hk), List.map_cons, List.map_nil, readA_cv h0 h2, hr]
  generalize hI : bodyIds L b0 b1 = I at hc hn
  match I with
  | [] => simp at hn; omega
  | [_] => simp at hn; omega
  | [_, _] => simp at hn; omega
  | a1 :: a2 :: a3 :: rest =>
      apply codeok_of x 0#u32 0#u32 _ rfl hlen (it := .naryConj a1 a2 a3 rest (g L[b1] 1))
        (by simp [tagItem, hI, hx])
      rw [hc]
      exact cls_naryConj _ _ _ _ _ _

theorem leaf8 (hh : h1 = b1 + 1) (hb : b1 = b0 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)
    (r0 : g L[b0] 0 = 1) (r2 : g L[b0] 2 = 0) (r5 : g L[b0] 5 = 0)
    (r3 : g L[b0] 3 = g L[b1] 3) (r6 : g L[b0] 6 ≠ g L[b1] 3)
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b1] 1)
    (hlen : [8#u32, x, y, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [8#u32, x, y, 0#u32] hlen) := by
  subst h1; subst b1
  apply codeok_of x y _ _ rfl hlen (it := .nf4Top (g L[b0] 1) (g L[b0 + 1] 1)) (by simp [tagItem, hx, hy])
  rw [readC_eq (seg_one L b0 (by omega)) (seg_one L (b0 + 1) hk)]
  have : g L[b0] 3 ≠ g L[b0] 6 := by omega
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2, readA_rvv r0 r2 r5]
  simp [r3, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

theorem leaf9a (hh : h1 = b1 + 1) (hb : b1 = b0 + 2) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)
    (p0 : g L[b0] 0 = 1) (p2 : g L[b0] 2 = 0) (p5 : g L[b0] 5 = 0)
    (q0 : g L[b0 + 1] 0 = 0) (q2 : g L[b0 + 1] 2 = 0)
    (p3 : g L[b0] 3 = g L[b1] 3) (p6 : g L[b0] 6 ≠ g L[b1] 3) (q3 : g L[b0 + 1] 3 = g L[b0] 6)
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b0 + 1] 1) (hz : z.val = g L[b1] 1)
    (hlen : [9#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [9#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf4 (g L[b0] 1) (g L[b0 + 1] 1) (g L[b0 + 2] 1))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_two L b0 (by omega)) (seg_one L (b0 + 2) hk)]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2, readA_rvv p0 p2 p5, readA_cv q0 q2]
  simp [p3, q3, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

theorem leaf9b (hh : h1 = b1 + 1) (hb : b1 = b0 + 2) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 0)
    (p0 : g L[b0] 0 = 0) (p2 : g L[b0] 2 = 0)
    (q0 : g L[b0 + 1] 0 = 1) (q2 : g L[b0 + 1] 2 = 0) (q5 : g L[b0 + 1] 5 = 0)
    (q3 : g L[b0 + 1] 3 = g L[b1] 3) (q6 : g L[b0 + 1] 6 ≠ g L[b1] 3) (p3 : g L[b0] 3 = g L[b0 + 1] 6)
    (hx : x.val = g L[b0 + 1] 1) (hy : y.val = g L[b0] 1) (hz : z.val = g L[b1] 1)
    (hlen : [9#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [9#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf4 (g L[b0 + 1] 1) (g L[b0] 1) (g L[b0 + 2] 1))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_two L b0 (by omega)) (seg_one L (b0 + 2) hk)]
  simp only [List.map_cons, List.map_nil, readA_cv h0 h2, readA_cv p0 p2, readA_rvv q0 q2 q5]
  simp [p3, q3, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

theorem leaf10 (hh : h1 = b1 + 1) (hb : b1 = b0 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 0) (h2 : g L[b1] 2 = 1)
    (a0 : g L[b0] 0 = 0) (a2 : g L[b0] 2 = 0) (a3 : g L[b0] 3 = g L[b1] 4)
    (hx : x.val = g L[b1] 3) (hy : y.val = g L[b0] 1) (hz : z.val = g L[b1] 1)
    (hlen : [10#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [10#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf3Filler (g L[b0] 1) (g L[b0 + 1] 1) (g L[b0 + 1] 3))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_one L b0 (by omega)) (seg_one L (b0 + 1) hk)]
  simp only [List.map_cons, List.map_nil, readA_cf h0 h2, readA_cv a0 a2]
  simp [a3, classifyClause, classifyClauseWithProof]

theorem leaf11 (hh : h1 = b1 + 1) (hb : b1 = b0 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 1) (h2 : g L[b1] 2 = 0) (h5 : g L[b1] 5 = 1)
    (a0 : g L[b0] 0 = 0) (a2 : g L[b0] 2 = 0) (a3 : g L[b0] 3 = g L[b1] 3)
    (h7 : g L[b1] 7 = g L[b1] 3)
    (hx : x.val = g L[b1] 6) (hy : y.val = g L[b0] 1) (hz : z.val = g L[b1] 1)
    (hlen : [11#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [11#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf3Role (g L[b0] 1) (g L[b0 + 1] 1) (g L[b0 + 1] 6))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_one L b0 (by omega)) (seg_one L (b0 + 1) hk)]
  simp only [List.map_cons, List.map_nil, readA_rvf h0 h2 h5, readA_cv a0 a2]
  simp [a3, h7, classifyClause, classifyClauseWithProof]

theorem leaf12 (hh : h1 = b1 + 1) (hb : b1 = b0 + 1) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 1) (h2 : g L[b1] 2 = 0) (h5 : g L[b1] 5 = 0)
    (r0 : g L[b0] 0 = 1) (r2 : g L[b0] 2 = 0) (r5 : g L[b0] 5 = 0)
    (r3 : g L[b0] 3 = g L[b1] 3) (r6 : g L[b0] 6 = g L[b1] 6) (hxy : g L[b1] 3 ≠ g L[b1] 6)
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b1] 1)
    (hlen : [12#u32, x, y, 0#u32].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [12#u32, x, y, 0#u32] hlen) := by
  subst h1; subst b1
  apply codeok_of x y _ _ rfl hlen (it := .nf6 (g L[b0] 1) (g L[b0 + 1] 1)) (by simp [tagItem, hx, hy])
  rw [readC_eq (seg_one L b0 (by omega)) (seg_one L (b0 + 1) hk)]
  simp only [List.map_cons, List.map_nil, readA_rvv h0 h2 h5, readA_rvv r0 r2 r5]
  simp [r3, r6, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

theorem leaf13a (hh : h1 = b1 + 1) (hb : b1 = b0 + 2) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 1) (h2 : g L[b1] 2 = 0) (h5 : g L[b1] 5 = 0)
    (p0 : g L[b0] 0 = 1) (p2 : g L[b0] 2 = 0) (p5 : g L[b0] 5 = 0)
    (q0 : g L[b0 + 1] 0 = 1) (q2 : g L[b0 + 1] 2 = 0) (q5 : g L[b0 + 1] 5 = 0)
    (e1 : g L[b0] 3 ≠ g L[b0] 6) (e2 : g L[b0] 6 ≠ g L[b0 + 1] 6) (e3 : g L[b0] 3 ≠ g L[b0 + 1] 6)
    (e4 : g L[b0] 6 = g L[b0 + 1] 3) (e5 : g L[b1] 3 = g L[b0] 3) (e6 : g L[b1] 6 = g L[b0 + 1] 6)
    (hx : x.val = g L[b0] 1) (hy : y.val = g L[b0 + 1] 1) (hz : z.val = g L[b1] 1)
    (hlen : [13#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [13#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf7 (g L[b0] 1) (g L[b0 + 1] 1) (g L[b0 + 2] 1))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_two L b0 (by omega)) (seg_one L (b0 + 2) hk)]
  simp only [List.map_cons, List.map_nil, readA_rvv h0 h2 h5, readA_rvv p0 p2 p5, readA_rvv q0 q2 q5]
  simp [e4, e5, e6, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

theorem leaf13b (hh : h1 = b1 + 1) (hb : b1 = b0 + 2) (hk : b1 < L.length)
    (h0 : g L[b1] 0 = 1) (h2 : g L[b1] 2 = 0) (h5 : g L[b1] 5 = 0)
    (p0 : g L[b0] 0 = 1) (p2 : g L[b0] 2 = 0) (p5 : g L[b0] 5 = 0)
    (q0 : g L[b0 + 1] 0 = 1) (q2 : g L[b0 + 1] 2 = 0) (q5 : g L[b0 + 1] 5 = 0)
    (e1 : g L[b0 + 1] 3 ≠ g L[b0 + 1] 6) (e2 : g L[b0 + 1] 6 ≠ g L[b0] 6)
    (e3 : g L[b0 + 1] 3 ≠ g L[b0] 6)
    (e4 : g L[b0 + 1] 6 = g L[b0] 3) (e5 : g L[b1] 3 = g L[b0 + 1] 3) (e6 : g L[b1] 6 = g L[b0] 6)
    (hx : x.val = g L[b0 + 1] 1) (hy : y.val = g L[b0] 1) (hz : z.val = g L[b1] 1)
    (hlen : [13#u32, x, y, z].length = 4) :
    CodeOK L b0 b1 h1 (Array.make 4#usize [13#u32, x, y, z] hlen) := by
  subst h1; subst b1
  apply codeok_of x y z _ rfl hlen (it := .nf7 (g L[b0 + 1] 1) (g L[b0] 1) (g L[b0 + 2] 1))
    (by simp [tagItem, hx, hy, hz])
  rw [readC_eq (seg_two L b0 (by omega)) (seg_one L (b0 + 2) hk)]
  simp only [List.map_cons, List.map_nil, readA_rvv h0 h2 h5, readA_rvv p0 p2 p5, readA_rvv q0 q2 q5]
  simp [e4, e5, e6, classifyClause, classifyClauseWithProof]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp_all | omega

end leaves

end NfCore
