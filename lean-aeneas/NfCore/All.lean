import NfCore.Pair

/-!
# `nf_all`: the clause loop and the exactness of `to_nf`'s normal forms

`all_loop_spec`: the clause loop of `nf_all` appends, clause by clause, the
`Emit` lists of the recogniser's item (`classify_spec`, `emit_spec`), or
records the clause as residual. `nf_all_exact`: when `nf_all` answers `true`
with no residual clause, the EL ontology read off the Rust vectors (`ontO`)
has exactly the entailments between named concepts of the source clause set
`srcOf atoms cls` (the common-source clauses the interned rows stand for,
`readC`), and is inconsistent exactly when the source is.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy
open ContextCalculus.ELCommonSourceRecognizerCopy.Source

/-- The clause rows: bounds `[b0, b1, h1]`. -/
abbrev Cr := Array U32 3#usize

def cb (c : Cr) (j : Nat) : Nat := (c.val.getD j 0#u32).val

/-- Clause `k` of the interned clause set, as a common-source clause. -/
def readK (atoms : List At) (cls : List Cr) (k : Nat) : FCL :=
  let c := cls.getD k (Array.repeat 3#usize 0#u32)
  readC atoms (cb c 0) (cb c 1) (cb c 2)

/-- The source clause set the interned rows stand for. -/
def srcOf (atoms : List At) (cls : List Cr) : List FCL :=
  (List.range cls.length).map (readK atoms cls)

/-- The EL ontology of the Rust vectors (`⊤ = 0`, `⊥ = 1`). -/
def ontO (o : NfOut) : List Cl :=
  ont { absO o with nf5 := [] } (o.nf3.val.map h3) (o.nf5.val.map (·.val))

structure AInv (A : List Nat → Nat) (atoms : List At) (cls : List Cr) (out : NfOut) (i : Nat) : Prop where
  le : i ≤ cls.length
  items : ∃ ps : List (ParsedItem × Ab), (∀ q ∈ ps, Emit A q.1 q.2) ∧
    absO out = Ab.sum (ps.map Prod.snd) ∧
    (∀ it ∈ ps.map Prod.fst, ∃ k < i, classifyClause (readK atoms cls k) = some it) ∧
    (out.res.val = [] → ∀ k < i, ∃ it ∈ ps.map Prod.fst, classifyClause (readK atoms cls k) = some it)
  nf3 : out.nf3.val = []
  tot : tot out ≤ i * (4 * atoms.length + 4)
  roles : out.roles.val.length ≤ i

theorem lift_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

theorem all_loop_spec {S : Type} (inst : NfAux S) (A : List Nat → Nat) (hA : AuxOK inst A)
    (atoms : Slice At) (cls : Slice Cr)
    (hcls : ∀ c ∈ cls.val, cb c 0 ≤ cb c 1 ∧ cb c 1 ≤ cb c 2 ∧ cb c 2 ≤ atoms.val.length)
    (hcap : cls.val.length * (4 * atoms.val.length + 9) ≤ Usize.max)
    (out : NfOut) (s : S) (i : Usize) (hI : AInv A atoms.val cls.val out i.val) :
    nf_all_loop inst atoms cls out s i ⦃ r => AInv A atoms.val cls.val r.1 cls.val.length ⦄ := by
  unfold nf_all_loop
  apply loop.spec_decr_nat (fun p : NfOut × S × Usize => cls.val.length - p.2.2.val)
    (fun p => AInv A atoms.val cls.val p.1 p.2.2.val)
  · rintro ⟨out, s, i⟩ hI
    simp only at hI ⊢
    unfold nf_all_loop.body
    have hle := hI.le
    by_cases hlt : i < Slice.len cls
    · rw [if_pos hlt]
      have hlt' : i.val < cls.val.length := by have := Slice.len_val cls; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec cls i hlt'); rintro c hc
      have hcb := hcls c (by rw [hc]; exact List.getElem_mem _)
      apply WP.spec_bind (a3g c 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (cast_us x0); rintro b0 hb0
      apply WP.spec_bind (a3g c 1#usize (by decide)); rintro x1 hx1
      apply WP.spec_bind (cast_us x1); rintro b1 hb1
      apply WP.spec_bind (a3g c 2#usize (by decide)); rintro x2 hx2
      apply WP.spec_bind (cast_us x2); rintro h1 hh1
      have e0 : b0.val = cb c 0 := by rw [hb0, hx0]; rfl
      have e1 : b1.val = cb c 1 := by rw [hb1, hx1]; rfl
      have e2 : h1.val = cb c 2 := by rw [hh1, hx2]; rfl
      apply WP.spec_bind (classify_spec atoms b0 b1 h1 (by omega) (by omega) (by omega))
      rintro code hcode
      apply WP.spec_bind (lift_spec (UScalar.cast .U32 i)); rintro i5 _
      have htot := hI.tot
      have hcap' : tot out + 4 * (b1.val - b0.val) + 4 ≤ Usize.max := by
        have h4 : 4 * (b1.val - b0.val) + 4 ≤ 4 * atoms.val.length + 4 := by omega
        have : (i.val + 1) * (4 * atoms.val.length + 4) ≤ cls.val.length * (4 * atoms.val.length + 9) :=
          Nat.mul_le_mul (by omega) (by omega)
        have : (i.val + 1) * (4 * atoms.val.length + 4) = i.val * (4 * atoms.val.length + 4) +
          (4 * atoms.val.length + 4) := by ring
        omega
      apply WP.spec_bind (emit_spec inst A hA atoms b0 b1 h1 i5 code out s hcode (by omega) (by omega) hcap')
      rintro ⟨o, s1⟩ hE
      obtain ⟨hn3, _, ht, hro, hcase⟩ := hE
      simp only at hn3 ht hro hcase
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)); rintro i6 hi6
      rw [WP.spec_ok]
      simp only
      have hi6' : i6.val = i.val + 1 := by simpa using hi6
      refine ⟨?_, by omega⟩
      rw [hi6']
      have hread : readK atoms.val cls.val i.val = readC atoms.val b0.val b1.val h1.val := by
        rw [readK, e0, e1, e2, List.getD_eq_getElem _ _ hlt', ← hc]
      have hroles := hI.roles
      refine ⟨by omega, ?_, by rw [hn3]; exact hI.nf3, ?_, by omega⟩
      · obtain ⟨ps, hE, hab, hits, hsrc⟩ := hI.items
        rcases hcase with ⟨_, hres, hab'⟩ | ⟨hres, it, d, hit, hem, hab'⟩
        · refine ⟨ps, hE, by rw [hab', hab], fun it h => ?_, fun h => ?_⟩
          · obtain ⟨k, hk, e⟩ := hits it h; exact ⟨k, by omega, e⟩
          · rw [hres] at h; simp at h
        · refine ⟨ps ++ [(it, d)], fun q hq => ?_, ?_, fun it' h => ?_, fun h k hk => ?_⟩
          · rcases List.mem_append.mp hq with hq | hq
            · exact hE q hq
            · simp at hq; rw [hq]; exact hem
          · rw [hab', hab, List.map_append, List.map_cons, List.map_nil, sum_snoc]
          · have hcl : classifyClause (readK atoms.val cls.val i.val) = some it := by
              rcases hcode with h0 | ⟨_, hcl⟩
              · exfalso; simp [codeItem, tagItem, h0] at hit
              · rw [hread, hcl, hit]
            simp only [List.map_append, List.mem_append, List.mem_singleton, List.map_cons,
              List.map_nil] at h
            rcases h with h | h
            · obtain ⟨k, hk, e⟩ := hits it' h; exact ⟨k, by omega, e⟩
            · exact ⟨i.val, by omega, by rw [h]; exact hcl⟩
          · rw [hres] at h
            have hcl : classifyClause (readK atoms.val cls.val i.val) = some it := by
              rcases hcode with h0 | ⟨_, hcl⟩
              · exfalso; simp [codeItem, tagItem, h0] at hit
              · rw [hread, hcl, hit]
            by_cases hki : k < i.val
            · obtain ⟨it', h1, h2⟩ := hsrc h k hki
              exact ⟨it', by simp [h1], h2⟩
            · have : k = i.val := by omega
              subst this
              exact ⟨it, by simp, hcl⟩
      · have : (i.val + 1) * (4 * atoms.val.length + 4) = i.val * (4 * atoms.val.length + 4) +
          (4 * atoms.val.length + 4) := by ring
        have h4 : 4 * (b1.val - b0.val) + 4 ≤ 4 * atoms.val.length + 4 := by omega
        omega
    · rw [if_neg hlt, WP.spec_ok]
      have : i.val = cls.val.length := by
        have : ¬ i.val < cls.val.length := fun h => hlt (by have := Slice.len_val cls; scalar_tac)
        omega
      rw [← this]; exact hI
  · exact hI

theorem ontO_eq {o1 o2 : NfOut} {d : Ab} {N3 : List T3} {P5 : List Nat}
    (hsh : o2 = { o1 with nf3 := o2.nf3, nf5 := o2.nf5, cn := o2.cn, rn := o2.rn, sk := o2.sk })
    (hab : absO o1 = d) (h3' : o2.nf3.val.map h3 = N3)
    (h5 : o2.nf5.val.map (·.val) = d.nf5 ++ P5) : ontO o2 = ont d N3 P5 := by
  have e1 : o2.nf1 = o1.nf1 := by have h := congrArg NfOut.nf1 hsh; exact h
  have e2 : o2.nf2 = o1.nf2 := by have h := congrArg NfOut.nf2 hsh; exact h
  have e4 : o2.nf4 = o1.nf4 := by have h := congrArg NfOut.nf4 hsh; exact h
  have e6 : o2.nf6 = o1.nf6 := by have h := congrArg NfOut.nf6 hsh; exact h
  have e7 : o2.nf7 = o1.nf7 := by have h := congrArg NfOut.nf7 hsh; exact h
  have er : o2.refl = o1.refl := by have h := congrArg NfOut.refl hsh; exact h
  subst hab
  unfold ontO ont
  rw [h3', h5]
  simp only [absO, e1, e2, e4, e6, e7, er, List.nil_append]

theorem tot_zero {o : NfOut} (h : tot o = 0) : absO o = {} ∧ o.res.val = [] ∧ o.nf3.val = [] ∧
    o.roles.val = [] := by
  unfold tot at h
  have h1 : o.nf1.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h2 : o.nf2.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h3' : o.nf3.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h4 : o.nf4.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h5 : o.nf5.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h6 : o.nf6.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h7 : o.nf7.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hr : o.refl.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hro : o.roles.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hf : o.fills.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hres : o.res.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨?_, hres, h3', hro⟩
  simp only [absO, h1, h2, h4, h5, h6, h7, hr, hro, hf, List.map_nil]

/-- **`to_nf`'s core is exact.** For a string layer meeting `AuxOK` (its
auxiliary concepts an injective `A` with values at least 2), clause rows in
range, the size bound, and every recognised item's concepts `Named` (at least
2 and no auxiliary value), `nf_all` returns (no panic), and when it answers
`true` with no residual clause, the EL ontology of the returned vectors has
exactly the source's entailments between named concepts and is inconsistent
exactly when the source is. -/
theorem nf_all_exact {S : Type} (inst : NfAux S) (A : List Nat → Nat) (hA : AuxOK inst A)
    (hAi : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p)
    (atoms : Slice At) (cls : Slice Cr)
    (hcls : ∀ c ∈ cls.val, cb c 0 ≤ cb c 1 ∧ cb c 1 ≤ cb c 2 ∧ cb c 2 ≤ atoms.val.length)
    (hcap : cls.val.length * (4 * atoms.val.length + 9) ≤ Usize.max)
    (hN : ∀ k < cls.val.length, ∀ it, classifyClause (readK atoms.val cls.val k) = some it →
      ∀ c ∈ itemConcepts it, Named A c)
    (width : Usize) (out : NfOut) (hout : tot out = 0) (s : S) :
    nf_all inst atoms cls width out s ⦃ r => r.1 = true → r.2.1.res.val = [] →
      (∀ a b, Named A a → Named A b →
        (Entails (srcOf atoms.val cls.val) a b ↔
          ELCompletion.EntailsSub (top := 0) (bottom := 1) (ontO r.2.1) a b)) ∧
      ((∀ (D : Type) [Nonempty D] (M : TModel D), (∀ c ∈ srcOf atoms.val cls.val, valid M c) → False) ↔
        ELCompletion.Unsatisfiable (top := 0) (bottom := 1) (ontO r.2.1)) ⦄ := by
  obtain ⟨hab0, hres0, hn30, hro0⟩ := tot_zero hout
  unfold nf_all
  have hI0 : AInv A atoms.val cls.val out (0#usize).val := by
    refine ⟨by simp, ⟨[], by simp, by rw [hab0]; rfl, by simp, by simp⟩, hn30, by rw [hout]; simp,
      by rw [hro0]; simp⟩
  apply WP.spec_bind (all_loop_spec inst A hA atoms cls hcls hcap out s 0#usize hI0)
  rintro ⟨o1, s1⟩ hI
  simp only at hI
  have hcap1 : tot o1 + 5 * o1.roles.val.length ≤ Usize.max := by
    have := hI.tot; have := hI.roles
    have : cls.val.length * (4 * atoms.val.length + 9) =
      cls.val.length * (4 * atoms.val.length + 4) + 5 * cls.val.length := by ring
    have : o1.roles.val.length * 5 ≤ cls.val.length * 5 := Nat.mul_le_mul_right _ (by omega)
    omega
  apply WP.spec_bind (pair_spec o1 width hcap1)
  rintro ⟨b, o2⟩ hP
  simp only at hP
  show WP.spec (ok (b, o2, s1)) _
  rw [WP.spec_ok]
  intro hb hres
  obtain ⟨hsh, _, N3, P5, e3, e5, hPair⟩ := hP hb
  obtain ⟨ps, hE, hab, hits, hsrc⟩ := hI.items
  have hres1 : o1.res.val = [] := by
    have : o2.res = o1.res := by have h := congrArg NfOut.res hsh; exact h
    rw [← this]; exact hres
  have hsrc' := hsrc hres1
  have hnf3 := hI.nf3
  have hont : ontO o2 = ont (Ab.sum (ps.map Prod.snd)) N3 P5 := by
    refine ontO_eq hsh hab (by rw [e3, hnf3]; simp) ?_
    rw [e5]
    have : (absO o1).nf5 = o1.nf5.val.map (·.val) := rfl
    rw [← this, hab]
  rw [hont]
  rw [hab] at hPair
  have hmem : ∀ c, c ∈ srcOf atoms.val cls.val ↔ ∃ k < cls.val.length, readK atoms.val cls.val k = c := by
    intro c; simp [srcOf]
  apply items_exact hAi hA2 hE hPair
  · intro it hit c hc
    obtain ⟨k, hk, e⟩ := hits it hit
    exact hN k (by have := hI.le; omega) it e c hc
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := (hmem c).mp hc
    exact hsrc' k hk
  · intro it hit
    obtain ⟨k, hk, e⟩ := hits it hit
    exact ⟨_, (hmem _).mpr ⟨k, hk, rfl⟩, e⟩

end NfCore
