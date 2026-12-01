import Join.Rules
import NfCore.Readout

/-!
# The bare EL route in one theorem

`rest` is the part of `classify_inner_mode_dense` after `to_nf`, as the Rust
runs it: the index (`ix_build`, `ix7_build`, `rc_graph`, `rc_build`,
`rc_reflexive`; `elcomplete::build_idx`), the seeding (`core_seed_labels`,
`core_seed_reflexive`) and the rule loop (`core_saturate`), with the
`CoreRules` instance `Join.IR`.

* `rest_exact`: for normal forms `o` whose ids are below the width and a
  context list meeting the seeding conditions (`RouteHyp`), `rest` returns
  and its labels are exact for `NfCore.ontO o`.
* `route_exact`: **from the interned clause rows to the published rows.**
  `nf_all` returns; when it answers with no residual clause, then for every
  width and context list meeting `RouteHyp`, `rest` returns, and for every
  source concept `a` among the contexts:
  - the row `nf_row` of `a`'s label lists, together with `⊥`, exactly the
    source concepts `b ≠ a` with `a ⊑ b` entailed by the source clauses;
  - `nf_flag` on the label of `⊤` answers exactly when the source clauses
    have no model.
  The label slices handed to the readout are taken as exact copies of the
  labels (the trusted hash-set copy).
-/

namespace Join

open Aeneas Aeneas.Std Result ControlFlow
open ContextCalculus ELCore
open ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy
open ContextCalculus.ELCommonSourceRecognizerCopy.Source

variable {L K : Type}

/-- The route after `to_nf`. -/
def rest (IL : elcore.elcore.CoreLabels L) (IK : elcore.elcore.CoreLinks K)
    (o : nfcore.nfcore.NfOut) (W : Usize) (seen : Slice U32) (stack outb : alloc.vec.Vec U32)
    (l : L) (k : K) (cs : Slice U32) : Result (L × K) := do
  let ix ← idxcore.idxcore.ix_build (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) W
  let ix7 ← idxcore.idxcore.ix7_build (dr o.nf7) W
  let g ← flatcore.rolecore.rc_graph (dr o.nf6) W
  let (rc, _, _, _) ← flatcore.rolecore.rc_build g seen stack outb
  let rl ← flatcore.rolecore.rc_reflexive rc (dr o.refl)
  let l1 ← elcore.elcore.core_seed_labels IL l cs
  let (l2, k2) ← elcore.elcore.core_seed_reflexive IL IK l1 k cs (dr rl)
  elcore.elcore.core_saturate IR IL IK ⟨ix, ix7, rc⟩ l2 k2

/-- What the route needs of the normal forms, the width and the contexts:
every id below the width (the Rust width is the largest id plus one), the
counts in range (asserted in `build_idx`), the contexts below the width,
every NF3 filler a context other than `⊥`, `⊤` a context. -/
structure RouteHyp (o : nfcore.nfcore.NfOut) (W : Nat) (cs : Slice U32) : Prop where
  hH : IdxCore.BuildHyp (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) W
  hH7 : IdxCore.Build7Hyp (dr o.nf7) W
  h6 : ∀ a ∈ o.nf6.val, FlatCore.e2 a 0 < W ∧ FlatCore.e2 a 1 < W
  hr : ∀ y ∈ o.refl.val, y.val < W
  hW : 2 ≤ W
  hNN : W * W + 1 ≤ Usize.max
  h6c : o.nf6.val.length + W < Usize.max
  hrc : o.refl.val.length * W ≤ Usize.max
  hcs : ∀ x ∈ cs.val, x.val < W
  hfill : ∀ {s r f}, ELCompletion.Clause.nf3 s r f ∈ NfCore.ontO o → (∃ x ∈ cs.val, x.val = f) ∧ f ≠ BOT
  htop : ∃ x ∈ cs.val, x.val = TOP

theorem ontLt (o : nfcore.nfcore.NfOut) (W : Nat) (cs : Slice U32) (h : RouteHyp o W cs) :
    OntLt W (NfCore.ontO o) := by
  intro c hc
  cases c with
  | nf1 x y =>
    obtain ⟨a, ha, rfl, rfl⟩ := (m1 o x y).mp hc
    exact ⟨h.hH.i1 a ha 0 (by omega), h.hH.i1 a ha 1 (by omega)⟩
  | nf2 x y z =>
    obtain ⟨a, ha, rfl, rfl, rfl⟩ := (m2 o x y z).mp hc
    exact ⟨h.hH.i2 a ha 0 (by omega), h.hH.i2 a ha 1 (by omega), h.hH.i2 a ha 2 (by omega)⟩
  | nf3 x y z =>
    obtain ⟨a, ha, rfl, rfl, rfl⟩ := (m3 o x y z).mp hc
    exact ⟨h.hH.i3 a ha 0 (by omega), h.hH.i3 a ha 1 (by omega), h.hH.i3 a ha 2 (by omega)⟩
  | nf4 x y z =>
    obtain ⟨a, ha, rfl, rfl, rfl⟩ := (m4 o x y z).mp hc
    exact ⟨h.hH.i4 a ha 0 (by omega), h.hH.i4 a ha 1 (by omega), h.hH.i4 a ha 2 (by omega)⟩
  | nf5 x =>
    obtain ⟨a, ha, rfl⟩ := (m5 o x).mp hc
    exact h.hH.i5 a ha
  | nf6 x y =>
    obtain ⟨a, ha, rfl, rfl⟩ := (m6 o x y).mp hc
    exact h.h6 a ha
  | nf7 x y z =>
    obtain ⟨a, ha, rfl, rfl, rfl⟩ := (m7 o x y z).mp hc
    exact ⟨h.hH7.ids a ha 0 (by omega), h.hH7.ids a ha 1 (by omega), h.hH7.ids a ha 2 (by omega)⟩
  | reflexive x =>
    obtain ⟨a, ha, rfl⟩ := (mr o x).mp hc
    exact h.hr a (by simpa using ha)

/-- **After `to_nf`: index, seeding, loop.** -/
theorem rest_exact {IL : elcore.elcore.CoreLabels L} {IK : elcore.elcore.CoreLinks K}
    {sub : L → Nat → Nat → Prop} {queue : L → List Item}
    {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}
    (o : nfcore.nfcore.NfOut) (W : Usize) (cs : Slice U32) (hR : RouteHyp o W.val cs)
    (hL : LabelsOK W.val IL sub queue) (hK : LinksOK W.val IK edge prop)
    (seen : Slice U32) (hseen : seen.length = W.val) (stack outb : alloc.vec.Vec U32)
    (l : L) (k : K)
    (hs : ∀ a b, ¬ sub l a b) (he : ∀ a r b, ¬ edge k a r b) (hp : ∀ a r b, ¬ prop k a r b)
    (hq : queue l = []) :
    WP.spec (rest IL IK o W seen stack outb l k cs) fun p =>
      (∀ {a b}, (∃ x ∈ cs.val, x.val = a) → a ≠ BOT →
        (ELCompletion.EntailsSub (top := TOP) (bottom := BOT) (NfCore.ontO o) a b ↔
          sub p.1 a BOT ∨ sub p.1 a b)) ∧
      (ELCompletion.Unsatisfiable (top := TOP) (bottom := BOT) (NfCore.ontO o) ↔ sub p.1 TOP BOT) := by
  have h6d : (dr o.nf6).val = o.nf6.val := IdxCore.dv _
  have hrd : (dr o.refl).val = o.refl.val := IdxCore.dv _
  unfold rest
  apply WP.spec_bind (IdxCore.build_spec _ _ _ _ _ W hR.hH)
  rintro ix hok
  apply WP.spec_bind (IdxCore.build7_spec _ W hR.hH7)
  rintro ix7 hok7
  apply WP.spec_bind (FlatCore.graph_spec (dr o.nf6) W
    (fun a ha => (hR.h6 a (by rw [h6d] at ha; exact ha)).1)
    (by rw [h6d]; have := hR.h6c; omega))
  rintro g ⟨hgl, hgv⟩
  rw [h6d] at hgv
  have hG := FlatCore.vv_graphOK g W.val (FlatCore.S6 o.nf6.val) hgl hgv (fun v hv w hw => by
    obtain ⟨a, ha, -, rfl⟩ := s6_mem.mp hw
    exact (hR.h6 a ha).2)
  have hE : FlatCore.edges (FlatCore.S6 o.nf6.val) W.val + W.val ≤ Usize.max := by
    have := FlatCore.edges_S6_le o.nf6.val W.val; have := hR.h6c; omega
  have hN : W.val ≤ U32.max + 1 := by have := hR.hH.kw; omega
  apply WP.spec_bind (FlatCore.rc_build_spec g hG hE hN hR.hNN seen hseen stack outb)
  rintro ⟨rc, s1, s2, s3⟩ hrc
  apply WP.spec_bind (FlatCore.rc_reflexive_spec rc hrc (dr o.refl) (by rw [hrd]; exact hR.hrc))
  rintro rl hl
  obtain ⟨hrs, hrefl⟩ := refl_ok o W.val rl hR.hr hl
  exact core_init_exact hL hK
    (rulesOK o W.val ix ix7 rc hR.hH hok hR.hH7 hok7 (fun a ha => (hR.h6 a ha).1) hrc)
    l k cs (dr rl) (ontLt o W.val cs hR) hR.hW hs he hp hq hR.hcs hR.hfill hR.htop hrs hrefl

/-- **The bare EL route, from the interned clause rows to the published rows.** -/
theorem route_exact {S : Type} (inst : nfcore.nfcore.NfAux S) (A : List Nat → Nat)
    (hA : NfCore.AuxOK inst A) (hAi : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p)
    (atoms : Slice NfCore.At) (cls : Slice NfCore.Cr)
    (hcls : ∀ c ∈ cls.val, NfCore.cb c 0 ≤ NfCore.cb c 1 ∧ NfCore.cb c 1 ≤ NfCore.cb c 2 ∧
      NfCore.cb c 2 ≤ atoms.val.length)
    (hcap : cls.val.length * (4 * atoms.val.length + 9) ≤ Usize.max)
    (hN : ∀ k < cls.val.length, ∀ it, classifyClause (NfCore.readK atoms.val cls.val k) = some it →
      ∀ c ∈ itemConcepts it, NfCore.Named A c)
    (width : Usize) (out : nfcore.nfcore.NfOut) (hout : NfCore.tot out = 0) (s : S) :
    WP.spec (nfcore.nfcore.nf_all inst atoms cls width out s) fun r =>
      r.1 = true → r.2.1.res.val = [] →
      ∀ {IL : elcore.elcore.CoreLabels L} {IK : elcore.elcore.CoreLinks K}
        {sub : L → Nat → Nat → Prop} {queue : L → List Item}
        {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}
        (W : Usize) (cs : Slice U32), RouteHyp r.2.1 W.val cs →
        LabelsOK W.val IL sub queue → LinksOK W.val IK edge prop →
        ∀ (seen : Slice U32), seen.length = W.val → ∀ (stack outb : alloc.vec.Vec U32) (l : L) (k : K),
        (∀ a b, ¬ sub l a b) → (∀ a r b, ¬ edge k a r b) → (∀ a r b, ¬ prop k a r b) →
        queue l = [] →
        WP.spec (rest IL IK r.2.1 W seen stack outb l k cs) fun p =>
          -- the row of every source concept among the contexts
          (∀ (cid : U32) (sl : Slice U32), NfCore.Named A cid.val → (∃ x ∈ cs.val, x.val = cid.val) →
            ELCore.Lists sl.val (sub p.1 cid.val) →
            WP.spec (nfcore.nfcore.nf_row sl cid (alloc.vec.Vec.new U32)) fun row =>
              ∀ b, NfCore.Named A b → b ≠ cid.val →
                ((∃ d ∈ row.val, d.val = b) ∨ (∃ d ∈ row.val, d.val = BOT) ↔
                  Entails (NfCore.srcOf atoms.val cls.val) cid.val b)) ∧
          -- the inconsistency flag
          (∀ (sl : Slice U32), ELCore.Lists sl.val (sub p.1 TOP) →
            WP.spec (nfcore.nfcore.nf_flag sl) fun f =>
              (f = true ↔ ∀ (D : Type) [Nonempty D] (M : TModel D),
                (∀ c ∈ NfCore.srcOf atoms.val cls.val, valid M c) → False)) := by
  apply WP.spec_mono (NfCore.nf_all_exact inst A hA hAi hA2 atoms cls hcls hcap hN width out hout s)
  rintro ⟨b, o, s'⟩ hx hb hres IL IK sub queue edge prop W cs hR hL hK seen hseen stack outb l k
    hs he hp hq
  obtain ⟨hent, hun⟩ := hx hb hres
  apply WP.spec_mono (rest_exact o W cs hR hL hK seen hseen stack outb l k hs he hp hq)
  rintro p ⟨hlab, hunl⟩
  refine ⟨fun cid sl hna hcs hsl => ?_, fun sl hsl => ?_⟩
  · apply WP.spec_mono (NfCore.row_mem sl cid (alloc.vec.Vec.new U32) (by simp; try scalar_tac))
    intro row hrow bb hnb hne
    have hcb : cid.val ≠ BOT := by have := hna.1; simp only [BOT]; omega
    rw [hent _ _ hna hnb, hlab hcs hcb]
    have hrowv : ∀ v : Nat, v ≠ cid.val → v ≠ TOP →
        ((∃ d ∈ row.val, d.val = v) ↔ sub p.1 cid.val v) := by
      intro v hv1 hv2
      rw [← hsl v]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rcases (hrow d).mp hd with h | ⟨h, -, -⟩
        · simp at h
        · exact ⟨d, h, rfl⟩
      · rintro ⟨d, hd, rfl⟩
        refine ⟨d, (hrow d).mpr (Or.inr ⟨hd, fun h => hv1 (by rw [h]), hv2⟩), rfl⟩
    have hbt : bb ≠ TOP := by have := hnb.1; simp only [TOP]; omega
    rw [hrowv bb hne hbt, hrowv BOT (fun h => hcb h.symm) (by decide)]
    exact Or.comm
  · apply WP.spec_mono (NfCore.flag_spec sl)
    intro f hf
    have hb1 : nfcore.nfcore.NF_BOTTOM = 1#u32 := by unfold nfcore.nfcore.NF_BOTTOM; rfl
    rw [hf, hun, hunl, ← hsl BOT, hb1]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨x, hx, hxv⟩
      have : x = 1#u32 := UScalar.eq_of_val_eq (by rw [hxv]; rfl)
      rw [← this]; exact hx

end Join
