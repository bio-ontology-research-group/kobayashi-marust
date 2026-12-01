import ELCore.Init
import IdxCore.Nf7
import FlatCore.Role
import NfCore.All

/-!
# The rule index meets `RulesOK`

`IR` is the `CoreRules` instance of the bare EL route's index, written over
the three proved tables (`idxcore::ix_build`, `idxcore::ix7_build`,
`rolecore::rc_build`) exactly as the Rust impl `CoreRules for Idx`
(`elcomplete.rs`) delegates to them. `rulesOK`: on tables built from the
vectors `o` of `nfcore::nf_all`, `IR` meets every field of
`ELCore.RulesOK` for the ontology `NfCore.ontO o`. `refl_ok`: the list of
`rc_reflexive` meets the seeding hypotheses `hrs`, `hrefl` of
`ELCore.core_init_exact`.
-/

namespace Join

open Aeneas Aeneas.Std Result ControlFlow
open ContextCalculus ELCore

/-- The index: per-trigger lists, NF7 table, role closure. -/
structure Idx where
  ix : idxcore.idxcore.IxCore
  ix7 : idxcore.idxcore.Ix7
  rc : flatcore.rolecore.RoleClosure

/-- The `CoreRules` instance of `Idx` (the Rust impl's delegations). -/
def IR : elcore.elcore.CoreRules Idx where
  nf1_sups := fun s d => idxcore.idxcore.ix_nf1_sups s.ix d
  nf2_cands := fun s d => idxcore.idxcore.ix_nf2_cands s.ix d
  nf5 := fun s d => idxcore.idxcore.ix_nf5 s.ix d
  nf3_edges := fun s d => idxcore.idxcore.ix_nf3_edges s.ix d
  nf4_axioms := fun s d => idxcore.idxcore.ix_nf4_axioms s.ix d
  has_nf4 := fun s => ok s.ix.has_nf4
  has_nf7 := fun s => ok s.ix7.any
  nf7_sups := fun s a b => idxcore.idxcore.ix7_sups s.ix7 a b
  role_supers := fun s r => flatcore.rolecore.rc_supers s.rc r

abbrev dr {T : Type} (v : alloc.vec.Vec T) : Slice T := alloc.vec.Vec.deref v

/-! ## Membership in `ontO` -/

section mem
variable (o : nfcore.nfcore.NfOut)

theorem m1 (x y : Nat) : ELCompletion.Clause.nf1 x y ∈ NfCore.ontO o ↔ IdxCore.Pr (dr o.nf1) x y := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, IdxCore.Pr, NfCore.h2, IdxCore.g2, eq_comm]

theorem m2 (x y z : Nat) : ELCompletion.Clause.nf2 x y z ∈ NfCore.ontO o ↔ IdxCore.Tr (dr o.nf2) x y z := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, IdxCore.Tr, NfCore.h3, IdxCore.g3, eq_comm]

theorem m3 (x y z : Nat) : ELCompletion.Clause.nf3 x y z ∈ NfCore.ontO o ↔ IdxCore.Tr (dr o.nf3) x y z := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, IdxCore.Tr, NfCore.h3, IdxCore.g3, eq_comm]

theorem m4 (x y z : Nat) : ELCompletion.Clause.nf4 x y z ∈ NfCore.ontO o ↔ IdxCore.Tr (dr o.nf4) x y z := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, IdxCore.Tr, NfCore.h3, IdxCore.g3, eq_comm]

theorem m5 (x : Nat) : ELCompletion.Clause.nf5 x ∈ NfCore.ontO o ↔ ∃ y ∈ (dr o.nf5).val, y.val = x := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, eq_comm]

theorem m6 (x y : Nat) : ELCompletion.Clause.nf6 x y ∈ NfCore.ontO o ↔
    ∃ a ∈ o.nf6.val, FlatCore.e2 a 0 = x ∧ FlatCore.e2 a 1 = y := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, NfCore.h2, FlatCore.e2, eq_comm]

theorem m7 (x y z : Nat) : ELCompletion.Clause.nf7 x y z ∈ NfCore.ontO o ↔ IdxCore.Tr (dr o.nf7) x y z := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, IdxCore.Tr, NfCore.h3, IdxCore.g3, eq_comm]

theorem mr (x : Nat) : ELCompletion.Clause.reflexive x ∈ NfCore.ontO o ↔ ∃ y ∈ (dr o.refl).val, y.val = x := by
  simp [NfCore.ontO, NfCore.ont, NfCore.absO, eq_comm]

end mem

theorem s6_mem {L : List (Array U32 2#usize)} {u w : Nat} :
    w ∈ FlatCore.S6 L u ↔ ∃ a ∈ L, FlatCore.e2 a 0 = u ∧ FlatCore.e2 a 1 = w := by
  simp only [FlatCore.S6, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, h0⟩, h1⟩; exact ⟨a, ha, h0, h1⟩
  · rintro ⟨a, ha, h0, h1⟩; exact ⟨a, ⟨ha, h0⟩, h1⟩

/-- Edges along the NF6 closure. -/
theorem reach_edge (o : nfcore.nfcore.NfOut) {r x : Nat} (h : FlatCore.Reach (FlatCore.S6 o.nf6.val) r x)
    {a t : Nat} (he : ELCompletion.Edge TOP BOT (NfCore.ontO o) a r t) :
    ELCompletion.Edge TOP BOT (NfCore.ontO o) a x t := by
  induction h with
  | single hs =>
    obtain ⟨p, hp, h0, h1⟩ := s6_mem.mp hs
    exact ELCompletion.Edge.nf6 he ((m6 o _ _).mpr ⟨p, hp, h0, h1⟩)
  | tail _ hs ih =>
    obtain ⟨p, hp, h0, h1⟩ := s6_mem.mp hs
    exact ELCompletion.Edge.nf6 ih ((m6 o _ _).mpr ⟨p, hp, h0, h1⟩)

theorem vals_mem {l : List U32} {x : Nat} : x ∈ FlatCore.vals l ↔ ∃ y ∈ l, y.val = x := by
  simp [FlatCore.vals]

/-- **The index meets `RulesOK`.** -/
theorem rulesOK (o : nfcore.nfcore.NfOut) (W : Nat) (ix : idxcore.idxcore.IxCore) (ix7 : idxcore.idxcore.Ix7)
    (rc : flatcore.rolecore.RoleClosure)
    (hH : IdxCore.BuildHyp (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) W)
    (hok : IdxCore.IxOK (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) W ix)
    (hH7 : IdxCore.Build7Hyp (dr o.nf7) W) (hok7 : IdxCore.Ix7OK (dr o.nf7) W ix7)
    (h6 : ∀ a ∈ o.nf6.val, FlatCore.e2 a 0 < W)
    (hrc : FlatCore.RcInv (FlatCore.S6 o.nf6.val) W W rc.off rc.data) :
    RulesOK IR ⟨ix, ix7, rc⟩ (NfCore.ontO o) := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, ?_, ?_,
    fun r₁ r₂ => ?_, fun r => ?_⟩
  · show WP.spec (idxcore.idxcore.ix_nf1_sups ix d) _
    apply WP.spec_mono (IdxCore.nf1_sups_spec hok hH d)
    intro s hs n; rw [hs n]; simp only []; rw [m1]
  · show WP.spec (idxcore.idxcore.ix_nf2_cands ix d) _
    apply WP.spec_mono (IdxCore.nf2_cands_spec hok hH d)
    rintro s ⟨hs, hsrt⟩
    exact ⟨fun x e => by rw [hs x e]; simp only []; rw [m2, m2], hsrt⟩
  · show WP.spec (idxcore.idxcore.ix_nf5 ix d) _
    apply WP.spec_mono (IdxCore.nf5_spec hok hH d)
    intro b hb; rw [hb, m5]
  · show WP.spec (idxcore.idxcore.ix_nf3_edges ix d) _
    apply WP.spec_mono (IdxCore.nf3_edges_spec hok hH d)
    intro s hs x e; rw [hs x e]; simp only []; rw [m3]
  · show WP.spec (idxcore.idxcore.ix_nf4_axioms ix d) _
    apply WP.spec_mono (IdxCore.nf4_axioms_spec hok hH d)
    intro s hs x e; rw [hs x e]; simp only []; rw [m4]
  · show WP.spec (ok ix.has_nf4) _
    rw [WP.spec_ok]
    intro h x y z hm
    exact IdxCore.has_nf4_spec hok h x y z ((m4 o _ _ _).mp hm)
  · show WP.spec (ok ix7.any) _
    rw [WP.spec_ok]
    intro h x y z hm
    obtain ⟨a, ha, -⟩ := (m7 o _ _ _).mp hm
    have := hok7.any.mpr (List.ne_nil_of_mem ha)
    rw [h] at this; cases this
  · show WP.spec (idxcore.idxcore.ix7_sups ix7 r₁ r₂) _
    apply WP.spec_mono (IdxCore.sups7_spec hok7 hH7 r₁ r₂)
    intro s hs n; rw [hs n]; simp only []; rw [m7]
  · show WP.spec (flatcore.rolecore.rc_supers rc r) _
    apply WP.spec_mono (FlatCore.rc_supers_spec rc hrc r)
    rintro s ⟨hin, hout, -⟩
    refine ⟨fun x hx a t he => ?_, fun t ht => ?_, fun ⟨r₁, r₂, hc⟩ => ?_⟩
    · by_cases hr : r.val < W
      · rcases (hin hr x.val).mp (vals_mem.mpr ⟨x, hx, rfl⟩) with h | h
        · rw [h]; exact he
        · exact reach_edge o h he
      · rw [hout hr] at hx; cases hx
    · obtain ⟨p, hp, h0, h1⟩ := (m6 o _ _).mp ht
      have hr : r.val < W := h0 ▸ h6 p hp
      exact vals_mem.mp ((hin hr t).mpr (Or.inr (Relation.TransGen.single
        (s6_mem.mpr ⟨p, hp, h0, h1⟩))))
    · obtain ⟨a, ha, -, -, h2⟩ := (m7 o _ _ _).mp hc
      have hr : r.val < W := h2 ▸ hH7.ids a ha 2 (by omega)
      exact vals_mem.mp ((hin hr r.val).mpr (Or.inl rfl))

/-- **The self-edge roles.** -/
theorem refl_ok (o : nfcore.nfcore.NfOut) (W : Nat) (rl : alloc.vec.Vec U32)
    (hrefl : ∀ y ∈ o.refl.val, y.val < W)
    (hl : ∀ x, x ∈ FlatCore.vals rl.val ↔ ∃ r0 ∈ (dr o.refl).val, r0.val < W ∧
      (x = r0.val ∨ FlatCore.Reach (FlatCore.S6 o.nf6.val) r0.val x)) :
    (∀ r ∈ (dr rl).val, ∀ a, ELCompletion.Edge TOP BOT (NfCore.ontO o) a r.val a) ∧
    (∀ {r}, ELCompletion.Clause.reflexive r ∈ NfCore.ontO o → ∃ x ∈ (dr rl).val, x.val = r) := by
  refine ⟨fun r hr a => ?_, fun {r} hm => ?_⟩
  · have hr' : r ∈ rl.val := by simpa using hr
    obtain ⟨r0, h0, -, h⟩ := (hl r.val).mp (vals_mem.mpr ⟨r, hr', rfl⟩)
    have hb : ELCompletion.Edge TOP BOT (NfCore.ontO o) a r0.val a :=
      ELCompletion.Edge.reflexive a ((mr o _).mpr ⟨r0, h0, rfl⟩)
    rcases h with h | h
    · rw [h]; exact hb
    · exact reach_edge o h hb
  · obtain ⟨y, hy, rfl⟩ := (mr o _).mp hm
    have hy' : y ∈ o.refl.val := by simpa using hy
    obtain ⟨x, hx, hxv⟩ := vals_mem.mp ((hl y.val).mpr ⟨y, hy, hrefl y hy', Or.inl rfl⟩)
    exact ⟨x, by simpa using hx, hxv⟩

end Join
