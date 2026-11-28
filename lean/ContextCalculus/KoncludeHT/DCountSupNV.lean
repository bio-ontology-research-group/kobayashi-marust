import ContextCalculus.KoncludeHT.DCountSup
import ContextCalculus.KoncludeHT.DCountDisjNV

/-!
# Non-vacuity of `ddataC_disj_exact_fresh`: `d17` without a super-role

The input of `DCountDisjNV` as a user would write it: two disjoint boolean
data roles `p` (5), `q` (6) and **no** data super-role, TBox `A₀ ⊑ ∃p.T`,
`A₀ ⊑ ∃q.T`, ABox `A₀(a)`.  The translation adds the fresh super-role
`u` = 7 (`supS`, `supO`); every hypothesis of `ddataC_disj_exact_fresh`
holds, the input has no two-sorted model with the disjointness, and the
search on the extended translation closes.
-/

namespace ContextCalculus.KoncludeHT

namespace DCountSupNV

open DCountNV DCountDisjNV

def sU : DSig := ⟨[5, 6], [10, 11, 12], 20, [], [0, 1], [0]⟩

def oU : XTBox := ⟨[⟨.atom 0, .some ⟨5, false⟩ (.atom 11)⟩, ⟨.atom 0, .some ⟨6, false⟩ (.atom 11)⟩],
  [], [], []⟩

theorem fragU : DFrag sU axB oU aJ where
  datda := by decide
  orl := by simp [sU]
  oa := by simp [sU]
  gcis := by
    intro g hg
    simp only [oU, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [XC.ObjC, sU, DRole, XC.DataC]
  axD := by
    intro g hg
    simp only [axB, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [XC.DataC, sU]
  rias := by simp [oU]
  trans := by simp [oU]
  types := by intro p hp; simp [aJ] at hp; subst hp; simp [XC.ObjC, sU]
  roles := by simp [aJ]
  diff := by simp [aJ]

theorem noModelU : ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ Bool)), IsDModel sU extB oU aJ I ∧
    I.modelsDisj djJ := by
  rintro ⟨Ob, I, hM, hd⟩
  obtain ⟨o, ho⟩ := hM.ind 0
  have h0 : I.sat (.atom 0) (.inl o) := by
    have := hM.abox.1 (0, .atom 0) (by simp [aJ]); rw [← ho]; exact this
  obtain ⟨y1, r1, s1⟩ := hM.gcis ⟨.atom 0, .some ⟨5, false⟩ (.atom 11)⟩ (by simp [oU]) o h0
  obtain ⟨y2, r2, s2⟩ := hM.gcis ⟨.atom 0, .some ⟨6, false⟩ (.atom 11)⟩ (by simp [oU]) o h0
  obtain ⟨o1, v1, h1, rfl⟩ := hM.dsort 5 (by simp [sU]) _ _ ((rel_pos _ _ _ _).1 r1)
  obtain ⟨o2, v2, h2, rfl⟩ := hM.dsort 6 (by simp [sU]) _ _ ((rel_pos _ _ _ _).1 r2)
  have e1 : extB 11 v1 := (hM.datom 11 (by simp [sU]) v1).1 s1
  have e2 : extB 11 v2 := (hM.datom 11 (by simp [sU]) v2).1 s2
  have hv1 : v1 = true := by simpa [extB] using e1
  have hv2 : v2 = true := by simpa [extB] using e2
  subst hv1; subst hv2
  exact hd (⟨5, false⟩, ⟨6, false⟩) (by simp [djJ]) _ _ ⟨r1, r2⟩

end DCountSupNV

open DCountNV DCountDisjNV DCountSupNV in
/-- **Non-vacuity of `ddataC_disj_exact_fresh`**: two disjoint boolean data
roles both forced to `"true"`, no super-role in the input; the search on the
translation with the fresh super-role `7` closes. -/
theorem ddataC_disj_fresh_nonvacuous :
    Acc (fun T' T => RNextD (xtop (dElimC (supS sU 7) axB caxB (supO sU oU 7)))
      (nclFrag (dElimC (supS sU 7) axB caxB (supO sU oU 7)) (dElimA (supS sU 7) aJ) [0] []) djJ T T')
      (NS.init (dElimA (supS sU 7) aJ) [0]) ∧
    RClosesD (xtop (dElimC (supS sU 7) axB caxB (supO sU oU 7)))
      (nclFrag (dElimC (supS sU 7) axB caxB (supO sU oU 7)) (dElimA (supS sU 7) aJ) [0] [])
      djJ (NS.init (dElimA (supS sU 7) aJ) [0]) := by
  have hsim : ∀ r, Simple (xtop oU) r := fun r R hR => by simp [xtop, oU] at hR
  obtain ⟨h1, h2⟩ := ddataC_disj_exact_fresh (V := Bool) (ext := extB) (inds := [0]) (dj := djJ)
    fragU (cD sU rfl) (fun n _ => hsim _)
    (by intro g hg
        simp only [oU, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact ⟨trivial, trivial⟩)
    (by intro p hp; simp [aJ] at hp; subst hp; trivial)
    (by simp [sU])
    (by intro p hp; simp [djJ] at hp; subst hp; right; simp [DRole, sU])
    (fun _ _ => ⟨hsim _, hsim _⟩)
    (u := 7) ⟨by simp [sU], by simp [sU], by simp [oU]⟩
    (dmapB sU rfl _) (i₀ := 0) (by simp [sU])
  exact ⟨h1, h2.2 noModelU⟩

end ContextCalculus.KoncludeHT
