import ContextCalculus.KoncludeHT.DCountDisj
import ContextCalculus.KoncludeHT.DCountNV

/-!
# Non-vacuity of `ddataC_disj_exact`: the shape of the counterexample `d17`

`xsd:boolean` as in `DCountNV` (atoms `B` 10, `T` 11 for `"true"`, `F` 12;
count axioms `(T, 1)`, `(F, 1)`), two disjoint data roles `p` (5), `q` (6)
below a data super-role `u` (7), TBox `A₀ ⊑ ∃p.T`, `A₀ ⊑ ∃q.T`, ABox
`A₀(a)`.  Every hypothesis of `ddataC_disj_exact` holds; the input has no
two-sorted model with the disjointness (both values would be `true`), so the
search with the disjointness clash closes.  Without the count axioms on the
super-role `u` the translation would have a model (one `T`-successor per
role), which is the gap `d17` exploits.
-/

namespace ContextCalculus.KoncludeHT

namespace DCountDisjNV

open DCountNV

def sJ : DSig := ⟨[5, 6, 7], [10, 11, 12], 20, [], [0, 1], [0]⟩

def oJ : XTBox := ⟨[⟨.atom 0, .some ⟨5, false⟩ (.atom 11)⟩, ⟨.atom 0, .some ⟨6, false⟩ (.atom 11)⟩],
  [⟨⟨5, false⟩, ⟨7, false⟩⟩, ⟨⟨6, false⟩, ⟨7, false⟩⟩], [], []⟩

def aJ : XABox := ⟨[(0, .atom 0)], [], []⟩

def djJ : List (Role × Role) := [(⟨5, false⟩, ⟨6, false⟩)]

theorem fragJ : DFrag sJ axB oJ aJ where
  datda := by decide
  orl := by simp [sJ]
  oa := by simp [sJ]
  gcis := by
    intro g hg
    simp only [oJ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [XC.ObjC, sJ, DRole, XC.DataC]
  axD := by
    intro g hg
    simp only [axB, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [XC.DataC, sJ]
  rias := by
    intro a ha
    simp only [oJ, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [DRole, sJ]
  trans := by simp [oJ]
  types := by intro p hp; simp [aJ] at hp; subst hp; simp [XC.ObjC, sJ]
  roles := by simp [aJ]
  diff := by simp [aJ]

theorem noModelJ : ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ Bool)), IsDModel sJ extB oJ aJ I ∧
    I.modelsDisj djJ := by
  rintro ⟨Ob, I, hM, hd⟩
  obtain ⟨o, ho⟩ := hM.ind 0
  have h0 : I.sat (.atom 0) (.inl o) := by
    have := hM.abox.1 (0, .atom 0) (by simp [aJ]); rw [← ho]; exact this
  obtain ⟨y1, r1, s1⟩ := hM.gcis ⟨.atom 0, .some ⟨5, false⟩ (.atom 11)⟩ (by simp [oJ]) o h0
  obtain ⟨y2, r2, s2⟩ := hM.gcis ⟨.atom 0, .some ⟨6, false⟩ (.atom 11)⟩ (by simp [oJ]) o h0
  obtain ⟨o1, v1, h1, rfl⟩ := hM.dsort 5 (by simp [sJ]) _ _ ((rel_pos _ _ _ _).1 r1)
  obtain ⟨o2, v2, h2, rfl⟩ := hM.dsort 6 (by simp [sJ]) _ _ ((rel_pos _ _ _ _).1 r2)
  have e1 : extB 11 v1 := (hM.datom 11 (by simp [sJ]) v1).1 s1
  have e2 : extB 11 v2 := (hM.datom 11 (by simp [sJ]) v2).1 s2
  have hv1 : v1 = true := by simpa [extB] using e1
  have hv2 : v2 = true := by simpa [extB] using e2
  subst hv1; subst hv2
  exact hd (⟨5, false⟩, ⟨6, false⟩) (by simp [djJ]) _ _ ⟨r1, r2⟩

end DCountDisjNV

open DCountNV DCountDisjNV in
/-- **Non-vacuity of `ddataC_disj_exact`**: two disjoint boolean data roles
both forced to `"true"`; the search closes. -/
theorem ddataC_disj_nonvacuous :
    Acc (fun T' T => RNextD (xtop (dElimC sJ axB caxB oJ))
      (nclFrag (dElimC sJ axB caxB oJ) (dElimA sJ aJ) [0] []) djJ T T')
      (NS.init (dElimA sJ aJ) [0]) ∧
    RClosesD (xtop (dElimC sJ axB caxB oJ)) (nclFrag (dElimC sJ axB caxB oJ) (dElimA sJ aJ) [0] [])
      djJ (NS.init (dElimA sJ aJ) [0]) := by
  have hsim : ∀ (T : XTerm), T.trans = [] → ∀ r, Simple T r := fun T hT r R hR => by
    rw [hT] at hR; simp at hR
  obtain ⟨h1, h2⟩ := ddataC_disj_exact (V := Bool) (ext := extB) (inds := [0]) (dj := djJ) fragJ
    (cD sJ rfl) (fun n _ => hsim _ rfl _)
    (by intro g hg
        simp only [oJ, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact ⟨trivial, trivial⟩)
    (by intro p hp; simp [aJ] at hp; subst hp; trivial)
    (by simp [sJ])
    (by intro p hp; simp [djJ] at hp; subst hp; right; simp [DRole, sJ])
    (fun _ _ => ⟨hsim _ rfl _, hsim _ rfl _⟩)
    (by decide) (u := 7) ⟨by simp [sJ], by
      intro n hn; simp only [sJ, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> simp [oJ]⟩
    (dmapB sJ rfl _) (i₀ := 0) (by simp [sJ])
  exact ⟨h1, h2.2 noModelJ⟩

end ContextCalculus.KoncludeHT
