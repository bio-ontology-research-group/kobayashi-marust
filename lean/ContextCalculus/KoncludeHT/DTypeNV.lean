import ContextCalculus.KoncludeHT.DType

/-!
# Non-vacuity of the datatype theorems

Data role `p` (name 5), data atom `D` (10) read as the even numbers, TBox
`A₀ ⊑ ≥2 p.D`, ABox `A₀(a)`: every hypothesis of `ddata_exact` holds
(each type of `D` has two values: `0, 2` or `1, 3`).
-/

namespace ContextCalculus.KoncludeHT

namespace DTypeNV

def sD : DSig := ⟨[5], [10], 20, [], [0], [0]⟩
def oD : XTBox := ⟨[⟨.atom 0, .atLeast 2 ⟨5, false⟩ (.atom 10)⟩], [], [], []⟩
def aD : XABox := ⟨[(0, .atom 0)], [], []⟩
def extD (a v : Nat) : Prop := a = 10 ∧ v % 2 = 0

theorem fragD : DFrag sD [] oD aD where
  datda := by decide
  orl := by simp [sD]
  oa := by simp [sD]
  gcis := by
    intro g hg; simp [oD] at hg; subst hg
    simp [XC.ObjC, sD, DRole, XC.DataC]
  axD := by simp
  rias := by simp [oD]
  trans := by simp [oD]
  types := by intro p hp; simp [aD] at hp; subst hp; simp [XC.ObjC, sD]
  roles := by simp [aD]
  diff := by simp [aD]

theorem qBoundD : qBound oD aD = 2 := by
  simp [qBound, dqL, oD, aD, XC.dq, dcost]

theorem realD : ∀ P : Nat → Prop, (∀ g ∈ ([] : List XGCI), DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List Nat, l.Nodup ∧ qBound oD aD ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ sD.da, (extD a v ↔ P a) := by
  intro P _
  rw [qBoundD]
  by_cases h : P 10
  · refine ⟨[0, 2], by simp, by simp, ?_⟩
    intro v hv a ha
    simp [sD] at ha; subst ha
    simp at hv
    rcases hv with rfl | rfl <;> simp [extD, h]
  · refine ⟨[1, 3], by simp, by simp, ?_⟩
    intro v hv a ha
    simp [sD] at ha; subst ha
    simp at hv
    rcases hv with rfl | rfl <;> simp [extD, h]

end DTypeNV

open DTypeNV in
/-- **Non-vacuity of `ddata_exact`**: a data cardinality over a datatype
with a two-value bound. -/
theorem ddata_nonvacuous :
    Acc (fun T' T => RNextC (xtop (dElim sD [] oD)) (nclFrag (dElim sD [] oD) (dElimA sD aD) [0] []) T T')
      (NS.init (dElimA sD aD) [0]) ∧
    (RCloses (xtop (dElim sD [] oD)) (nclFrag (dElim sD [] oD) (dElimA sD aD) [0] [])
        (NS.init (dElimA sD aD) [0]) ↔ ¬ HasDModel sD extD oD aD) := by
  obtain ⟨h1, -, h3⟩ := ddata_exact (inds := [0]) fragD
    (by intro g hg; simp [oD] at hg; subst hg
        exact ⟨trivial, fun R hR => by simp [xtop, oD] at hR, trivial⟩)
    (by intro p hp; simp [aD] at hp; subst hp; trivial)
    (by simp [sD]) (by simp) realD 0 (i₀ := 0) (by simp [sD])
  exact ⟨h1, h3⟩

end ContextCalculus.KoncludeHT
