import ContextCalculus.KoncludeHT.DCountPol
import ContextCalculus.KoncludeHT.DCountNV

/-!
# Non-vacuity of the forced-count theorems

A data atom `D` (10) with exactly two values (value space `Bool`, no count
axiom: an uncapped cell with two values, the case the port's "2 values per
cell" requirement leaves), data role `p` (5), TBox `A₀ ⊑ ≤2 p.D`, ABox
`A₀(a)`.  `qMax = 3`, so `DCount`'s `DMapOK … (qMax …)` fails
(`not_dmapP_qMax`); the forced count is 1 (`qForce_oP`), `DMapOK … 1`
holds, and `ddataC_exactP` applies (`dcountP_nonvacuous`).
-/

namespace ContextCalculus.KoncludeHT

namespace DCountPolNV

def sP : DSig := ⟨[5], [10], 20, [], [0], [0]⟩
def axP : List XGCI := [⟨.top, .atom 10⟩]
def extP (a : Nat) (_ : Bool) : Prop := a = 10
def oP : XTBox := ⟨[⟨.atom 0, .atMost 2 ⟨5, false⟩ (.atom 10)⟩], [], [], []⟩
def aP : XABox := ⟨[(0, .atom 0)], [], []⟩

theorem fragP : DFrag sP axP oP aP where
  datda := by decide
  orl := by simp [sP]
  oa := by simp [sP]
  gcis := by
    intro g hg; simp [oP] at hg; subst hg
    simp [XC.ObjC, sP, DRole, XC.DataC]
  axD := by
    intro g hg; simp [axP] at hg; subst hg; simp [XC.DataC, sP]
  rias := by simp [oP]
  trans := by simp [oP]
  types := by intro p hp; simp [aP] at hp; subst hp; simp [XC.ObjC, sP]
  roles := by simp [aP]
  diff := by simp [aP]

theorem qMax_oP : qMax oP aP = 3 := by
  simp [qMax, dqL, XC.dq, dcost, oP, aP]

theorem qForce_oP : qForce sP oP aP = 1 := by
  simp [qForce, fqL, XC.fq, oP, aP, sP]

/-- `DCount`'s hypothesis fails: the type `{D}` has two values, `qMax` asks
for three. -/
theorem not_dmapP_qMax : ¬ DMapOK sP extP axP [] (qMax oP aP) := by
  intro h
  obtain ⟨l, hnd, -, hlen⟩ := h.real (fun a => a = 10) (by
    intro g hg; simp [axP] at hg; subst hg; simp [DSatT])
  rw [qMax_oP] at hlen
  rcases hlen with hlen | ⟨p, hp, -⟩
  · have := DCountNV.bool_len hnd; omega
  · simp at hp

theorem dmapP_one : DMapOK sP extP axP [] 1 where
  valid := by
    intro g hg v; simp [axP] at hg; subst hg; simp [DSatT, extP]
  count := by simp
  real := by
    intro P hP
    have hB : P 10 := by simpa [DSatT] using hP ⟨.top, .atom 10⟩ (by simp [axP]) trivial
    refine ⟨[true], by simp, ?_, Or.inl (by simp)⟩
    intro v hv a ha
    simp [sP] at ha; subst ha
    simp [extP, hB]

end DCountPolNV

open DCountPolNV in
/-- **Non-vacuity of `ddataC_exactP`** where `ddataC_exact` does not
apply. -/
theorem dcountP_nonvacuous :
    ¬ DMapOK sP extP axP [] (qMax oP aP) ∧
    Acc (fun T' T => RNextC (xtop (dElimC sP axP [] oP))
        (nclFrag (dElimC sP axP [] oP) (dElimA sP aP) [0] []) T T') (NS.init (dElimA sP aP) [0]) ∧
    (RCloses (xtop (dElimC sP axP [] oP)) (nclFrag (dElimC sP axP [] oP) (dElimA sP aP) [0] [])
        (NS.init (dElimA sP aP) [0]) ↔ ¬ HasDModel sP extP oP aP) := by
  have hD : DMapOK sP extP axP [] (qForce sP oP aP) := by rw [qForce_oP]; exact dmapP_one
  obtain ⟨h1, -, h3⟩ := ddataC_exactP (inds := [0]) fragP (by simp)
    (fun n _ R hR => by simp [xtop, oP] at hR)
    (by intro g hg; simp [oP] at hg; subst hg
        exact ⟨by simp [XC.SOK], by simp [XC.SOK, Simple, xtop, oP]⟩)
    (by intro p hp; simp [aP] at hp; subst hp; trivial)
    (by simp [sP]) hD (i₀ := 0) (by simp [sP])
  exact ⟨not_dmapP_qMax, h1, h3⟩

end ContextCalculus.KoncludeHT
