import ContextCalculus.KoncludeHT.RChain

/-!
# Non-vacuity of the role-chain theorems

A recursive regular chain: `R ∘ S ⊑ R` (with its inverse `S⁻ ∘ R⁻ ⊑ R⁻`),
TBox `A₀ ⊑ ∀R.A₁`, ABox `A₀(a)`, `R(a, b)`, `S(b, c)`, `¬A₁(c)`.  The
automaton of `R` reads `R S*` (states `0 -R-> 1`, `1 -S-> 1`, final `1`),
that of `R⁻` reads `S⁻* R⁻`.  Every hypothesis of `owl_rchain_exact` holds
(`rchain_hyps`), and the input is inconsistent only because of the chain
(`R(a, c)` follows from `R(a, b)`, `S(b, c)`), so the restricted search on
the translated input terminates and closes (`rchain_nonvacuous`).  The
word-state model of `QChain` could not run here: the words `R S^k` are
infinitely many.
-/

namespace ContextCalculus.KoncludeHT

namespace RChainNV

def rR : Role := ⟨0, false⟩
def rS : Role := ⟨1, false⟩
def rRi : Role := ⟨0, true⟩
def rSi : Role := ⟨1, true⟩

def oC : XTBox :=
  ⟨[⟨.atom 0, .all rR (.atom 1)⟩], [], [], [⟨[rR, rS], rR⟩, ⟨[rSi, rRi], rRi⟩]⟩

def aC : XABox := ⟨[(0, .atom 0), (2, .not (.atom 1))], [(rR, 0, 1), (rS, 1, 2)], []⟩

def a1 : Aut := ⟨0, [(0, rR, 1), (1, rS, 1)], [1]⟩
def a2 : Aut := ⟨0, [(0, rSi, 0), (0, rRi, 1)], [1]⟩

def autC (r : Role) : Option Aut := if r = rR then some a1 else if r = rRi then some a2 else none

theorem subRole_nil {r s : Role} (h : SubRole [] r s) : r = s := by
  induction h with
  | refl => rfl
  | step _ hm _ => simp at hm

theorem autC_some {r : Role} {A : Aut} (h : autC r = some A) :
    (r = rR ∧ A = a1) ∨ (r = rRi ∧ A = a2) := by
  unfold autC at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem sound1 {D : Type} (I : XInterp D) (hrb : I.RBox oC) :
    ∀ q x y, I.Run a1 q x y → (q = 0 → I.rel rR x y) ∧ (q = 1 → ∀ z, I.rel rR z x → I.rel rR z y) := by
  intro q x y h
  induction h with
  | fin hq =>
      simp [a1] at hq; subst hq
      exact ⟨by simp, fun _ z hz => hz⟩
  | step ht hr _ ih =>
      simp [a1] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨fun _ => ih.2 rfl _ hr, by simp⟩
      · refine ⟨by simp, fun _ z hz => ih.2 rfl z ?_⟩
        exact hrb.2.2 ⟨[rR, rS], rR⟩ (by simp [oC]) _ _ ⟨_, hz, _, hr, rfl⟩

theorem sound2 {D : Type} (I : XInterp D) (hrb : I.RBox oC) :
    ∀ q x y, I.Run a2 q x y → (q = 0 → I.rel rRi x y) ∧ (q = 1 → x = y) := by
  intro q x y h
  induction h with
  | fin hq =>
      simp [a2] at hq; subst hq
      exact ⟨by simp, fun _ => rfl⟩
  | step ht hr hrun ih =>
      simp [a2] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨fun _ => ?_, by simp⟩
        exact hrb.2.2 ⟨[rSi, rRi], rRi⟩ (by simp [oC]) _ _ ⟨_, hr, _, ih.1 rfl, rfl⟩
      · refine ⟨fun _ => ?_, by simp⟩
        rw [← ih.2 rfl]; exact hr

theorem regC : RegAut oC autC where
  inv := by
    intro ch hch
    simp only [oC, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> simp [oC, Chain.inv, rR, rS, rRi, rSi, Role.inverse]
  none := by
    intro r hr ch hch hsub
    have := subRole_nil hsub
    simp only [oC, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> subst this <;> simp [autC, rR, rRi] at hr
  start := by
    intro r A h
    rcases autC_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp [a1], by simp [a1]⟩
    · exact ⟨1, by simp [a2], by simp [a2]⟩
  sub := by
    intro r A _ q s q' ht s' hs
    rw [subRole_nil hs]; exact ht
  trans := by
    intro r A _ q s q' _ hs
    simp [oC] at hs
  chain := by
    intro r A h q q' ch hch ht
    simp only [oC, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases autC_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hch with rfl | rfl <;>
      simp [a1, a2, rR, rS, rRi, rSi] at ht
    · obtain ⟨rfl, rfl⟩ := ht
      exact ⟨1, by simp [a1], 1, by simp [a1, rS], rfl⟩
    · obtain ⟨rfl, rfl⟩ := ht
      exact ⟨0, by simp [a2], 1, by simp [a2, rRi], rfl⟩
  sound := by
    intro r A h D I hrb x y hrun
    rcases autC_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound1 I hrb _ x y hrun).1 rfl
    · exact (sound2 I hrb _ x y hrun).1 rfl

theorem fragC (inds : List Nat) : ChFrag oC aC autC 2 inds where
  reg := regC
  gcis := by
    intro g hg
    simp only [oC, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    simp [ChIn, XC.AtomsLt, XC.ChOK, XC.SOK]
  types := by
    intro p hp
    simp only [aC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [ChIn, XC.AtomsLt, XC.ChOK, XC.SOK]

/-- The input is inconsistent, through the chain. -/
theorem incC : ∀ (D : Type) (I : XInterp D), I.modelsTBox oC → ¬ I.modelsABox aC := by
  intro D I hI hA
  have h0 : I.sat (.atom 0) (I.ind 0) := hA.1 (0, .atom 0) (by simp [aC])
  have h2 : ¬ I.sat (.atom 1) (I.ind 2) := hA.1 (2, .not (.atom 1)) (by simp [aC])
  have hab : I.rel rR (I.ind 0) (I.ind 1) := hA.2.1 (rR, 0, 1) (by simp [aC])
  have hbc : I.rel rS (I.ind 1) (I.ind 2) := hA.2.1 (rS, 1, 2) (by simp [aC])
  have hac : I.rel rR (I.ind 0) (I.ind 2) :=
    hI.2.2.2 ⟨[rR, rS], rR⟩ (by simp [oC]) _ _ ⟨_, hab, _, hbc, rfl⟩
  exact h2 (hI.1 ⟨.atom 0, .all rR (.atom 1)⟩ (by simp [oC]) _ h0 _ hac)

/-- Injective names for the OWL side. -/
def nmS (n : Nat) : String := String.ofList (List.replicate n 'a')

theorem nmS_inj : Function.Injective nmS := by
  intro a b h
  have := congrArg String.length h
  simpa [nmS] using this

end RChainNV

open RChainNV in
/-- **Non-vacuity of `owl_rchain_exact`** with a recursive chain: every
hypothesis holds, the restricted search on the translated input terminates
and closes, matching the OWL inconsistency of the input with its chain. -/
theorem rchain_nonvacuous :
    Acc (fun S' S => RNextC (xtop (chElim autC 2 oC aC))
      (nclFrag (chElim autC 2 oC aC) (chElimA autC 2 oC aC) [0, 1, 2] []) S S')
      (NS.init (chElimA autC 2 oC aC) [0, 1, 2]) ∧
    RCloses (xtop (chElim autC 2 oC aC))
      (nclFrag (chElim autC 2 oC aC) (chElimA autC 2 oC aC) [0, 1, 2] [])
      (NS.init (chElimA autC 2 oC aC) [0, 1, 2]) ∧
    OWL.Inconsistent (oC.toOWL nmS nmS nmS aC) := by
  have hinc : OWL.Inconsistent (oC.toOWL nmS nmS nmS aC) :=
    (xinc_iff_owl nmS_inj nmS_inj nmS_inj).1 incC
  obtain ⟨h1, -, h3⟩ := owl_rchain_exact nmS_inj nmS_inj nmS_inj (fragC [0, 1, 2])
    (by simp [aC]) (by simp [aC]) (by simp [aC]) (i₀ := 0) (by simp)
  exact ⟨h1, h3.2 hinc, hinc⟩

end ContextCalculus.KoncludeHT
