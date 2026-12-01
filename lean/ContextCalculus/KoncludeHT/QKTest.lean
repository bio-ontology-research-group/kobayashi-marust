import ContextCalculus.KoncludeHT.QModel

/-!
# Konclude's optimized blocking test as a predicate on graphs

`KTest T G x k w` is `isLabelConceptOptimizedBlocking` for the node
`y = x ++ [k]` (predecessor `x`) and the candidate blocker `w`: B1, B2 and
then the c-path (B3c, B5) or the a-path (B3a, B4).  The test reads only the
nodes, labels and edge roles of `G`.  The SHIQ search (`QSearch.lean`)
blocks with it; `QOpt.lean` proves that it suffices for model construction.
-/

namespace ContextCalculus.KoncludeHT

/-- Generating descriptors: `∃R.C` (`n = 1`), `≥ n R.C`, `¬ ≤ m R.C`. -/
def XS.genPart (s : XS) : Option (Nat × Role × XS) :=
  match s.exFiller with
  | some (r, f) => some (1, r, f)
  | none => s.atLeastPart

theorem XS.genPart_ex {s f : XS} {r : Role} (h : s.exFiller = some (r, f)) :
    s.genPart = some (1, r, f) := by simp [XS.genPart, h]

theorem XS.genPart_atLeast {s f : XS} {n : Nat} {r : Role} (h : s.atLeastPart = some (n, r, f)) :
    s.genPart = some (n, r, f) := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.atLeastPart] at h <;> simp [XS.genPart, XS.exFiller, XS.atLeastPart, h]

def QGraph.ChildNbr (G : QGraph) (H : List RIA) (w : QNode) (S : Role) (z : QNode) : Prop :=
  z ∈ G.nodes ∧ ∃ k, z = w ++ [k] ∧ ∃ r' ∈ G.erole z, SubRole H r' S

/-- The complementary descriptor. -/
def XS.flip (s : XS) : XS := ⟨s.c, !s.neg⟩

section
variable (T : XTerm) (G : QGraph) (x : QNode) (k : Nat) (w : QNode)

def KB1 : Prop := G.label (x ++ [k]) ⊆ G.label w

def KB2 : Prop :=
  ∀ s ∈ G.label w, ∀ S f, s.allFiller = some (S, f) →
    ∀ r' ∈ G.erole (x ++ [k]), (SubRole T.rias r'.inverse S → f ∈ G.label x) ∧
      ∀ R : Role, R.name ∈ T.trans → SubRole T.rias r'.inverse R → SubRole T.rias R S →
        s.retarget R ∈ G.label x

def KB3c : Prop :=
  ∀ s ∈ G.label w, ∀ n S c, s.atMostPart = some (n, S, c) → ∀ r' ∈ G.erole (x ++ [k]),
    SubRole T.rias r'.inverse S → (⟨c, true⟩ : XS) ∈ G.label x

def KB5 : Prop :=
  ∀ s ∈ G.label x, ∀ n R f, s.genPart = some (n, R, f) → 2 ≤ n → G.Nbr T.rias x R (x ++ [k]) →
    f.flip ∈ G.label (x ++ [k])

def KB3a : Prop :=
  ∀ s ∈ G.label w, ∀ n S c, s.atMostPart = some (n, S, c) → ∀ r' ∈ G.erole (x ++ [k]),
    SubRole T.rias r'.inverse S →
      (⟨c, true⟩ : XS) ∈ G.label x ∨ ∀ ys : List QNode, ys.Nodup →
        (∀ z ∈ ys, G.ChildNbr T.rias w S z ∧ (⟨c, false⟩ : XS) ∈ G.label z) → ys.length < n

def KB4 : Prop :=
  ∀ s ∈ G.label w, ∀ n S f, s.genPart = some (n, S, f) →
    (∃ r' ∈ G.erole (x ++ [k]), SubRole T.rias r'.inverse S ∧ f ∈ G.label x) ∨
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ z ∈ ys, G.ChildNbr T.rias w S z ∧ f ∈ G.label z

def KCPath : Prop := KB3c T G x k w ∧ KB5 T G x k

def KAPath : Prop := KB3a T G x k w ∧ KB4 T G x k w

/-- **Konclude's optimized blocking test.** -/
def KTest : Prop := KB1 G x k w ∧ KB2 T G x k w ∧ (KCPath T G x k w ∨ KAPath T G x k w)

end

end ContextCalculus.KoncludeHT
