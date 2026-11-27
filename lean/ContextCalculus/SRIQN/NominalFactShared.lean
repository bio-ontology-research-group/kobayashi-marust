import ContextCalculus.SRIQN.NominalFactPreprocess

/-! Share nominal bounds within each exact propagation step. This changes no
facts, iteration depth, fixed-point test, or reasoning decision. -/
namespace ContextCalculus.SRIQN.NominalFacts
variable {n m : Nat}
def enabledCached (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (st : Finset (Fact n m)) (lo hi : Fin n → Finset (Fin n)) : Fact n m → Bool
  | .pos a c => decide (a = c) ||
      Proc.forcePositiveB B (lo a) (hi a) c ||
      B.any (fun cl => match cl with
        | .allRight d R e => decide (e = c) &&
            N.any (fun b => decide (.pos b d ∈ st ∧ .edge b a R ∈ st))
        | _ => false) ||
      N.any (fun b => decide (.pos a b ∈ st ∧ .pos b c ∈ st))
  | .neg a c =>
      (decide (a = c) && !Proc.partialTypeOK B (lo a) (hi a)) ||
      Proc.forceNegativeB B (lo a) (hi a) c ||
      N.any (fun b => decide (.pos a b ∈ st ∧ .neg b c ∈ st))
  | .edge a b R => decide (.edge b a R.flip ∈ st) ||
      B.any (fun cl => match cl with
        | .exRight c S d => decide (S = R ∧ d = b ∧ b ∈ N ∧ .pos a c ∈ st)
        | .atLeast c k S d => decide (0 < k ∧ S = R ∧ d = b ∧ b ∈ N ∧ .pos a c ∈ st)
        | _ => false)


theorem enabledCached_eq (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m))
    (f : Fact n m) :
    enabledCached (basePart O) (noms O) st (positiveSet st)
      (fun a => Finset.univ \ negativeSet st a) f = enabled O st f := by
  cases f <;> rfl

def stepCached (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) : Finset (Fact n m) :=
  let lo := Array.ofFn (positiveSet st)
  let hi := Array.ofFn (fun a => Finset.univ \ negativeSet st a)
  st ∪ (candidates O).toFinset.filter (fun f =>
    enabledCached (basePart O) (noms O) st (fun a => lo[a.val]'(by simpa [lo] using a.isLt)) (fun a => hi[a.val]'(by simpa [hi] using a.isLt)) f)

theorem stepCached_eq (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) :
    stepCached O st = step O st := by
  simp only [stepCached,Array.getElem_ofFn,Fin.eta]
  simp only [enabledCached_eq,step]

def iterateCached (O : Ontology (Fin n) (Fin m)) : Nat → Finset (Fact n m) → Finset (Fact n m)
  | 0,st => st
  | k+1,st => let next := stepCached O st
              if next = st then st else iterateCached O k next

theorem iterateCached_eq (O : Ontology (Fin n) (Fin m)) (k : Nat) (st : Finset (Fact n m)) :
    iterateCached O k st = iterate O k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [iterateCached,iterate,stepCached_eq,ih]

def prepareCached (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  let facts := iterateCached O (n+1) ∅
  if (noms O).any (fun a => decide (Fact.neg a a ∈ facts)) then
    O ++ [.base (.gci [] [])]
  else augmentFacts O ((candidates O).filter (fun f => decide (f ∈ facts)))

theorem prepareCached_eq (O : Ontology (Fin n) (Fin m)) : prepareCached O = prepare O := by
  simp only [prepareCached,prepare,prepareWith,closure,iterateCached_eq]
  rfl
end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.stepCached_eq
#print axioms ContextCalculus.SRIQN.NominalFacts.prepareCached_eq
