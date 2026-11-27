import ContextCalculus.SRIQN.NominalFactSemantics
import ContextCalculus.SRIQN.BidirectionalTypes
import ContextCalculus.SRIQN.Rows

/-! Sound propagation at existing nominal elements. Every finite prefix only
adds consequences of the original ontology; the complete search remains the
sole source of consistency and inconsistency decisions. -/
namespace ContextCalculus.SRIQN.NominalFacts
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat}

def positiveSet (st : Finset (Fact n m)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c => Fact.pos a c ∈ st

def negativeSet (st : Finset (Fact n m)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c => Fact.neg a c ∈ st

def candidates (O : Ontology (Fin n) (Fin m)) : List (Fact n m) :=
  (noms O).flatMap fun a =>
    (List.finRange n).flatMap (fun c => [.pos a c,.neg a c]) ++
    (noms O).flatMap fun b => (List.finRange m).flatMap fun r =>
      [.edge a b (.pos r),.edge a b (.inv r)]

def enabled (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) : Fact n m → Bool
  | .pos a c => decide (a = c) ||
      Proc.forcePositiveB (basePart O) (positiveSet st a) (Finset.univ \ negativeSet st a) c ||
      (basePart O).any (fun cl => match cl with
        | .allRight d R e => decide (e = c) &&
            (noms O).any (fun b => decide (.pos b d ∈ st ∧ .edge b a R ∈ st))
        | _ => false) ||
      (noms O).any (fun b => decide (.pos a b ∈ st ∧ .pos b c ∈ st))
  | .neg a c =>
      (decide (a = c) && !Proc.partialTypeOK (basePart O) (positiveSet st a) (Finset.univ \ negativeSet st a)) ||
      Proc.forceNegativeB (basePart O) (positiveSet st a) (Finset.univ \ negativeSet st a) c ||
      (noms O).any (fun b => decide (.pos a b ∈ st ∧ .neg b c ∈ st))
  | .edge a b R => decide (.edge b a R.flip ∈ st) ||
      (basePart O).any (fun cl => match cl with
        | .exRight c S d => decide (S = R ∧ d = b ∧ b ∈ noms O ∧ .pos a c ∈ st)
        | .atLeast c k S d => decide (0 < k ∧ S = R ∧ d = b ∧ b ∈ noms O ∧ .pos a c ∈ st)
        | _ => false)

def step (O : Ontology (Fin n) (Fin m)) (st : Finset (Fact n m)) : Finset (Fact n m) :=
  st ∪ (candidates O).toFinset.filter (fun f => enabled O st f)

/-- A bounded optimization prefix with early fixed-point exit. Its depth is
not used to infer a semantic answer, and all soundness theorems quantify over it. -/
def iterate (O : Ontology (Fin n) (Fin m)) : Nat → Finset (Fact n m) → Finset (Fact n m)
  | 0,st => st
  | k + 1,st => let next := step O st
               if next = st then st else iterate O k next

def closure (O : Ontology (Fin n) (Fin m)) (rounds : Nat) : Finset (Fact n m) :=
  iterate O rounds ∅


variable {D : Type} {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}

theorem closed_model_type (hI : models I O) (x : D) : SRIQ.Closed (basePart O) (SRIQ.typeOf I x) := by
  classical
  rw [SRIQ.closed_iff]
  intro body head hcl hb
  obtain ⟨c,hc,hcx⟩ := (models_iff.1 hI).1 _ hcl x (fun b hm => (SRIQ.mem_typeOf I).1 (hb b hm))
  exact ⟨c,hc,(SRIQ.mem_typeOf I).2 hcx⟩

theorem fact_bounds {st : Finset (Fact n m)} (hs : FactsHold I st)
    (a : Fin n) (x : D) (hx : I.c a x) :
    positiveSet st a ⊆ SRIQ.typeOf I x ∧
      SRIQ.typeOf I x ⊆ Finset.univ \ negativeSet st a := by
  classical
  constructor
  · intro c hc
    exact (SRIQ.mem_typeOf I).2 (hs (.pos a c) (Finset.mem_filter.1 hc).2 x hx)
  · intro c hc
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _,?_⟩
    intro hn
    exact hs (.neg a c) (Finset.mem_filter.1 hn).2 x hx ((SRIQ.mem_typeOf I).1 hc)

theorem enabled_sound {st : Finset (Fact n m)} (hI : models I O) (hs : FactsHold I st)
    (f : Fact n m) (hf : enabled O st f = true) : satFact I f := by
  classical
  cases f with
  | pos a c =>
      simp only [enabled,Bool.or_eq_true,decide_eq_true_eq] at hf
      rcases hf with ((he | hu) | ht) | he
      · subst c; exact pos_refl I a
      · intro x hx
        obtain ⟨hl,hh⟩ := fact_bounds hs a x hx
        exact (SRIQ.mem_typeOf I).1 (Proc.forcePositiveB_sound hu
          (closed_model_type hI x) hl hh)
      · obtain ⟨cl,hcl,hc⟩ := List.any_eq_true.1 ht
        cases cl <;> simp only [Bool.false_eq_true] at hc
        case allRight d R e =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
          obtain ⟨rfl,hc⟩ := hc
          obtain ⟨b,hb,hf⟩ := List.any_eq_true.1 hc
          have hf := of_decide_eq_true hf
          exact all_transfer hI hb hcl (hs _ hf.1) (hs _ hf.2)
      · obtain ⟨b,_,hb⟩ := List.any_eq_true.1 he
        have hb := of_decide_eq_true hb
        exact pos_trans (hs _ hb.1) (hs _ hb.2)
  | neg a c =>
      simp only [enabled,Bool.or_eq_true] at hf
      rcases hf with (hc | hu) | ht
      · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
        obtain ⟨rfl,hc⟩ := hc
        intro x hx _
        obtain ⟨hl,hh⟩ := fact_bounds hs a x hx
        have ht := Proc.partialTypeOK_of_closed (closed_model_type hI x) hl hh
        simp [hc] at ht
      · intro x hx hcx
        obtain ⟨hl,hh⟩ := fact_bounds hs a x hx
        exact Proc.forceNegativeB_sound hu (closed_model_type hI x) hl hh
          ((SRIQ.mem_typeOf I).2 hcx)
      · obtain ⟨b,_,hb⟩ := List.any_eq_true.1 ht
        have hb := of_decide_eq_true hb
        exact neg_transfer (hs _ hb.1) (hs _ hb.2)
  | edge a b R =>
      simp only [enabled,Bool.or_eq_true,decide_eq_true_eq] at hf
      rcases hf with hf | hf
      · have he := edge_flip (hs _ hf)
        simpa using he
      · obtain ⟨cl,hcl,hc⟩ := List.any_eq_true.1 hf
        cases cl <;> simp only [Bool.false_eq_true] at hc
        case exRight c S d =>
          obtain ⟨rfl,rfl,hb,hp⟩ := of_decide_eq_true hc
          exact ex_edge hI hb hcl (hs _ hp)
        case atLeast c k S d =>
          obtain ⟨hk,rfl,rfl,hb,hp⟩ := of_decide_eq_true hc
          exact atLeast_edge hI hk hb hcl (hs _ hp)

theorem step_sound {st : Finset (Fact n m)} (hI : models I O) (hs : FactsHold I st) :
    FactsHold I (step O st) := by
  intro f hf
  rcases Finset.mem_union.1 hf with hf | hf
  · exact hs f hf
  · exact enabled_sound hI hs f (Finset.mem_filter.1 hf).2

theorem iterate_sound (hI : models I O) (rounds : Nat) (st : Finset (Fact n m))
    (hs : FactsHold I st) : FactsHold I (iterate O rounds st) := by
  induction rounds generalizing st with
  | zero => exact hs
  | succ k ih =>
      simp only [iterate]
      split_ifs
      · exact hs
      · exact ih _ (step_sound hI hs)

theorem closure_sound (hI : models I O) (rounds : Nat) : FactsHold I (closure O rounds) :=
  iterate_sound hI rounds ∅ (by intro f hf; simp at hf)

end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.enabled_sound
#print axioms ContextCalculus.SRIQN.NominalFacts.closure_sound
