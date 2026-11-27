import ContextCalculus.SROIQ.CFGRoleAlphabet

/-! Every colored/padded grammar hierarchy satisfies the repository's exact
printed-order predicate. This theorem does not identify that predicate with the
stronger regularity definition in the SROIQ decidability literature. -/
namespace ContextCalculus.SROIQ.CFG
open SRI (RoleT)
open SRIQ (Clause Ontology RoleLe)
open Proc (RT)
variable {t k n : Nat}

def Small (c : Bool) : Atom t k → Prop
  | .terminal _ => True
  | .pad => True
  | .low _ d => d = !c
  | _ => False

def ChainShape (body : List (RT (roleCount t k))) (R : RT (roleCount t k)) : Prop :=
  (body = [] ∧ R = role .pad) ∨ ∃ A c,
    (body = [role (.high A c)] ∧ R = role (.low A c)) ∨
    (R = role (.high A c) ∧ (body = [role .pad] ∨
      (2 ≤ body.length ∧ ∀ S ∈ body, ∃ a, S = role a ∧ Small c a)))

def Shaped (O : Ontology (Fin n) (Fin (roleCount t k))) : Prop :=
  ∀ body R, Clause.chain body R ∈ O → ChainShape body R

theorem singleton_shape {U V : RT (roleCount t k)} (h : ChainShape [U] V) :
    ∃ A c, (U = role (.high A c) ∧ V = role (.low A c)) ∨
      (U = role .pad ∧ V = role (.high A c)) := by
  rcases h with ⟨h,_⟩ | ⟨A,c,h | ⟨h,hb | hb⟩⟩
  · simp at h
  · exact ⟨A,c,Or.inl ⟨List.singleton_inj.1 h.1,h.2⟩⟩
  · exact ⟨A,c,Or.inr ⟨List.singleton_inj.1 hb,h⟩⟩
  · simp at hb

private theorem step_high {O : Ontology (Fin n) (Fin (roleCount t k))}
    (hO : Shaped O) (A : Fin k) (c : Bool) {R S : RT (roleCount t k)}
    (hR : R = role (.high A c) ∨ R = role (.low A c))
    (h : SRI.RoleStep (SRIQ.sriPart O) R S) :
    S = role (.high A c) ∨ S = role (.low A c) := by
  rcases h with h | h
  · have hs := singleton_shape (hO _ _ (SRIQ.mem_sriPart.1 h))
    obtain ⟨B,d,hs | hs⟩ := hs <;> rcases hR with rfl | rfl
    all_goals simp_all
  · have hs := singleton_shape (hO _ _ (SRIQ.mem_sriPart.1 h))
    obtain ⟨B,d,hs | hs⟩ := hs <;> rcases hR with rfl | rfl
    all_goals simp_all

theorem high_successors {O : Ontology (Fin n) (Fin (roleCount t k))}
    (hO : Shaped O) (A : Fin k) (c : Bool) {S : RT (roleCount t k)}
    (h : RoleLe O (role (.high A c)) S) :
    S = role (.high A c) ∨ S = role (.low A c) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h hs ih => exact step_high hO A c ih hs

def grammarLT (R S : RT (roleCount t k)) : Prop :=
  ∃ a A c, S = role (.high A c) ∧
    (R = role a ∨ R = (role a).flip) ∧ Small c a

private theorem not_high_small (A : Fin k) (c d : Bool) :
    ¬ Small (t := t) d (.high A c) := by simp [Small]

private theorem high_not_left (A : Fin k) (c : Bool) (S : RT (roleCount t k)) :
    ¬ grammarLT (role (.high A c)) S := by
  rintro ⟨a,B,d,_,h,ha⟩
  rcases h with h | h
  · have he := role_injective h
    subst a
    exact ha
  · exact role_ne_flip _ _ h

theorem shaped_order {O : Ontology (Fin n) (Fin (roleCount t k))}
    (hO : Shaped O) : Proc.RegOrder O grammarLT := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro R ⟨a,A,c,rfl,h,ha⟩
    exact high_not_left A c _ ⟨a,A,c,rfl,h,ha⟩
  · rintro R S T ⟨a,A,c,rfl,h,ha⟩ ht
    exact False.elim (high_not_left A c T ht)
  · intro R S
    constructor <;> rintro ⟨a,A,c,hs,h,ha⟩
    · exact ⟨a,A,c,hs,by rcases h with rfl | rfl <;> simp,ha⟩
    · refine ⟨a,A,c,hs,?_,ha⟩
      rcases h with h | h
      · exact Or.inr (by rw [← h,RoleT.flip_flip])
      · exact Or.inl (by simpa using congrArg RoleT.flip h)
  · rintro R S ⟨a,A,c,rfl,h,ha⟩ hle
    have hh := high_successors hO A c hle
    rcases hh with rfl | rfl
    · exact high_not_left A c _ ⟨a,A,c,rfl,h,ha⟩
    · rcases h with h | h
      · have he := role_injective h
        subst a
        cases c <;> simp [Small] at ha
      · exact role_ne_flip _ _ h
  · intro body R hc hl
    rcases hO _ _ hc with ⟨rfl,_⟩ | ⟨A,c,⟨rfl,_⟩ | ⟨rfl,h | ⟨_,hb⟩⟩⟩
    · simp at hl
    · simp at hl
    · subst body; simp at hl
    · apply Or.inr ∘ Or.inl
      intro R hR
      obtain ⟨a,rfl,ha⟩ := hb R hR
      exact ⟨a,A,c,rfl,Or.inl rfl,ha⟩

theorem shaped_regularB {O : Ontology (Fin n) (Fin (roleCount t k))}
    (hO : Shaped O) : Proc.regularB O = true :=
  Proc.regularB_iff.2 ⟨grammarLT,shaped_order hO⟩

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.high_successors
#print axioms ContextCalculus.SROIQ.CFG.shaped_order
#print axioms ContextCalculus.SROIQ.CFG.shaped_regularB
