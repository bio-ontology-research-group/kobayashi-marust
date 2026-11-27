import ContextCalculus.SROIQ.CFGRoleOrder

/-! Preservation of the exact printed role-order condition under a decoding
of generated role indices, allowing harmless identity inclusions. -/
namespace ContextCalculus.SROIQ.CFG
open SRI (RoleT)
open SRIQ (Clause Ontology RoleLe)
open Proc (RT)
variable {n m n' m' : Nat}

def ChainDecode (O : Ontology (Fin n) (Fin m)) (P : Ontology (Fin n') (Fin m'))
    (decode : RT m' → RT m) : Prop :=
  ∀ body S, Clause.chain body S ∈ P →
    body = [S] ∨ Clause.chain (body.map decode) (decode S) ∈ O

theorem roleLe_decode {O : Ontology (Fin n) (Fin m)} {P : Ontology (Fin n') (Fin m')}
    {decode : RT m' → RT m} (hflip : ∀ R, decode R.flip = (decode R).flip)
    (hc : ChainDecode O P decode) {R S : RT m'} (h : RoleLe P R S) :
    RoleLe O (decode R) (decode S) := by
  have step : ∀ R S, Clause.chain [R] S ∈ P → RoleLe O (decode R) (decode S) := by
    intro R S h
    rcases hc _ _ h with he | he
    · obtain rfl := List.singleton_inj.1 he
      exact Relation.ReflTransGen.refl
    · exact SRIQ.roleLe_single he
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail S T h hs ih =>
    apply ih.trans
    rcases hs with hs | hs
    · exact step S T (SRIQ.mem_sriPart.1 hs)
    · have hh := SRIQ.roleLe_flip (step S.flip T.flip (SRIQ.mem_sriPart.1 hs))
      simpa only [hflip,RoleT.flip_flip] using hh

theorem order_decode {O : Ontology (Fin n) (Fin m)} {P : Ontology (Fin n') (Fin m')}
    {decode : RT m' → RT m} {lt : RT m → RT m → Prop}
    (hflip : ∀ R, decode R.flip = (decode R).flip)
    (hc : ChainDecode O P decode) (ho : Proc.RegOrder O lt)
    (strict : ∀ body S, Clause.chain body S ∈ O → 2 ≤ body.length → ∀ R ∈ body, lt R S) :
    Proc.RegOrder P (fun R S => lt (decode R) (decode S)) := by
  refine ⟨fun R => ho.irrefl _,fun R S T => ho.trans _ _ _,?_,?_,?_⟩
  · intro R S
    rw [hflip]
    exact ho.flip _ _
  · intro R S hlt hle
    exact ho.hier _ _ hlt (roleLe_decode hflip hc hle)
  · intro body S hm hl
    rcases hc _ _ hm with he | he
    · subst body; simp at hl
    · apply Or.inr ∘ Or.inl
      intro R hR
      exact strict _ _ he (by simpa using hl) _ (List.mem_map_of_mem hR)

theorem shaped_chains_strict {t k n : Nat}
    {O : Ontology (Fin n) (Fin (roleCount t k))} (hO : Shaped O)
    (body : List (RT (roleCount t k))) (S : RT (roleCount t k))
    (hc : Clause.chain body S ∈ O) (hl : 2 ≤ body.length) :
    ∀ R ∈ body, grammarLT R S := by
  rcases hO _ _ hc with ⟨rfl,_⟩ | ⟨A,c,⟨rfl,_⟩ | ⟨rfl,h | ⟨_,hb⟩⟩⟩
  · simp at hl
  · simp at hl
  · subst body; simp at hl
  · intro R hR
    obtain ⟨a,rfl,ha⟩ := hb R hR
    exact ⟨a,A,c,rfl,Or.inl rfl,ha⟩

theorem regularB_decode {t k n n' m' : Nat}
    {O : Ontology (Fin n) (Fin (roleCount t k))} {P : Ontology (Fin n') (Fin m')}
    {decode : RT m' → RT (roleCount t k)}
    (hflip : ∀ R, decode R.flip = (decode R).flip)
    (hc : ChainDecode O P decode) (ho : Shaped O) : Proc.regularB P = true :=
  Proc.regularB_iff.2 ⟨_,order_decode hflip hc (shaped_order ho) (shaped_chains_strict ho)⟩

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.regularB_decode
