import ContextCalculus.SROIQ.RoleEquivalenceNormalize
import ContextCalculus.SROIQ.RoleGrammarSubstitution
import ContextCalculus.SROIQ.FiniteAutomatonEncoding

/-! Canonical role representatives preserve the original generated word
languages, not only model semantics. Simple counting restrictions therefore
transfer from the original source to its normalized grammar. -/
namespace ContextCalculus.SROIQ.RoleEquivalenceNormalize
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
open Proc (RT)
variable {n m : Nat}

private theorem seq_forward (O : Ontology (Fin n) (Fin m)) :
    ∀ body, GenSeq (normalize O) body (body.map (representative O))
  | [] => genSeq_nil
  | R::body => genSeq_cons (.letter (SRIQ.roleLe_single (link_forward O R))) (seq_forward O body)

private theorem seq_backward (O : Ontology (Fin n) (Fin m)) :
    ∀ body, GenSeq O (body.map (representative O)) body
  | [] => genSeq_nil
  | R::body => genSeq_cons (.letter (representative_eqv O R).2) (seq_backward O body)

private theorem chain_forward {O : Ontology (Fin n) (Fin m)} {body : List (RT m)} {R : RT m}
    (h : Clause.chain body R ∈ O) : Gen (normalize O) body R := by
  have hc : Clause.chain (body.map (representative O)) (representative O R) ∈ normalize O :=
    List.mem_append_left _ (List.mem_map.2 ⟨_,h,rfl⟩)
  exact gen_mono (gen_chain hc (seq_forward O body)) (SRIQ.roleLe_single (link_backward O R))

private theorem chain_backward {O : Ontology (Fin n) (Fin m)} {body : List (RT m)} {R : RT m}
    (h : Clause.chain body R ∈ normalize O) : Gen O body R := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨cl,hcl,he⟩ := List.mem_map.1 h
    cases cl <;> simp only [mapRoles,reduceCtorEq] at he
    rename_i oldBody S
    rcases he with ⟨rfl,rfl⟩
    exact gen_mono (gen_chain hcl (seq_backward O oldBody)) (representative_eqv O S).1
  · obtain ⟨S,_,h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Clause.chain.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .letter (representative_eqv O _).1
    · exact .letter (representative_eqv O _).2

/-- Exact language preservation for every original word and role name. -/
theorem gen_normalize_iff (O : Ontology (Fin n) (Fin m)) (w : List (RT m)) (R : RT m) :
    Gen (normalize O) w R ↔ Gen O w R :=
  ⟨gen_of_derived_chains (fun _ _ => chain_backward),
   gen_of_derived_chains (fun _ _ => chain_forward)⟩

private theorem self_sequence {C Role : Type} (O : Ontology C Role) :
    ∀ body, GenSeq O body body
  | [] => genSeq_nil
  | R::body => genSeq_cons (gen_self R) (self_sequence O body)

/-- Simplicity is a grammar property preserved by canonicalization. -/
theorem simple_normalize_iff (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    SimpleC (normalize O) R ↔ SimpleC O R := by
  constructor
  · intro hs T body hr hle
    have hg := gen_rule hr hle (self_sequence O body)
    have hn := (gen_normalize_iff O body R).2 hg
    obtain ⟨U,hbody,_⟩ := (gen_simple hs).1 hn
    exact (mem_rules.1 hr).1 (by simp [hbody])
  · intro hs T body hr hle
    have hg := gen_rule hr hle (self_sequence (normalize O) body)
    have ho := (gen_normalize_iff O body R).1 hg
    obtain ⟨U,hbody,_⟩ := (gen_simple hs).1 ho
    exact (mem_rules.1 hr).1 (by simp [hbody])

private theorem simple_representative {O : Ontology (Fin n) (Fin m)} {R : RT m}
    (h : SimpleC O R) : SimpleC (normalize O) (representative O R) :=
  (simple_normalize_iff O _).2 (fun T body hr hle => h T body hr (hle.trans (representative_eqv O R).2))

/-- Existing source counting guards suffice for the compiled ontology. -/
theorem simpleCounts_normalize {O : Ontology (Fin n) (Fin m)}
    (h : FiniteAutomaton.SimpleCounts O) : FiniteAutomaton.SimpleCounts (normalize O) := by
  intro a k R b hc
  rcases hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨old,hold,he⟩ := List.mem_map.1 hc
      cases old <;> simp only [mapRoles,reduceCtorEq] at he
      rename_i X j S Y
      rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact simple_representative (h _ _ S _ (Or.inl hold))
    · obtain ⟨S,_,hc⟩ := List.mem_flatMap.1 hc
      simp at hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨old,hold,he⟩ := List.mem_map.1 hc
      cases old <;> simp only [mapRoles,reduceCtorEq] at he
      rename_i X j S Y
      rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact simple_representative (h _ _ S _ (Or.inr hold))
    · obtain ⟨S,_,hc⟩ := List.mem_flatMap.1 hc
      simp at hc
end ContextCalculus.SROIQ.RoleEquivalenceNormalize
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.gen_normalize_iff
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.simple_normalize_iff
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.simpleCounts_normalize
