import ContextCalculus.SROIQ.CFGNormalizerProvenance

/-! Data abstraction can emit concept constraints and data restrictions, but
cannot create object-role chains. These lemmas inspect the actual functions. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open SHIQD

private theorem entry_no_chain {n m p q : Nat} (e : DExpr) (F W : Fin n)
    (u : Fin p) (j : Fin q) (body : List (SRI.RoleT (Fin m))) (R : SRI.RoleT (Fin m)) :
    SRIQD.Clause.obj (.chain body R) ∉ entryClauses e F W u j := by
  unfold entryClauses
  split <;> simp

private theorem data_no_chain (T : SRIQKBTranslation) (base : String)
    (tab : List DExpr) (dps : List IRI) (jt : DExpr × Nat) {L}
    (h : dataClauseOfK T base tab dps jt = some L)
    (body : List (SRI.RoleT (Fin T.roleCount))) (R : SRI.RoleT (Fin T.roleCount)) :
    SRIQD.Clause.obj (.chain body R) ∉ L := by
  unfold dataClauseOfK at h
  split at h
  · split at h
    · cases h
      exact entry_no_chain _ _ _ _ _ body R
    · simp at h
  · simp at h

private theorem sub_no_chain (T : SRIQKBTranslation) (tab : List DExpr)
    (dps : List IRI) (pq : IRI × IRI) {L}
    (h : subClauseOfK T dps tab pq = some L)
    (body : List (SRI.RoleT (Fin T.roleCount))) (R : SRI.RoleT (Fin T.roleCount)) :
    SRIQD.Clause.obj (.chain body R) ∉ L := by
  unfold subClauseOfK at h
  split at h
  · cases h; simp
  · simp at h

theorem data_translation_chain_origin {O : OWL.Ontology} {requested extra : List IRI}
    {T : SRIQDKBTranslation} (hT : translateSRIQDKB O requested extra = some T)
    (body : List (SRI.RoleT (Fin T.obj.roleCount))) (R : SRI.RoleT (Fin T.obj.roleCount))
    (hc : SRIQ.Clause.chain body R ∈ SRIQD.objPart T.ontology) :
    SRIQ.Clause.chain body R ∈ T.obj.ontology := by
  unfold translateSRIQDKB at hT
  split_ifs at hT
  dsimp only at hT
  split at hT
  · cases hT
  next Tobj hobj =>
    split at hT
    · next dc sc hdc hsc =>
      cases hT
      have hh := SRIQD.mem_objPart.1 hc
      rcases List.mem_append.1 hh with hh | hh
      · rcases List.mem_append.1 hh with hh | hh
        · obtain ⟨cl,hcl,he⟩ := List.mem_map.1 hh
          cases he
          exact hcl
        · obtain ⟨jt,_,L,hL,hm⟩ := SRIQKB.collect_mem hdc _ hh
          exact False.elim (data_no_chain _ _ _ _ _ hL body R hm)
      · obtain ⟨pq,_,L,hL,hm⟩ := SRIQKB.collect_mem hsc _ hh
        exact False.elim (sub_no_chain _ _ _ _ hL body R hm)
    · cases hT

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.data_translation_chain_origin
