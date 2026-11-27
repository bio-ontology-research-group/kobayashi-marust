import ContextCalculus.SROIQ.CFGNormalizerSource
import ContextCalculus.SROIQ.CFGNormalizerData

/-! Decoding the actual nested source translator and its extracted role table. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open SRI (RoleT)
variable {m : Nat} [NeZero m]

private theorem kb_decode {O : OWL.Ontology} {requested extra : List IRI}
    {T : SRIQKBTranslation} {source : SRIQ.Ontology (Fin 4) (Fin m)}
    (hT : translateSRIQKB O requested extra = some T)
    (hshape : AxiomsShape (SourceChain source) O.axioms) :
    ∃ b : EL.St, EL.WF b ∧ T.rnames = b.rmap.toList ∧ T.roleCount = b.rdefs.size ∧
      ChainDecode source T.ontology (decodeFin b) := by
  unfold translateSRIQKB at hT
  split at hT
  case isFalse => simp at hT
  dsimp only at hT
  split at hT
  case isFalse => simp at hT
  obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.1 hT
  let X := SRIQKB.kbTBox O (SRIQKB.defBase O requested)
  let F := (SRIQT.run X requested).1
  have hs := shape_kb hshape (SRIQKB.defBase O requested)
  have hprov : Provenance X.axioms F := run_provenance X requested (fun a ha => (hs a ha).1)
  obtain ⟨b,hb,_,_,hF⟩ := SRIQT.run_spec X requested
  have hwf : SRIQT.WF F := by
    change SRIQT.WF (SRIQT.run X requested).1
    rw [← hF]
    exact SRIQT.foldl_trans_wf X.axioms _ (SRIQT.start_wf hb)
  refine ⟨F.b,hwf.b,rfl,rfl,?_⟩
  intro body S hc
  obtain ⟨cl,hcl,hfin⟩ := List.mem_filterMap.1 hc
  exact translated_chain_decode hwf hprov hs (List.mem_reverse.1 hcl) hfin

theorem data_decode {O : OWL.Ontology} {requested extra : List IRI}
    {T : SRIQDKBTranslation} {source : SRIQ.Ontology (Fin 4) (Fin m)}
    (hT : translateSRIQDKB O requested extra = some T)
    (hshape : AxiomsShape (SourceChain source) O.axioms) :
    ∃ b : EL.St, EL.WF b ∧ T.obj.rnames = b.rmap.toList ∧ T.obj.roleCount = b.rdefs.size ∧
      ChainDecode source (SRIQD.objPart T.ontology) (decodeFin b) := by
  have hobj := (translateSRIQDKB_obj hT).1
  obtain ⟨b,hb,hr,hn,hc⟩ := kb_decode hobj (shape_data hshape _)
  exact ⟨b,hb,hr,hn,fun body S h => hc body S (data_translation_chain_origin hT body S h)⟩

theorem nominal_decode (source : SRIQ.Ontology (Fin 4) (Fin m))
    {T : SRIQDKBTranslation}
    (hT : translateSHOIQD (roleOff (Source.declaredOntology source)) [] = some T) :
    ∃ b : EL.St, EL.WF b ∧ T.obj.rnames = b.rmap.toList ∧ T.obj.roleCount = b.rdefs.size ∧
      ChainDecode source (SRIQD.objPart T.ontology) (decodeFin b) := by
  unfold translateSHOIQD at hT
  split at hT
  · exact data_decode hT (shape_nominal (source_off_shape source) [])
  · simp at hT

theorem roleOfT_decode {T : SRIQDKBTranslation} {b : EL.St} (hb : EL.WF b)
    (hr : T.obj.rnames = b.rmap.toList) (R : RoleT (Fin m))
    {S : RoleT (Fin T.obj.roleCount)} (h : roleOfT T (Source.prop R) = some S) :
    decodeFin b S = R := by
  obtain ⟨k,hk,hfin⟩ := roleOfT_spec h
  rw [hr] at hk
  have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hk
  have hdec := decode_roleOK hb R (show SRIT.RoleOK b (Source.prop R) (SRIT.mkRT (Source.prop R) k) from ⟨k,hm,rfl⟩)
  simpa only [decodeFin,finRT_raw hfin] using hdec

theorem roleOfL_decode {T : SRIQDKBTranslation} {b : EL.St} (hb : EL.WF b)
    (hr : T.obj.rnames = b.rmap.toList) (rs : List (RoleT (Fin m)))
    {ss : List (RoleT (Fin T.obj.roleCount))} (h : roleOfL T (rs.map Source.prop) = some ss) :
    ss.map (decodeFin b) = rs := by
  induction rs generalizing ss with
  | nil => simp only [List.map_nil,roleOfL,Option.some.injEq] at h; subst ss; rfl
  | cons R rs ih =>
    simp only [List.map_cons,roleOfL] at h
    split at h
    · next S ss' hR hrs =>
      cases h
      simp only [List.map_cons,roleOfT_decode hb hr R hR,ih hrs]
    · simp at h

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.nominal_decode
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.roleOfL_decode

namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open SRI (RoleT)
variable {m : Nat} [NeZero m]

private theorem roleClause_decode {T : SRIQDKBTranslation} {b : EL.St}
    (hb : EL.WF b) (hr : T.obj.rnames = b.rmap.toList)
    {source : SRIQ.Ontology (Fin 4) (Fin m)} {cl : SRIQ.Clause (Fin 4) (Fin m)}
    (hcl : cl ∈ source) {L} (hL : roleClause T (Source.sourceAx cl) = some L)
    {body S} (hc : SRIQ.Clause.chain body S ∈ L) :
    SRIQ.Clause.chain (body.map (decodeFin b)) (decodeFin b S) ∈ source := by
  cases cl with
  | gci xs ys | exRight A R B | allRight A R B | atLeast A k R B | atMost A k R B =>
    simp only [Source.sourceAx,roleClause,Option.some.injEq] at hL
    subst L
    simp at hc
  | chain old R =>
    cases old with
    | nil =>
      obtain ⟨G,hG,rfl⟩ := Option.map_eq_some_iff.1 hL
      simp only [List.mem_singleton,SRIQ.Clause.chain.injEq] at hc
      obtain ⟨rfl,rfl⟩ := hc
      simpa only [List.map_nil,roleOfT_decode hb hr R hG] using hcl
    | cons Q old =>
      cases R with
      | pos r | inv r =>
        simp only [Source.sourceAx,Source.prop,roleClause] at hL
        split at hL
        · next bs G hbs hG =>
          cases hL
          simp only [List.mem_singleton,SRIQ.Clause.chain.injEq] at hc
          obtain ⟨rfl,rfl⟩ := hc
          have hm := roleOfL_decode hb hr (Q::old) hbs
          first
          | have hg := roleOfT_decode hb hr (.pos r) hG
            rw [hm,hg]
            exact hcl
          | have hg := roleOfT_decode hb hr (.inv r) hG
            rw [hm,hg]
            exact hcl
        · simp at hL

theorem extracted_roles_decode {T : SRIQDKBTranslation} {b : EL.St}
    (hb : EL.WF b) (hr : T.obj.rnames = b.rmap.toList)
    (source : SRIQ.Ontology (Fin 4) (Fin m)) {E}
    (hE : roleCls T (Source.declaredOntology source) = some E) :
    ChainDecode source E (decodeFin b) := by
  intro body S hc
  obtain ⟨ax,hax,L,hL,hc⟩ := SRIQKB.collect_mem hE _ hc
  have ha := (List.mem_filter.1 hax).1
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    all_goals obtain ⟨a,_,rfl⟩ := List.mem_map.1 ha
    all_goals simp only [roleClause,Option.some.injEq] at hL
    all_goals subst L; simp at hc
  · obtain ⟨cl,hcl,rfl⟩ := List.mem_map.1 ha
    exact Or.inr (roleClause_decode hb hr hcl hL hc)

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.extracted_roles_decode
