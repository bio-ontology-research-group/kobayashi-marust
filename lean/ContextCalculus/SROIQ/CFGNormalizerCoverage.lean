import ContextCalculus.SROIQ.CFGNormalizerProvenance

/-! Retained property inclusions force all extracted role-axiom names to be
interned. This proves lookup success, not just conditional lookup soundness. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend

theorem chain_mem_nominal {O : OWL.Ontology} (requested : List IRI) {ps : List ObjProp} {p : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) :
    Axiom.subObjectPropertyOf ps p ∈ (SHOIQ.nomOntD O requested).axioms := by
  exact List.mem_flatMap.2 ⟨_,h,by simp [SHOIQ.rwAxD]⟩

theorem chain_mem_data {O : OWL.Ontology} (base : String) {ps : List ObjProp} {p : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) :
    Axiom.subObjectPropertyOf ps p ∈ (SHIQD.objOntK O base).axioms := by
  apply List.mem_map.2
  exact ⟨Axiom.subObjectPropertyOf ps p,List.mem_flatMap.2 ⟨_,h,by simp [SHIQD.rwAxiomK,SHIQD.rwAxiom]⟩,rfl⟩

theorem chain_mem_kb {O : OWL.Ontology} (base : String) {ps : List ObjProp} {p : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) :
    Axiom.subObjectPropertyOf ps p ∈ (SRIQKB.kbTBox O base).axioms := by
  apply List.mem_append_left
  exact List.mem_filter.2 ⟨h,rfl⟩

theorem run_coverage (O : OWL.Ontology) (requested : List IRI) {ps : List ObjProp} {p r : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) (hr : r ∈ p :: ps) :
    ∃ k, (SRIQT.run O requested).1.b.rmap[EL.propIRI r]? = some k := by
  obtain ⟨b,hb,_,_,hF⟩ := SRIQT.run_spec O requested
  obtain ⟨s,_,hle⟩ := SRIQT.foldl_trans_mem O.axioms _ (SRIQT.start_wf hb) _ h
  rw [hF] at hle
  have hh : ∃ R, SRIT.RoleOK (SRIQT.transAxiom s (.subObjectPropertyOf ps p)).b r R := by
    rcases List.mem_cons.1 hr with he | hr
    · subst r
      exact ⟨_,SRIQT.roleT_ok p (SRIQT.roleTs ps s []).2⟩
    · obtain ⟨R,_,hR⟩ := SRIT.forall₂_left (SRIQT.roleTs_ok' ps s) r hr
      exact ⟨R,hR.mono (SRIQT.roleT_le p _).b⟩
  obtain ⟨R,k,hk,_⟩ := hh
  exact ⟨k,hle.b.rmap _ _ hk⟩

theorem kb_coverage {O : OWL.Ontology} {requested extra : List IRI} {T : SRIQKBTranslation}
    (hT : translateSRIQKB O requested extra = some T) {ps : List ObjProp} {p r : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) (hr : r ∈ p :: ps) :
    ∃ k, (EL.propIRI r,k) ∈ T.rnames ∧ k < T.roleCount := by
  unfold translateSRIQKB at hT
  split at hT
  case isFalse => simp at hT
  dsimp only at hT
  split at hT
  case isFalse => simp at hT
  obtain ⟨A,_,rfl⟩ := Option.map_eq_some_iff.1 hT
  obtain ⟨k,hk⟩ := run_coverage _ requested (chain_mem_kb _ h) hr
  refine ⟨k,Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hk,?_⟩
  obtain ⟨b,hb,_,_,hF⟩ := SRIQT.run_spec (SRIQKB.kbTBox O (SRIQKB.defBase O requested)) requested
  have hwf := hF ▸ SRIQT.foldl_trans_wf _ _ (SRIQT.start_wf hb)
  have hd := hwf.b.rmap _ _ hk
  exact (Array.getElem?_eq_some_iff.1 hd).1

theorem data_coverage {O : OWL.Ontology} {requested extra : List IRI} {T : SRIQDKBTranslation}
    (hT : translateSRIQDKB O requested extra = some T) {ps : List ObjProp} {p r : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) (hr : r ∈ p :: ps) :
    ∃ k, (EL.propIRI r,k) ∈ T.obj.rnames ∧ k < T.obj.roleCount :=
  kb_coverage (translateSRIQDKB_obj hT).1 (chain_mem_data _ h) hr

theorem nominal_coverage {O : OWL.Ontology} {T : SRIQDKBTranslation}
    (hT : translateSHOIQD O [] = some T) {ps : List ObjProp} {p r : ObjProp}
    (h : Axiom.subObjectPropertyOf ps p ∈ O.axioms) (hr : r ∈ p :: ps) :
    ∃ k, (EL.propIRI r,k) ∈ T.obj.rnames ∧ k < T.obj.roleCount := by
  unfold translateSHOIQD at hT
  split at hT
  · exact data_coverage hT (chain_mem_nominal [] h) hr
  · simp at hT

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.nominal_coverage

namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend

theorem roleOfT_exists {T : SRIQDKBTranslation} {b : EL.St}
    (hr : T.obj.rnames = b.rmap.toList) {p : ObjProp} (hp : p.isBasic = true)
    {k : Nat} (hk : (EL.propIRI p,k) ∈ T.obj.rnames) (hlt : k < T.obj.roleCount) :
    ∃ R, roleOfT T p = some R := by
  have hm : b.rmap[EL.propIRI p]? = some k :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.1 (hr ▸ hk)
  unfold roleOfT
  cases hf : T.obj.rnames.find? (fun e => e.1 == EL.propIRI p) with
  | none =>
    have hn := List.find?_eq_none.1 hf _ hk
    simp at hn
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    rw [beq_iff_eq] at heq
    have hem : b.rmap[e.1]? = some e.2 := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 (hr ▸ he)
    rw [heq,hm] at hem
    have hek : e.2 = k := (Option.some.inj hem).symm
    simp only [Option.bind_some,hek]
    cases p <;> simp_all [ObjProp.isBasic,SRIT.mkRT,SRIT.finRT]

theorem roleOfL_exists {T : SRIQDKBTranslation} (rs : List ObjProp)
    (h : ∀ p ∈ rs, ∃ R, roleOfT T p = some R) : ∃ body, roleOfL T rs = some body := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨R,hR⟩ := h p (by simp)
    obtain ⟨body,hbody⟩ := ih (fun r hr => h r (by simp [hr]))
    exact ⟨R::body,by simp only [roleOfL,hR,hbody]⟩

theorem roleClause_exists {T : SRIQDKBTranslation} {ax : Axiom}
    (hax : ax.isRoleC3 = true)
    (hc : ∀ p ∈ offProps ax, ∃ R, roleOfT T p = some R) :
    ∃ L, roleClause T ax = some L := by
  cases ax with
  | subObjectPropertyOf ps p =>
    cases p with
    | top => exact ⟨[],rfl⟩
    | named r | inv r | bot =>
      have hp := hc _ (List.mem_append_right ps List.mem_cons_self)
      obtain ⟨R,hR⟩ := hp
      obtain ⟨body,hb⟩ := roleOfL_exists ps (fun p hp => hc p (List.mem_append_left _ hp))
      exact ⟨[.chain body R],by simp only [roleClause,hb,hR]⟩
  | reflexive r =>
    obtain ⟨R,hR⟩ := hc r (by simp [offProps])
    exact ⟨[.chain [] R],by simp only [roleClause,hR,Option.map_some]⟩
  | subDataPropertyOf p q => exact ⟨[],rfl⟩
  | _ => simp [Axiom.isRoleC3] at hax

/-- For the extracted-role route, lookup success is guaranteed by its retained
identity inclusions; no bound on the number or length of source axioms occurs. -/
theorem roleCls_exists {O : OWL.Ontology} {T : SRIQDKBTranslation} {b : EL.St}
    (hT : translateSHOIQD (roleOff O) [] = some T)
    (hr : T.obj.rnames = b.rmap.toList) : ∃ E, roleCls T O = some E := by
  apply Option.isSome_iff_exists.1
  apply SRIQKB.collect_isSome
  intro ax hax
  obtain ⟨ham,hac⟩ := List.mem_filter.1 hax
  apply Option.isSome_iff_exists.2
  apply roleClause_exists hac
  intro p hp
  have hmem : Axiom.subObjectPropertyOf [p] p ∈ (roleOff O).axioms := by
    apply List.mem_flatMap.2
    refine ⟨ax,ham,?_⟩
    simp only [offAx,hac,↓reduceIte]
    exact List.mem_map.2 ⟨p,hp,rfl⟩
  obtain ⟨k,hk,hlt⟩ := nominal_coverage (r := p) hT hmem (by simp)
  exact roleOfT_exists hr (offProps_basic hac p hp) hk hlt

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.roleCls_exists
