import ContextCalculus.SROIQ.CFGSourceAdmission

/-! Role-clause provenance through the actual structural translator.
Class normalization cannot manufacture role inclusions. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open SRIQT
open SRIT (RoleOK)

/-- The generated source uses only these axiom forms after role extraction.
Class expressions may be arbitrary: they generate no role-chain clauses. -/
def BasicAx : Axiom → Prop
  | .subClassOf .. | .subObjectPropertyOf .. | .declareClass _ | .declareObjectProperty _ => True
  | _ => False

def Provenance (axs : List Axiom) (s : SRIQT.St) : Prop :=
  ∀ body S, SRIQ.Clause.chain body S ∈ s.out →
    ∃ ps p, Axiom.subObjectPropertyOf ps p ∈ axs ∧
      List.Forall₂ (RoleOK s.b) ps body ∧ RoleOK s.b p S

private theorem lift_pairs {s s' : SRIQT.St} (h : SRIQT.Le s s')
    {ps : List ObjProp} {rs : List SRIQT.RT} (hp : List.Forall₂ (RoleOK s.b) ps rs) :
    List.Forall₂ (RoleOK s'.b) ps rs := hp.imp (fun _ _ hR => hR.mono h.b)

theorem Provenance.of_noCh {axs : List Axiom} {s s' : SRIQT.St}
    (hp : Provenance axs s) (hl : SRIQT.Le s s') (hn : SRIQT.NoCh s s') : Provenance axs s' := by
  intro body S hc
  obtain ⟨ps,p,hm,hps,hp⟩ := hp body S (hn body S hc)
  exact ⟨ps,p,hm,lift_pairs hl hps,hp.mono hl.b⟩

theorem transAxiom_provenance {axs : List Axiom} {s : SRIQT.St}
    (hs : Provenance axs s) (ax : Axiom) (hax : ax ∈ axs) (hb : BasicAx ax) :
    Provenance axs (SRIQT.transAxiom s ax) := by
  cases ax with
  | subClassOf c d =>
    exact hs.of_noCh (transAxiom_le s _)
      ((transExpr_noCh c false s).trans ((transExpr_noCh d true _).trans
        (emit_noCh (by trivial) _)))
  | subObjectPropertyOf ps p =>
    let l := roleTs ps s []
    let a := roleT p l.2
    have hla : SRIQT.Le l.2 a.2 := roleT_le p l.2
    have hsa : SRIQT.Le s a.2 := (roleTs_le ps s []).trans hla
    have hp0 : Provenance axs a.2 := hs.of_noCh hsa
      ((roleTs_noCh ps s []).trans (roleT_noCh p l.2))
    intro body S hc
    change _ ∈ SRIQ.Clause.chain l.1 a.1 :: a.2.out at hc
    rcases List.mem_cons.1 hc with hc | hc
    · obtain ⟨rfl,rfl⟩ := SRIQ.Clause.chain.inj hc
      exact ⟨ps,p,hax,lift_pairs hla (roleTs_ok' ps s),roleT_ok p l.2⟩
    · exact hp0 body S hc
  | declareClass a | declareObjectProperty a => exact hs
  | _ => simp only [BasicAx] at hb

theorem fold_provenance (all : List Axiom) (axs : List Axiom) (s : SRIQT.St)
    (hs : Provenance all s) (hm : ∀ ax ∈ axs, ax ∈ all)
    (hb : ∀ ax ∈ axs, BasicAx ax) :
    Provenance all (axs.foldl SRIQT.transAxiom s) := by
  induction axs generalizing s with
  | nil => exact hs
  | cons ax axs ih =>
    exact ih _ (transAxiom_provenance hs ax (hm ax (by simp)) (hb ax (by simp)))
      (fun a ha => hm a (by simp [ha])) (fun a ha => hb a (by simp [ha]))

theorem start_provenance (axs : List Axiom) (b : EL.St) : Provenance axs (SRIQT.start b) := by
  intro body S hc
  simp [SRIQT.start] at hc

theorem run_provenance (O : OWL.Ontology) (requested : List IRI)
    (hb : ∀ ax ∈ O.axioms, BasicAx ax) : Provenance O.axioms (SRIQT.run O requested).1 := by
  obtain ⟨b,_,_,_,hF⟩ := SRIQT.run_spec O requested
  rw [← hF]
  exact fold_provenance _ _ _ (start_provenance _ b) (fun _ h => h) hb

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.run_provenance

namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend

/-- Preserve a property-chain predicate through the non-role preprocessing
passes, without making assumptions about their concept-name allocation. -/
def AxiomsShape (P : List ObjProp → ObjProp → Prop) (axs : List Axiom) : Prop :=
  ∀ ax ∈ axs, BasicAx ax ∧ ∀ ps p, ax = .subObjectPropertyOf ps p → P ps p

theorem shape_nominal {P : List ObjProp → ObjProp → Prop} {O : OWL.Ontology}
    (h : AxiomsShape P O.axioms) (requested : List IRI) :
    AxiomsShape P (SHOIQ.nomOntD O requested).axioms := by
  intro ax ha
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.1 ha
  obtain ⟨hb,hp⟩ := h a ha
  cases a <;> simp only [BasicAx] at hb
  all_goals simp only [SHOIQ.rwAxD,List.mem_singleton] at he
  all_goals subst ax
  all_goals first | (exact ⟨True.intro,hp⟩) | (exact ⟨True.intro,fun _ _ h => by cases h⟩)

theorem shape_data {P : List ObjProp → ObjProp → Prop} {O : OWL.Ontology}
    (h : AxiomsShape P O.axioms) (base : String) :
    AxiomsShape P (SHIQD.objOntK O base).axioms := by
  intro ax ha
  obtain ⟨a,hma,rfl⟩ := List.mem_map.1 ha
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.1 hma
  obtain ⟨hb,hp⟩ := h b hb
  cases b <;> simp only [BasicAx] at hb
  all_goals simp only [SHIQD.rwAxiomK,SHIQD.rwAxiom,List.mem_singleton] at he
  all_goals subst a
  all_goals simp only [SHIQD.absAxK,SHIQD.absAx]
  all_goals first | (exact ⟨True.intro,hp⟩) | (exact ⟨True.intro,fun _ _ h => by cases h⟩)

theorem shape_kb {P : List ObjProp → ObjProp → Prop} {O : OWL.Ontology}
    (h : AxiomsShape P O.axioms) (base : String) :
    AxiomsShape P (SRIQKB.kbTBox O base).axioms := by
  intro ax ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h ax (List.mem_filter.1 ha).1
  · obtain ⟨⟨a,j⟩,ha,he⟩ := List.mem_flatMap.1 ha
    have hb := (h a (SRIQKB.mem_of_zipIdx ha)).1
    cases a <;> simp_all only [BasicAx,SRIQKB.defAxioms,List.not_mem_nil]

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.shape_nominal
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.shape_data
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.shape_kb
