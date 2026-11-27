import ContextCalculus.OWL.Rules
import Mathlib.Data.List.Pairwise

/-! Reassign a fresh named individual's denotation without changing the original
ontology, its named domain, rule assignments, datatype map or built-in reading. -/
namespace ContextCalculus.OWL.FreshIndividual

variable {DM : DatatypeMap} {D : Type}

def reassign (I : Interp DM D) (a : IRI) (x : D) : Interp DM D :=
  { I with ind := fun i => if i = .named a then x else I.ind i }

@[simp] theorem reassign_self (I : Interp DM D) (a : IRI) (x : D) :
    (reassign I a x).ind (.named a) = x := by simp [reassign]

theorem reassign_ind (I : Interp DM D) (a : IRI) (x : D) (i : Individual)
    (hi : a ∉ i.namedIRI) : (reassign I a x).ind i = I.ind i := by
  cases i with
  | named b => simp only [Individual.namedIRI, List.mem_singleton] at hi; simp [reassign, Ne.symm hi]
  | anon b => simp [reassign]

@[simp] theorem reassign_prop (I : Interp DM D) (a : IRI) (x : D) (r : ObjProp) :
    (reassign I a x).prop r = I.prop r := by cases r <;> rfl
@[simp] theorem reassign_dp (I : Interp DM D) (a : IRI) (x : D) (r : DataProp) :
    (reassign I a x).dp r = I.dp r := by cases r <;> rfl
@[simp] theorem reassign_drExt (I : Interp DM D) (a : IRI) (x : D) (r : DataRange) :
    (reassign I a x).drExt r = I.drExt r := rfl

@[simp] theorem reassign_chain (I : Interp DM D) (a : IRI) (x : D) :
    ∀ rs : List ObjProp, (reassign I a x).chain rs = I.chain rs
  | [] => rfl
  | r :: rs => by funext y z; simp only [Interp.chain,reassign_prop,reassign_chain I a x rs]

theorem ext_reassign (I : Interp DM D) (a : IRI) (x : D) :
    ∀ c : ClassExpr, a ∉ c.namedIndividuals → (reassign I a x).ext c = I.ext c
  | .and cs, h => by
    have he : ∀ c ∈ cs, (reassign I a x).ext c = I.ext c := by
      intro c hc; apply ext_reassign I a x c; intro ha; apply h
      simp only [ClassExpr.namedIndividuals, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      exact ⟨c,hc,ha⟩
    funext y; apply propext; simp only [Interp.ext]
    exact ⟨fun H c hc => by simpa only [he c hc] using H c hc,
      fun H c hc => by simpa only [he c hc] using H c hc⟩
  | .or cs, h => by
    have he : ∀ c ∈ cs, (reassign I a x).ext c = I.ext c := by
      intro c hc; apply ext_reassign I a x c; intro ha; apply h
      simp only [ClassExpr.namedIndividuals, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      exact ⟨c,hc,ha⟩
    funext y; apply propext; simp only [Interp.ext]
    exact ⟨fun ⟨c,hc,hc'⟩ => ⟨c,hc,by simpa only [he c hc] using hc'⟩,
      fun ⟨c,hc,hc'⟩ => ⟨c,hc,by simpa only [he c hc] using hc'⟩⟩
  | .not c, h => by funext y; simp only [Interp.ext, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .some r c, h => by funext y; simp only [Interp.ext, reassign_prop, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .all r c, h => by funext y; simp only [Interp.ext, reassign_prop, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .min n r c, h => by funext y; simp only [Interp.ext, reassign_prop, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .max n r c, h => by funext y; simp only [Interp.ext, reassign_prop, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .exact n r c, h => by funext y; simp only [Interp.ext, reassign_prop, ext_reassign I a x c (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .oneOf members, h => by
    have hi : ∀ i ∈ members, (reassign I a x).ind i = I.ind i := by
      intro i hi; apply reassign_ind; intro ha
      exact h (by simpa only [ClassExpr.namedIndividuals] using List.mem_flatMap.2 ⟨i,hi,ha⟩)
    funext y; apply propext; simp only [Interp.ext]
    exact ⟨fun ⟨i,hi',he⟩ => ⟨i,hi',by simpa only [hi i hi'] using he⟩,
      fun ⟨i,hi',he⟩ => ⟨i,hi',by simpa only [hi i hi'] using he⟩⟩
  | .hasValue r i, h => by funext y; simp only [Interp.ext,reassign_prop,reassign_ind I a x i (by simpa only [ClassExpr.namedIndividuals] using h)]
  | .cls _, _ | .thing, _ | .nothing, _ | .hasSelf _, _
  | .dataSome .., _ | .dataAll .., _ | .dataHasValue .., _
  | .dataMin .., _ | .dataMax .., _ | .dataExact .., _ => by
    funext y; simp only [Interp.ext,reassign_prop,reassign_dp,reassign_drExt] <;> rfl
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega) | omega

theorem isNamed_reassign (I : Interp DM D) (a : IRI) (x : D) (N : List IRI)
    (ha : a ∉ N) (y : D) : (reassign I a x).IsNamed N y ↔ I.IsNamed N y := by
  have hi : ∀ b ∈ N, (reassign I a x).ind (.named b) = I.ind (.named b) := by
    intro b hb; apply reassign_ind; simpa only [Individual.namedIRI,List.mem_singleton] using
      (show a ≠ b from fun h => ha (h ▸ hb))
  simp only [Interp.IsNamed]
  exact ⟨fun ⟨b,hb,he⟩ => ⟨b,hb,by simpa only [hi b hb] using he⟩,
    fun ⟨b,hb,he⟩ => ⟨b,hb,by simpa only [hi b hb] using he⟩⟩

private theorem pairwise_congr {α : Type} {xs : List α} {P Q : α → α → Prop}
    (h : ∀ u ∈ xs, ∀ v ∈ xs, P u v ↔ Q u v) : xs.Pairwise P ↔ xs.Pairwise Q :=
  ⟨List.Pairwise.imp_of_mem (fun hu hv hp => (h _ hu _ hv).1 hp),
   List.Pairwise.imp_of_mem (fun hu hv hp => (h _ hu _ hv).2 hp)⟩

theorem sat_reassign (I : Interp DM D) (a : IRI) (x : D) (N : List IRI)
    (hN : a ∉ N) (ax : Axiom) (ha : a ∉ ax.namedIndividuals) :
    (reassign I a x).sat N ax ↔ I.sat N ax := by
  have he := ext_reassign I a x
  have hi := reassign_ind I a x
  cases ax with
  | subClassOf c d =>
    simp only [Axiom.namedIndividuals,List.mem_append,not_or] at ha
    simp only [Interp.sat,he c ha.1,he d ha.2]
  | equivalentClasses cs =>
    have hc : ∀ c ∈ cs, (reassign I a x).ext c = I.ext c := fun c hc =>
      he c (fun h => ha (List.mem_flatMap.2 ⟨c,hc,h⟩))
    simp only [Interp.sat]
    constructor <;> intro H c hcm d hdm y hy
    · simpa only [hc d hdm] using H c hcm d hdm y (by simpa only [hc c hcm] using hy)
    · simpa only [hc d hdm] using H c hcm d hdm y (by simpa only [hc c hcm] using hy)
  | disjointClasses cs =>
    apply pairwise_congr; intro c hc d hd
    simp only [he c (fun h => ha (List.mem_flatMap.2 ⟨c,hc,h⟩)),
      he d (fun h => ha (List.mem_flatMap.2 ⟨d,hd,h⟩))]
  | disjointUnion c cs =>
    have hc : ∀ d ∈ cs, (reassign I a x).ext d = I.ext d := fun d hd =>
      he d (fun h => ha (List.mem_flatMap.2 ⟨d,hd,h⟩))
    simp only [Interp.sat]
    apply and_congr
    · apply forall_congr'; intro y; apply iff_congr Iff.rfl
      exact ⟨fun ⟨d,hd,hy⟩ => ⟨d,hd,by simpa only [hc d hd] using hy⟩,
        fun ⟨d,hd,hy⟩ => ⟨d,hd,by simpa only [hc d hd] using hy⟩⟩
    · apply pairwise_congr; intro c hc' d hd; simp only [hc c hc',hc d hd]
  | domain r c => simp only [Interp.sat,reassign_prop,he c ha]
  | range r c => simp only [Interp.sat,reassign_prop,he c ha]
  | dataDomain r c => simp only [Interp.sat,reassign_dp,he c ha]
  | hasKey c rs ps =>
    simp only [Interp.sat,reassign_prop,reassign_dp,isNamed_reassign I a x N hN,he c ha]
  | sameIndividual members =>
    have hj : ∀ i ∈ members, (reassign I a x).ind i = I.ind i := fun i hm =>
      hi i (fun h => ha (List.mem_flatMap.2 ⟨i,hm,h⟩))
    simp only [Interp.sat]
    constructor <;> intro H i hi' j hj'
    · simpa only [hj i hi',hj j hj'] using H i hi' j hj'
    · simpa only [hj i hi',hj j hj'] using H i hi' j hj'
  | differentIndividuals members =>
    apply pairwise_congr; intro i hi' j hj'
    simp only [hi i (fun h => ha (List.mem_flatMap.2 ⟨i,hi',h⟩)),
      hi j (fun h => ha (List.mem_flatMap.2 ⟨j,hj',h⟩))]
  | classAssertion c i =>
    simp only [Axiom.namedIndividuals,List.mem_append,not_or] at ha
    simp only [Interp.sat,he c ha.1,hi i ha.2]
  | objectPropertyAssertion r i j | negativeObjectPropertyAssertion r i j =>
    simp only [Axiom.namedIndividuals,List.mem_append,not_or] at ha
    simp only [Interp.sat,reassign_prop,hi i ha.1,hi j ha.2]
  | dataPropertyAssertion r i l | negativeDataPropertyAssertion r i l =>
    simp only [Interp.sat,reassign_dp,hi i ha]
  | _ => first | exact Iff.rfl | simp only [Interp.sat,reassign_chain,reassign_prop]

theorem arg_reassign (I : Interp DM D) (a : IRI) (x : D) (σ : IRI → D)
    (v : IArg) (hv : a ∉ v.named) : v.val (reassign I a x) σ = v.val I σ := by
  cases v with
  | var _ => rfl
  | ind i => exact reassign_ind I a x i hv

theorem atom_reassign (bi : BuiltIns DM) (I : Interp DM D) (a : IRI) (x : D)
    (σ : IRI → D) (δ : IRI → DM.Val) (atom : RAtom) (ha : a ∉ atom.named) :
    atom.sat bi (reassign I a x) σ δ ↔ atom.sat bi I σ δ := by
  have hi := arg_reassign I a x σ
  cases atom with
  | cls c v =>
    simp only [RAtom.named,List.mem_append,not_or] at ha
    simp only [RAtom.sat,ext_reassign I a x c ha.1,hi v ha.2]
  | obj r v w | same v w | diff v w =>
    simp only [RAtom.named,List.mem_append,not_or] at ha
    simp only [RAtom.sat,reassign_prop,hi v ha.1,hi w ha.2]
  | data p v d => simp only [RAtom.sat,reassign_dp,hi v ha]
  | drange r d => exact Iff.rfl
  | builtin f args => exact Iff.rfl

/-- The exact source named domain is retained, including names occurring only
in rules. Neither individual-variable nor data-variable assignments change. -/
theorem rule_reassign (bi : BuiltIns DM) (I : Interp DM D) (a : IRI) (x : D)
    (N : List IRI) (hN : a ∉ N) (ρ : DLRule) (hρ : a ∉ ρ.named) :
    ρ.sat bi (reassign I a x) N ↔ ρ.sat bi I N := by
  have hb : ∀ atom ∈ ρ.body, a ∉ atom.named := fun atom hm ha =>
    hρ (List.mem_flatMap.2 ⟨atom,List.mem_append_left _ hm,ha⟩)
  have hh : ∀ atom ∈ ρ.head, a ∉ atom.named := fun atom hm ha =>
    hρ (List.mem_flatMap.2 ⟨atom,List.mem_append_right _ hm,ha⟩)
  simp only [DLRule.sat,isNamed_reassign I a x N hN]
  constructor
  · intro H σ δ hσ hbody atom hm
    exact (atom_reassign bi I a x σ δ atom (hh atom hm)).1
      (H σ δ hσ (fun atom hm => (atom_reassign bi I a x σ δ atom (hb atom hm)).2 (hbody atom hm)) atom hm)
  · intro H σ δ hσ hbody atom hm
    exact (atom_reassign bi I a x σ δ atom (hh atom hm)).2
      (H σ δ hσ (fun atom hm => (atom_reassign bi I a x σ δ atom (hb atom hm)).1 (hbody atom hm)) atom hm)

/-- Every semantic named-individual occurrence of an original axiom, including
nominals and key class expressions, belongs to the fixed source named domain. -/
theorem named_axiom_mem {R : OntologyR} {ax : Axiom} (hax : ax ∈ R.onto.axioms)
    {a : IRI} (ha : a ∈ ax.namedIndividuals) : a ∈ R.named :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨ax,hax,ha⟩)

theorem named_rule_mem {R : OntologyR} {ρ : DLRule} (hρ : ρ ∈ R.rules)
    {a : IRI} (ha : a ∈ ρ.named) : a ∈ R.named :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨ρ,hρ,ha⟩)

/-- Rule constants and individuals nested in a ClassAtom are covered too. -/
theorem named_rule_atom_mem {R : OntologyR} {ρ : DLRule} (hρ : ρ ∈ R.rules)
    {atom : RAtom} (hm : atom ∈ ρ.body ++ ρ.head) {a : IRI} (ha : a ∈ atom.named) :
    a ∈ R.named := named_rule_mem hρ (List.mem_flatMap.2 ⟨atom,hm,ha⟩)

/-- All OWL axioms, keys and DL-safe rules retain their meaning. The datatype
map and built-in interpretation are arbitrary parameters and remain fixed. -/
theorem modelR_reassign (bi : BuiltIns DM) {R : OntologyR} (I : Interp DM D)
    (a : IRI) (x : D) (ha : a ∉ R.named) :
    ModelR bi R (reassign I a x) ↔ ModelR bi R I := by
  have hax : ∀ ax ∈ R.onto.axioms, a ∉ ax.namedIndividuals :=
    fun ax hm hh => ha (named_axiom_mem hm hh)
  have hρ : ∀ ρ ∈ R.rules, a ∉ ρ.named := fun ρ hm hh => ha (named_rule_mem hm hh)
  constructor
  · intro H
    exact ⟨fun ax hm => (sat_reassign I a x R.named ha ax (hax ax hm)).1 (H.1 ax hm),
      fun ρ hm => (rule_reassign bi I a x R.named ha ρ (hρ ρ hm)).1 (H.2 ρ hm)⟩
  · intro H
    exact ⟨fun ax hm => (sat_reassign I a x R.named ha ax (hax ax hm)).2 (H.1 ax hm),
      fun ρ hm => (rule_reassign bi I a x R.named ha ρ (hρ ρ hm)).2 (H.2 ρ hm)⟩

end ContextCalculus.OWL.FreshIndividual
#print axioms ContextCalculus.OWL.FreshIndividual.ext_reassign
#print axioms ContextCalculus.OWL.FreshIndividual.sat_reassign

#print axioms ContextCalculus.OWL.FreshIndividual.rule_reassign
#print axioms ContextCalculus.OWL.FreshIndividual.modelR_reassign
