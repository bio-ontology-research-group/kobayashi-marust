import ContextCalculus.OWLFrontend.FiniteModelCompleteness

/-!
Finite vocabulary for direct object-model enumeration. Anonymous individuals
are collected as individuals, never confused with named IRIs. Agreement is
required only at symbols actually inspected by an expression or axiom.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.OWL

/-- All object individuals mentioned by a class expression, including anonymous IDs. -/
def classIndividuals : ClassExpr → List Individual
  | .and cs | .or cs => cs.attach.flatMap fun ⟨c, _⟩ => classIndividuals c
  | .not c | .some _ c | .all _ c | .min _ _ c | .max _ _ c | .exact _ _ c => classIndividuals c
  | .oneOf xs => xs
  | .hasValue _ a => [a]
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

/-- All object individuals inspected by an axiom. Declarations are harmless
but included, so the vocabulary also records declared named individuals. -/
def axiomIndividuals : Axiom → List Individual
  | .subClassOf c d => classIndividuals c ++ classIndividuals d
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      cs.flatMap classIndividuals
  | .domain _ c | .range _ c | .dataDomain _ c | .hasKey c _ _ => classIndividuals c
  | .sameIndividual xs | .differentIndividuals xs => xs
  | .classAssertion c a => classIndividuals c ++ [a]
  | .objectPropertyAssertion _ a b | .negativeObjectPropertyAssertion _ a b => [a, b]
  | .dataPropertyAssertion _ a _ | .negativeDataPropertyAssertion _ a _ => [a]
  | .declareNamedIndividual a => [.named a]
  | _ => []

def AgreeOn {α β : Type} (xs : List α) (f g : α → β) : Prop :=
  ∀ x ∈ xs, f x = g x

namespace AgreeOn
theorem mono {α β : Type} {xs ys : List α} {f g : α → β}
    (h : AgreeOn ys f g) (hsub : ∀ x ∈ xs, x ∈ ys) : AgreeOn xs f g :=
  fun x hx => h x (hsub x hx)

theorem left {α β : Type} {xs ys : List α} {f g : α → β}
    (h : AgreeOn (xs ++ ys) f g) : AgreeOn xs f g :=
  h.mono fun _ hx => List.mem_append_left _ hx

theorem right {α β : Type} {xs ys : List α} {f g : α → β}
    (h : AgreeOn (xs ++ ys) f g) : AgreeOn ys f g :=
  h.mono fun _ hx => List.mem_append_right _ hx

theorem flat {α β γ : Type} {xs : List α} {k : α → List β} {f g : β → γ}
    (h : AgreeOn (xs.flatMap k) f g) {x : α} (hx : x ∈ xs) : AgreeOn (k x) f g :=
  h.mono fun _ hy => List.mem_flatMap.mpr ⟨x, hx, hy⟩

theorem attached {α β γ : Type} {xs : List α} {k : α → List β} {f g : β → γ}
    (h : AgreeOn (xs.attach.flatMap fun x => k x.val) f g) {x : α} (hx : x ∈ xs) :
    AgreeOn (k x) f g :=
  h.flat (List.mem_attach _ ⟨x, hx⟩)
end AgreeOn

theorem all_congr_on {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem any_congr_on {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem pairwise_congr_on {α : Type} (xs : List α) {f g : α → α → Bool}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y = g x y) : pairwiseB f xs = pairwiseB g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [pairwiseB]
      rw [all_congr_on xs (fun y hy => h x (by simp) y (by simp [hy])),
        ih (fun y hy z hz => h y (by simp [hy]) z (by simp [hz]))]

namespace FiniteInterpretation
variable {n : Nat} {I J : FiniteInterpretation n}

theorem evalRole_congr (r : ObjProp) (h : AgreeOn r.names I.role J.role) :
    I.evalRole r = J.evalRole r := by
  cases r with
  | named a => exact h _ (by simp [ObjProp.names])
  | inv a => funext x y; simp only [evalRole, h a (by simp [ObjProp.names])]
  | top | bot => rfl

/-- The executable expression evaluator inspects only its finite vocabulary. -/
theorem evalClass_congr : ∀ c,
    AgreeOn c.names I.cls J.cls → AgreeOn c.roleNames I.role J.role →
    AgreeOn (classIndividuals c) I.ind J.ind → I.evalClass c = J.evalClass c
  | .cls a, hc, _, _ => by
      funext x
      simp only [evalClass, hc a (by simp [ClassExpr.names])]
  | .thing, _, _, _ | .nothing, _, _, _ => by funext x; simp only [evalClass]
  | .and cs, hc, hr, hi => by
      simp only [ClassExpr.names, ClassExpr.roleNames, classIndividuals] at hc hr hi
      funext x
      simp only [evalClass]
      apply all_congr_on
      intro c _
      exact congrFun (evalClass_congr c.val (hc.attached c.property)
        (hr.attached c.property) (hi.attached c.property)) x
  | .or cs, hc, hr, hi => by
      simp only [ClassExpr.names, ClassExpr.roleNames, classIndividuals] at hc hr hi
      funext x
      simp only [evalClass]
      apply any_congr_on
      intro c _
      exact congrFun (evalClass_congr c.val (hc.attached c.property)
        (hr.attached c.property) (hi.attached c.property)) x
  | .not c, hc, hr, hi => by
      simp only [ClassExpr.names, ClassExpr.roleNames, classIndividuals] at hc hr hi
      funext x; simp only [evalClass, evalClass_congr c hc hr hi]
  | .some r c, hc, hr, hi | .all r c, hc, hr, hi
  | .min k r c, hc, hr, hi | .max k r c, hc, hr, hi | .exact k r c, hc, hr, hi => by
      funext x
      simp only [ClassExpr.names, ClassExpr.roleNames, classIndividuals] at hc hr hi
      simp only [evalClass, evalRole_congr r hr.left, evalClass_congr c hc hr.right hi]
  | .oneOf xs, _, _, hi => by
      simp only [classIndividuals] at hi
      funext x
      simp only [evalClass]
      exact any_congr_on xs fun a ha => by rw [hi a ha]
  | .hasValue r a, _, hr, hi => by
      simp only [ClassExpr.roleNames] at hr
      funext x
      simp only [evalClass, evalRole_congr r hr, hi a (by simp [classIndividuals])]
  | .hasSelf r, _, hr, _ => by
      simp only [ClassExpr.roleNames] at hr
      funext x; simp only [evalClass, evalRole_congr r hr]
  | .dataSome .., _, _, _ | .dataAll .., _, _, _ | .dataHasValue .., _, _, _
  | .dataMin .., _, _, _ | .dataMax .., _, _, _ | .dataExact .., _, _, _ => by
      funext x; simp only [evalClass]
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem c.property; omega)
    | omega

theorem evalChain_congr : ∀ rs,
    AgreeOn (rs.flatMap ObjProp.names) I.role J.role → I.evalChain rs = J.evalChain rs
  | [], _ => rfl
  | r :: rs, hr => by
      simp only [List.flatMap_cons] at hr
      funext x z
      simp only [evalChain, evalRole_congr r hr.left, evalChain_congr rs hr.right]

/-- Axiom evaluation also depends only on the symbols the axiom mentions.
Repeated operands are preserved: only vocabulary lists may be deduplicated. -/
theorem evalAxiom_congr (ax : Axiom)
    (hc : AgreeOn ax.classNames I.cls J.cls)
    (hr : AgreeOn ax.objectPropertyNames I.role J.role)
    (hi : AgreeOn (axiomIndividuals ax) I.ind J.ind) :
    I.evalAxiom ax = J.evalAxiom ax := by
  cases ax with
  | subClassOf c d =>
      simp only [Axiom.classNames, Axiom.objectPropertyNames, axiomIndividuals] at hc hr hi
      simp only [evalAxiom, evalClass_congr c hc.left hr.left hi.left,
        evalClass_congr d hc.right hr.right hi.right]
  | equivalentClasses cs =>
      apply all_congr_on cs
      intro c hcm
      apply all_congr_on cs
      intro d hdm
      simp only [evalClass_congr c (hc.flat hcm) (hr.flat hcm) (hi.flat hcm),
        evalClass_congr d (hc.flat hdm) (hr.flat hdm) (hi.flat hdm)]
  | disjointClasses cs =>
      apply pairwise_congr_on cs
      intro c hcm d hdm
      simp only [evalClass_congr c (hc.flat hcm) (hr.flat hcm) (hi.flat hcm),
        evalClass_congr d (hc.flat hdm) (hr.flat hdm) (hi.flat hdm)]
  | domain r c | range r c =>
      simp only [Axiom.objectPropertyNames] at hr
      simp only [evalAxiom, evalRole_congr r hr.left, evalClass_congr c hc hr.right hi]
  | subObjectPropertyOf rs r =>
      simp only [Axiom.objectPropertyNames] at hr
      simp only [evalAxiom, evalChain_congr rs hr.left, evalRole_congr r hr.right]
  | equivalentObjectProperties rs =>
      apply all_congr_on rs
      intro r hrm
      apply all_congr_on rs
      intro s hsm
      simp only [evalRole_congr r (hr.flat hrm), evalRole_congr s (hr.flat hsm)]
  | inverseObjectProperties r s =>
      simp only [Axiom.objectPropertyNames] at hr
      simp only [evalAxiom, evalRole_congr r hr.left, evalRole_congr s hr.right]
  | transitive r | symmetric r | functional r | inverseFunctional r
  | reflexive r | irreflexive r | asymmetric r =>
      simp only [evalAxiom, evalRole_congr r hr]
  | disjointUnion a cs =>
      have ha := hc a (by simp [Axiom.classNames])
      have hc' : AgreeOn (cs.flatMap ClassExpr.names) I.cls J.cls :=
        hc.mono fun _ hx => by simp [Axiom.classNames, hx]
      have he : ∀ c ∈ cs, I.evalClass c = J.evalClass c :=
        fun c hm => evalClass_congr c (hc'.flat hm) (hr.flat hm) (hi.flat hm)
      have hany : ∀ x, cs.any (fun c => I.evalClass c x) = cs.any (fun c => J.evalClass c x) :=
        fun x => any_congr_on cs fun c hm => congrFun (he c hm) x
      simp only [evalAxiom, ha, hany]
      congr 1
      exact pairwise_congr_on cs fun c hc d hd => by rw [he c hc, he d hd]
  | disjointObjectProperties rs =>
      apply pairwise_congr_on rs
      intro r hrm s hsm
      simp only [evalRole_congr r (hr.flat hrm), evalRole_congr s (hr.flat hsm)]
  | sameIndividual xs =>
      apply all_congr_on xs
      intro a ha
      apply all_congr_on xs
      intro b hb
      rw [hi a ha, hi b hb]
  | differentIndividuals xs =>
      exact pairwise_congr_on xs fun a ha b hb => by rw [hi a ha, hi b hb]
  | classAssertion c a =>
      simp only [axiomIndividuals] at hi
      simp only [evalAxiom, evalClass_congr c hc hr hi.left, hi.right a (by simp)]
  | objectPropertyAssertion r a b | negativeObjectPropertyAssertion r a b =>
      simp only [evalAxiom, evalRole_congr r hr,
        hi a (by simp [axiomIndividuals]), hi b (by simp [axiomIndividuals])]
  | _ => rfl

end FiniteInterpretation

structure Vocabulary where
  classes : List IRI
  roles : List IRI
  individuals : List Individual

def Vocabulary.ofAxioms (axs : List Axiom) : Vocabulary where
  classes := axs.flatMap Axiom.classNames |>.eraseDups
  roles := axs.flatMap Axiom.objectPropertyNames |>.eraseDups
  individuals := axs.flatMap axiomIndividuals |>.eraseDups

def Vocabulary.ofOntologyQuery (O : Ontology) (q : Option Axiom) : Vocabulary :=
  .ofAxioms (O.axioms ++ q.toList)

def Vocabulary.Agrees {n : Nat} (V : Vocabulary) (I J : FiniteInterpretation n) : Prop :=
  AgreeOn V.classes I.cls J.cls ∧ AgreeOn V.roles I.role J.role ∧
    AgreeOn V.individuals I.ind J.ind

theorem Vocabulary.evalAxiom_eq {n : Nat} {axs : List Axiom}
    {I J : FiniteInterpretation n} (h : (Vocabulary.ofAxioms axs).Agrees I J)
    {ax : Axiom} (hm : ax ∈ axs) : I.evalAxiom ax = J.evalAxiom ax := by
  apply FiniteInterpretation.evalAxiom_congr
  · exact h.1.mono fun a ha => by
      simp only [ofAxioms, List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨ax, hm, ha⟩
  · exact h.2.1.mono fun r hr => by
      simp only [ofAxioms, List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨ax, hm, hr⟩
  · exact h.2.2.mono fun a ha => by
      simp only [ofAxioms, List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨ax, hm, ha⟩

theorem Vocabulary.checkModel_eq {n : Nat} {O : Ontology} {q : Option Axiom}
    {I J : FiniteInterpretation n} (h : (Vocabulary.ofOntologyQuery O q).Agrees I J) :
    I.checkModel O = J.checkModel O := by
  apply all_congr_on O.axioms
  intro ax ha
  rw [Vocabulary.evalAxiom_eq h (List.mem_append_left _ ha)]

theorem Vocabulary.query_eq {n : Nat} {O : Ontology} {q : Axiom}
    {I J : FiniteInterpretation n} (h : (Vocabulary.ofOntologyQuery O (some q)).Agrees I J) :
    I.evalAxiom q = J.evalAxiom q :=
  Vocabulary.evalAxiom_eq h (by simp)

#print axioms FiniteInterpretation.evalClass_congr
#print axioms FiniteInterpretation.evalAxiom_congr
#print axioms Vocabulary.checkModel_eq
#print axioms Vocabulary.query_eq

end ContextCalculus.OWLFrontend.FiniteCover
