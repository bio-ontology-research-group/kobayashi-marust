import ContextCalculus.OWLFrontend.GeneralQueryPublication

/-! A source-bound decision interface for the existing typed query procedure.
There is no supplied answer, certificate, search fuel or model-size premise.
The procedure runs once; parse/admission failures produce no claim. -/
namespace ContextCalculus.OWLFrontend.GeneralQueryDecision
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open GeneralQueryPublication

def refusal : String := "source or typed query is outside the admitted rules/key/role/datatype fragment"

/-- Preserve both input strings verbatim and compute the actual Boolean once. -/
def decide (source query : String) : Except String Claim :=
  match prepare source query with
  | .error reason => .error reason
  | .ok (R,q) => match GeneralRules.typedQuery R q none with
    | none => .error refusal
    | some answer => .ok ⟨source,query,answer⟩

theorem decide_eq_ok_iff {source query : String} {p : Claim} :
    decide source query = .ok p ↔ p.source = source ∧ p.query = query ∧
      ∃ R q, prepare source query = .ok (R,q) ∧
        GeneralRules.typedQuery R q none = some p.answer := by
  unfold decide
  cases hp : prepare source query with
  | error reason => simp
  | ok pair =>
    obtain ⟨R,q⟩ := pair
    cases hv : GeneralRules.typedQuery R q none with
    | none => simp [hv]
    | some v =>
      cases p with
      | mk ps pq answer => simp [hv,Claim.mk.injEq,and_comm,and_left_comm,eq_comm]

/-- A decision is also accepted by the original candidate-checking contract. -/
theorem decide_accepts {source query : String} {p : Claim}
    (h : decide source query = .ok p) : checkPublication source query p = .ok true := by
  obtain ⟨hs,hq,R,q,hp,hv⟩ := decide_eq_ok_iff.1 h
  have hc := (checkClaim_true_iff source query R q p none).2 ⟨hs,hq,hv⟩
  simp [checkPublication,hp,hc]

/-- Both Boolean polarities concern the original parsed source and query. -/
theorem decide_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {p : Claim} (h : decide source query = .ok p) :
    p.source = source ∧ p.query = query ∧
      ∃ R q, ContextCalculus.OWL.parseR source = .ok R ∧ parseQuery query = .ok q ∧
        (p.answer = true ↔ GeneralRules.typedEntails (owl2MapP pat) bi R q) :=
  checkPublication_sound pat bi (decide_accepts h)

/-- Exact executable domain, with no supplied hint or finite-model premise. -/
theorem decide_exists_iff_admitted {source query : String} {R : OntologyR}
    {q : GeneralNominalQuery} (hp : prepare source query = .ok (R,q)) :
    (∃ p, decide source query = .ok p) ↔ GeneralRules.typedQueryAdmittedB R q = true := by
  rw [← GeneralRules.typedQuery_isSome_iff R q none]
  cases hv : GeneralRules.typedQuery R q none <;> simp [decide,hp,hv]

/-- Correctness and completeness of a particular bound Boolean result. -/
theorem decide_result_iff (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {R : OntologyR} {q : GeneralNominalQuery}
    (hp : prepare source query = .ok (R,q)) (v : Bool) :
    decide source query = .ok ⟨source,query,v⟩ ↔
      GeneralRules.typedQueryAdmittedB R q = true ∧
        (v = true ↔ GeneralRules.typedEntails (owl2MapP pat) bi R q) := by
  rw [decide_eq_ok_iff]
  simpa [hp] using GeneralRules.typedQuery_result_iff pat bi R q none v

theorem decide_parse_refusal {source query reason : String}
    (hp : prepare source query = .error reason) :
    decide source query = .error reason := by simp [decide,hp]

theorem decide_admission_refusal {source query : String} {R : OntologyR}
    {q : GeneralNominalQuery} (hp : prepare source query = .ok (R,q))
    (ha : GeneralRules.typedQueryAdmittedB R q ≠ true) :
    decide source query = .error refusal := by
  have hn : GeneralRules.typedQuery R q none = none := by
    cases hv : GeneralRules.typedQuery R q none with
    | none => rfl
    | some v =>
      exact False.elim (ha ((GeneralRules.typedQuery_isSome_iff R q none).1 (by simp [hv])))
  simp [decide,hp,hn]

end ContextCalculus.OWLFrontend.GeneralQueryDecision
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_eq_ok_iff
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_accepts
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_exists_iff_admitted
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_result_iff
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_parse_refusal
#print axioms ContextCalculus.OWLFrontend.GeneralQueryDecision.decide_admission_refusal
