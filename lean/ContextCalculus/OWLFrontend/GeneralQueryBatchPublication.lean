import ContextCalculus.OWLFrontend.GeneralQueryPublication

/-! An explicit requested list of typed queries, with exact source/list binding
and every Boolean checked. There is no implicit query-family coverage claim. -/
namespace ContextCalculus.OWLFrontend.GeneralQueryBatchPublication
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

structure Request where
  source : String
  queries : List String

structure Candidate where
  source : String
  queries : List String
  answers : List Bool

/-- Preserve list length and order. Stop only on a failed check or refusal;
no unvisited tail can cause successful publication. -/
def checkAnswers (source : String) : List String → List Bool → Except String Bool
  | [], [] => .ok true
  | query :: queries, answer :: answers =>
    match GeneralQueryPublication.checkPublication source query ⟨source,query,answer⟩ with
    | .error e => .error e
    | .ok false => .ok false
    | .ok true => checkAnswers source queries answers
  | _, _ => .ok false

def CheckedAt (source query : String) (answer : Bool) : Prop :=
  GeneralQueryPublication.checkPublication source query ⟨source,query,answer⟩ = .ok true

theorem checkAnswers_true_iff (source : String) (queries : List String) (answers : List Bool) :
    checkAnswers source queries answers = .ok true ↔ List.Forall₂ (CheckedAt source) queries answers := by
  induction queries generalizing answers with
  | nil => cases answers <;> simp [checkAnswers]
  | cons q qs ih =>
    cases answers with
    | nil => simp [checkAnswers]
    | cons b bs =>
      unfold checkAnswers
      cases hc : GeneralQueryPublication.checkPublication source q ⟨source,q,b⟩ with
      | error e => simp [CheckedAt,hc]
      | ok result => cases result <;> simp [CheckedAt,hc,ih]

/-- Parse even an empty batch. An empty accepted batch certifies zero query
answers and makes no consistency or solver-admission claim. -/
def checkPublication (source : String) (request : Request) (candidate : Candidate) : Except String Bool :=
  if request.source == source && candidate.source == source && candidate.queries == request.queries then
    match ContextCalculus.OWL.parseR source with
    | .error e => .error e
    | .ok _ => checkAnswers source request.queries candidate.answers
  else .ok false

theorem checkPublication_true_iff (source : String) (request : Request) (candidate : Candidate) :
    checkPublication source request candidate = .ok true ↔
      request.source = source ∧ candidate.source = source ∧ candidate.queries = request.queries ∧
        (∃ R, ContextCalculus.OWL.parseR source = .ok R) ∧
        List.Forall₂ (CheckedAt source) request.queries candidate.answers := by
  by_cases hr : request.source = source
  · by_cases hc : candidate.source = source
    · by_cases hq : candidate.queries = request.queries
      · simp only [checkPublication,hr,hc,hq,beq_self_eq_true,Bool.and_self,ite_true]
        cases hp : ContextCalculus.OWL.parseR source with
        | error e => simp
        | ok R => simp [checkAnswers_true_iff]
      · simp [checkPublication,hq]
    · simp [checkPublication,hc]
  · simp [checkPublication,hr]

def AnswerExactAt (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    (source query : String) (answer : Bool) : Prop :=
  ∃ R Q q, ContextCalculus.OWL.parseR source = .ok R ∧ ContextCalculus.OWL.parse query = .ok Q ∧
    Q.axioms = [GeneralRules.queryAxiom q] ∧
    (answer = true ↔ EntailsAtR (owl2MapP pat) bi R (GeneralRules.queryAxiom q))

/-- Every position has its original parsed query meaning, including false
answers. Forall₂ simultaneously preserves positions and exact list length. -/
theorem checkPublication_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source : String} {request : Request} {candidate : Candidate}
    (h : checkPublication source request candidate = .ok true) :
    request.source = source ∧ candidate.source = source ∧ candidate.queries = request.queries ∧
      (∃ R, ContextCalculus.OWL.parseR source = .ok R) ∧
      List.Forall₂ (AnswerExactAt pat bi source) request.queries candidate.answers := by
  obtain ⟨hr,hc,hq,hp,hs⟩ := (checkPublication_true_iff source request candidate).1 h
  refine ⟨hr,hc,hq,hp,?_⟩
  apply List.Forall₂.imp _ hs
  intro query answer hab
  exact (GeneralQueryPublication.checkPublication_parsed_sound pat bi hab).2.2

theorem checkPublication_length {source : String} {request : Request} {candidate : Candidate}
    (h : checkPublication source request candidate = .ok true) :
    request.queries.length = candidate.answers.length :=
  ((checkPublication_true_iff source request candidate).1 h).2.2.2.2.length_eq

/-- Positional access cannot substitute, duplicate, omit or reorder a requested
query. Repeated queries already present in the request retain their positions. -/
theorem forall₂_get? {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : P x y := by
  induction h generalizing i with
  | nil => simp at hx
  | @cons a b as bs hab hrest ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy; subst x; subst y; exact hab
    | succ i => exact ih hx hy

theorem checkPublication_at (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source : String} {request : Request} {candidate : Candidate} {i : Nat} {query : String} {answer : Bool}
    (h : checkPublication source request candidate = .ok true)
    (hq : request.queries[i]? = some query) (ha : candidate.answers[i]? = some answer) :
    AnswerExactAt pat bi source query answer :=
  forall₂_get? (checkPublication_sound pat bi h).2.2.2.2 hq ha

/-- Completeness uses the actual singleton admission/semantic conditions;
there is no assumed solver or assumed finite search bound. -/
def AdmittedAnswerAt (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    (source query : String) (answer : Bool) : Prop :=
  ∃ R q, GeneralQueryPublication.prepare source query = .ok (R,q) ∧
    GeneralRules.typedQueryAdmittedB R q = true ∧
    (answer = true ↔ GeneralRules.typedEntails (owl2MapP pat) bi R q)

theorem checkPublication_complete (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source : String} {request : Request} {candidate : Candidate}
    (hr : request.source = source) (hc : candidate.source = source) (hq : candidate.queries = request.queries)
    (hp : ∃ R, ContextCalculus.OWL.parseR source = .ok R)
    (ha : List.Forall₂ (AdmittedAnswerAt pat bi source) request.queries candidate.answers) :
    checkPublication source request candidate = .ok true := by
  apply (checkPublication_true_iff source request candidate).2
  refine ⟨hr,hc,hq,hp,?_⟩
  apply List.Forall₂.imp _ ha
  intro query answer hab
  obtain ⟨R,q,hprep,hadmit,hsem⟩ := hab
  exact GeneralQueryPublication.checkPublication_complete pat bi none hprep rfl rfl hadmit hsem

end ContextCalculus.OWLFrontend.GeneralQueryBatchPublication
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkAnswers_true_iff
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkPublication_true_iff
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkPublication_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkPublication_length
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkPublication_at
#print axioms ContextCalculus.OWLFrontend.GeneralQueryBatchPublication.checkPublication_complete
