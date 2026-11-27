import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries

/-! Original-source typed query publication with explicit source/query text
bindings. The candidate supplies both original texts and one Boolean; no
hash injectivity, name normalization or assumed solver property is used. -/
namespace ContextCalculus.OWLFrontend.GeneralQueryPublication
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

structure Claim where
  source : String
  query : String
  answer : Bool

/-- Exactly one of the six existing typed query families. Subsumption uses
ordinary named classes; built-in or compound subsumption operands decline. -/
def decodeQuery (O : Ontology) : Except String GeneralNominalQuery :=
  match O.axioms with
  | [.subClassOf (.cls a) (.cls b)] => .ok (.sub a b)
  | [.classAssertion c a] => .ok (.type c a)
  | [.sameIndividual [a,b]] => .ok (.same a b)
  | [.differentIndividuals [a,b]] => .ok (.different a b)
  | [.objectPropertyAssertion r a b] => .ok (.role r a b)
  | [.negativeObjectPropertyAssertion r a b] => .ok (.negativeRole r a b)
  | _ => .error "query must contain exactly one supported typed axiom; subsumption requires ordinary named classes"

theorem decodeQuery_sound {O : Ontology} {q : GeneralNominalQuery}
    (h : decodeQuery O = .ok q) : O.axioms = [GeneralRules.queryAxiom q] := by
  unfold decodeQuery at h
  split at h <;> simp_all [GeneralRules.queryAxiom]
  all_goals rw [← h]

def parseQuery (text : String) : Except String GeneralNominalQuery :=
  match ContextCalculus.OWL.parse text with
  | .error e => .error e
  | .ok O => decodeQuery O

theorem parseQuery_sound {text : String} {q : GeneralNominalQuery}
    (h : parseQuery text = .ok q) :
    ∃ O, ContextCalculus.OWL.parse text = .ok O ∧ O.axioms = [GeneralRules.queryAxiom q] := by
  unfold parseQuery at h
  cases hp : ContextCalculus.OWL.parse text with
  | error e => simp [hp] at h
  | ok O =>
    simp only [hp] at h
    exact ⟨O,rfl,decodeQuery_sound h⟩

def prepare (source query : String) : Except String (OntologyR × GeneralNominalQuery) :=
  match ContextCalculus.OWL.parseR source with
  | .error e => .error e
  | .ok R => match parseQuery query with
    | .error e => .error e
    | .ok q => .ok (R,q)

theorem prepare_sound {source query : String} {R : OntologyR} {q : GeneralNominalQuery}
    (h : prepare source query = .ok (R,q)) :
    ContextCalculus.OWL.parseR source = .ok R ∧ parseQuery query = .ok q := by
  unfold prepare at h
  cases hs : ContextCalculus.OWL.parseR source with
  | error e => simp [hs] at h
  | ok R' =>
    cases hq : parseQuery query with
    | error e => simp [hs,hq] at h
    | ok q' =>
      have hp : (R',q') = (R,q) := by simpa [hs,hq] using h
      cases hp
      exact ⟨rfl,rfl⟩

def checkClaim (source query : String) (R : OntologyR) (q : GeneralNominalQuery)
    (p : Claim) (hint : Option RawHint) : Option Bool :=
  if p.source == source && p.query == query then
    (GeneralRules.typedQuery R q hint).map (p.answer == ·)
  else some false

theorem checkClaim_true_iff (source query : String) (R : OntologyR) (q : GeneralNominalQuery)
    (p : Claim) (hint : Option RawHint) :
    checkClaim source query R q p hint = some true ↔
      p.source = source ∧ p.query = query ∧ GeneralRules.typedQuery R q hint = some p.answer := by
  by_cases hs : p.source = source <;> by_cases hq : p.query = query <;>
    simp [checkClaim, hs, hq, Option.map_eq_some_iff]

def checkPublication (source query : String) (p : Claim) (hint : Option RawHint := none) : Except String Bool :=
  match prepare source query with
  | .error e => .error e
  | .ok (R,q) => match checkClaim source query R q p hint with
    | some b => .ok b
    | none => .error "source or typed query is outside the admitted rules/key/role/datatype fragment"

/-- Acceptance binds the original source, the original query text, their
actual parsed meanings and the exact claimed answer, in both polarities. -/
theorem checkPublication_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {p : Claim} {hint : Option RawHint}
    (h : checkPublication source query p hint = .ok true) :
    p.source = source ∧ p.query = query ∧
      ∃ R q, ContextCalculus.OWL.parseR source = .ok R ∧ parseQuery query = .ok q ∧
        (p.answer = true ↔ GeneralRules.typedEntails (owl2MapP pat) bi R q) := by
  unfold checkPublication at h
  cases hp : prepare source query with
  | error e => simp [hp] at h
  | ok x =>
    obtain ⟨R,q⟩ := x
    cases hc : checkClaim source query R q p hint with
    | none => simp [hp,hc] at h
    | some b =>
      have hb : b = true := by simpa [hp,hc] using h
      subst b
      obtain ⟨hs,hq,hv⟩ := (checkClaim_true_iff source query R q p hint).1 hc
      obtain ⟨hR,hQ⟩ := prepare_sound hp
      exact ⟨hs,hq,R,q,hR,hQ,GeneralRules.typedQuery_sound pat bi hv⟩

/-- A correctly bound answer is accepted exactly when the parsed source and
query are admitted and the claimed Boolean has its original-source meaning. -/
theorem checkPublication_complete (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {p : Claim} {R : OntologyR} {q : GeneralNominalQuery}
    (hint : Option RawHint)
    (hp : prepare source query = .ok (R,q))
    (hs : p.source = source) (hq : p.query = query)
    (ha : GeneralRules.typedQueryAdmittedB R q = true)
    (he : p.answer = true ↔ GeneralRules.typedEntails (owl2MapP pat) bi R q) :
    checkPublication source query p hint = .ok true := by
  have hv := (GeneralRules.typedQuery_result_iff pat bi R q hint p.answer).2 ⟨ha,he⟩
  have hc := (checkClaim_true_iff source query R q p hint).2 ⟨hs,hq,hv⟩
  simp [checkPublication,hp,hc]

/-- The query document itself parses to exactly the asserted source axiom;
there is no separate unverified query label or semantic reinterpretation. -/
theorem checkPublication_parsed_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {p : Claim} {hint : Option RawHint}
    (h : checkPublication source query p hint = .ok true) :
    p.source = source ∧ p.query = query ∧
      ∃ R Q q, ContextCalculus.OWL.parseR source = .ok R ∧ ContextCalculus.OWL.parse query = .ok Q ∧
        Q.axioms = [GeneralRules.queryAxiom q] ∧
        (p.answer = true ↔ EntailsAtR (owl2MapP pat) bi R (GeneralRules.queryAxiom q)) := by
  obtain ⟨hs,hq,R,q,hR,hQ,hv⟩ := checkPublication_sound pat bi h
  obtain ⟨Q,hparse,hax⟩ := parseQuery_sound hQ
  exact ⟨hs,hq,R,Q,q,hR,hparse,hax,hv⟩

end ContextCalculus.OWLFrontend.GeneralQueryPublication
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.prepare_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.checkClaim_true_iff
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.checkPublication_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.checkPublication_complete

#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.decodeQuery_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.parseQuery_sound
#print axioms ContextCalculus.OWLFrontend.GeneralQueryPublication.checkPublication_parsed_sound
