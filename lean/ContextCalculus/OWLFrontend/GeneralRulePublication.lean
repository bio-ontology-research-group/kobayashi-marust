import ContextCalculus.OWLFrontend.GeneralPublication
import ContextCalculus.OWLFrontend.GeneralRuleQueries

/-! Complete classification candidates for the original source with DL-safe
rules/object keys. The source vocabulary includes rule-only class names,
even when grounding over an empty named domain erases every rule instance. -/
namespace ContextCalculus.OWLFrontend.GeneralRulePublication
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open FiniteCover (Publication PublicationRow)
open GeneralPublication (allChecks allChecks_exact allChecks_isSome allChecks_true_iff)
abbrev Hints := GeneralPublication.Hints

/-- Only class expressions contribute class IRIs. Built-in constructors
contribute no names; an ordinary `.cls "owl:Nothing"` still contributes its IRI. -/
def atomClassNames : RAtom → List IRI
  | .cls c _ => c.names
  | _ => []

def classNames (R : OntologyR) : List IRI :=
  (R.onto.classNames ++ R.rules.flatMap (fun ρ => (ρ.body ++ ρ.head).flatMap atomClassNames)).eraseDups

def signatureB (R : OntologyR) (p : Publication) : Bool :=
  p.names.all (classNames R).contains &&
    ((classNames R).all p.names.contains && decide p.names.Nodup)

theorem signatureB_exact (R : OntologyR) (p : Publication) :
    signatureB R p = true ↔
      (∀ a ∈ p.names, a ∈ classNames R) ∧
      (∀ a ∈ classNames R, a ∈ p.names) ∧ p.names.Nodup := by
  simp [signatureB, List.all_eq_true]

def UnsatisfiableAtR (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR) (a : IRI) : Prop :=
  ∀ (D : Type) [Nonempty D] (I : Interp DM D), ModelR bi R I → ∀ x, ¬ I.cls a x

def EntailsSubAtR (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR) (a b : IRI) : Prop :=
  ∀ (D : Type) [Nonempty D] (I : Interp DM D), ModelR bi R I → ∀ x, I.cls a x → I.cls b x

theorem unsatisfiable_transport {DM : DatatypeMap} [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOntoK R = some O) (a : IRI) :
    UnsatisfiableAtR DM bi R a ↔ UnsatisfiableAt DM O a := by
  constructor
  · intro he D _ I hI
    exact he D I (modelR_of_rulesOntoK bi h I hI)
  · intro he D _ I hI
    obtain ⟨J,hJ,hc,_⟩ := model_extension_rulesOntoK bi h I hI
    simpa only [hc] using he D J hJ

/-- Ground only the original source, then use the proved fresh-witness
reduction on that encoding. Bottom is never represented as a free class IRI. -/
def unsatisfiable (R : OntologyR) (a : IRI) (hint : Option RawHint) : Option Bool :=
  (rulesOntoK R).bind fun O => GeneralPublication.unsatisfiable O a hint

theorem unsatisfiable_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {a : IRI} {hint : Option RawHint} {v : Bool}
    (h : unsatisfiable R a hint = some v) :
    v = true ↔ UnsatisfiableAtR (owl2MapP pat) bi R a := by
  obtain ⟨O,hO,hv⟩ := Option.bind_eq_some_iff.1 h
  rw [unsatisfiable_transport bi hO]
  exact GeneralPublication.unsatisfiable_sound pat hv

def inclusion (R : OntologyR) (a b : IRI) (hint : Option RawHint) : Option Bool :=
  GeneralRules.query R (.sub a b) hint

theorem inclusion_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {a b : IRI} {hint : Option RawHint} {v : Bool}
    (h : inclusion R a b hint = some v) :
    v = true ↔ EntailsSubAtR (owl2MapP pat) bi R a b := by
  simpa only [GeneralRules.Query.entails, EntailsSubCER, EntailsSubAtR, Interp.ext] using
    GeneralRules.query_sound pat bi h

private theorem bool_eq_truth (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide
private theorem bool_not_truth (a : Bool) : (!a) = true ↔ ¬ a = true := by
  cases a <;> decide

def RowExactAt (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR) (row : PublicationRow) : Prop :=
  match row.supers with
  | none => UnsatisfiableAtR DM bi R row.iri
  | some supers =>
      ¬ UnsatisfiableAtR DM bi R row.iri ∧
      (∀ b ∈ supers, b ∈ (classNames R) ∧ b ≠ row.iri) ∧
      ∀ b ∈ (classNames R), b = row.iri ∨ (b ∈ supers ↔ EntailsSubAtR DM bi R row.iri b)

def rowCheck (R : OntologyR) (hints : Hints) (row : PublicationRow) : Option Bool := do
  let u ← unsatisfiable R row.iri (hints.unsatisfiable row.iri)
  match row.supers with
  | none => pure u
  | some supers =>
      let pairs ← allChecks (fun b => if b == row.iri then some true else
        (inclusion R row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)) (classNames R)
      pure (!u && (supers.all (fun b => (classNames R).contains b && !(b == row.iri)) && pairs))

private theorem pair_exact (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat)) (R : OntologyR)
    (hints : Hints) (row : PublicationRow) (supers : List IRI) (b : IRI)
    {v : Bool}
    (h : (if b == row.iri then some true else
      (inclusion R row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)) = some v) :
    v = true ↔ b = row.iri ∨ (b ∈ supers ↔ EntailsSubAtR (owl2MapP pat) bi R row.iri b) := by
  by_cases he : b = row.iri
  · simp [he] at h ⊢
    exact h
  · simp only [beq_iff_eq, he, ↓reduceIte] at h
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.1 h
    rw [bool_eq_truth, inclusion_sound pat bi hw]
    simp [he]

theorem rowCheck_exact (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {hints : Hints} {row : PublicationRow} {v : Bool}
    (h : rowCheck R hints row = some v) :
    v = true ↔ RowExactAt (owl2MapP pat) bi R row := by
  unfold rowCheck at h
  cases hu : unsatisfiable R row.iri (hints.unsatisfiable row.iri) with
  | none => simp [hu] at h
  | some u =>
    have hs := unsatisfiable_sound pat bi hu
    cases hr : row.supers with
    | none =>
      have huv : u = v := by simpa [hu, hr] using h
      simpa [RowExactAt, hr, ← huv] using hs
    | some supers =>
      simp only [hu, hr] at h
      let f := fun b => if b == row.iri then some true else
        (inclusion R row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)
      change (allChecks f (classNames R)).bind (fun pairs =>
        some (!u && (supers.all (fun b => (classNames R).contains b && !(b == row.iri)) && pairs))) = some v at h
      cases hp : allChecks f (classNames R) with
      | none => rw [hp] at h; contradiction
      | some pairs =>
        rw [hp] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        rw [← h]
        simp only [Bool.and_eq_true, bool_not_truth, hs, RowExactAt, hr, List.all_eq_true]
        have hall := (allChecks_isSome f (classNames R)).1 (by simp [hp])
        have he : pairs = true ↔ ∀ b ∈ (classNames R),
            b = row.iri ∨ (b ∈ supers ↔ EntailsSubAtR (owl2MapP pat) bi R row.iri b) := by
          rw [← Option.some.injEq, ← hp, allChecks_true_iff]
          apply forall_congr'
          intro b
          apply imp_congr_right
          intro hb
          cases hf : f b with
          | none => have hh := hall b hb; simp [hf] at hh
          | some w => simpa only [hf, Option.some.injEq] using pair_exact pat bi R hints row supers b hf
        rw [he]
        simp

def checkPublication (R : OntologyR) (p : Publication) (hints : Hints := {}) : Option Bool := do
  let c ← GeneralRules.consistent R hints.consistency
  let rows ← allChecks (rowCheck R hints) p.rows
  pure (signatureB R p && ((p.consistent == c) && rows))

/-- The exact meaning of a complete classification candidate at one datatype
map. Unsatisfiable rows implicitly entail every inclusion, by emptiness. -/
def PublicationExactAt (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR) (p : Publication) : Prop :=
  signatureB R p = true ∧
    (p.consistent = true ↔ ConsistentAtR DM bi R) ∧ ∀ row ∈ p.rows, RowExactAt DM bi R row

theorem checkPublication_exact (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {p : Publication} {hints : Hints} {v : Bool}
    (h : checkPublication R p hints = some v) :
    v = true ↔ PublicationExactAt (owl2MapP pat) bi R p := by
  unfold checkPublication at h
  cases hc : GeneralRules.consistent R hints.consistency with
  | none => simp [hc] at h
  | some c =>
    cases hr : allChecks (rowCheck R hints) p.rows with
    | none => simp [hc, hr] at h
    | some rows =>
      have hv : (signatureB R p && ((p.consistent == c) && rows)) = v := by
        simpa [hc, hr] using h
      have he := allChecks_exact (rowCheck R hints) p.rows
        (RowExactAt (owl2MapP pat) bi R) (fun row _ w hw => rowCheck_exact pat bi hw) hr
      rw [← hv]
      simp only [PublicationExactAt, Bool.and_eq_true, bool_eq_truth,
        GeneralRules.consistent_sound pat bi hc, he]

theorem checkPublication_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {p : Publication} {hints : Hints}
    (h : checkPublication R p hints = some true) :
    (∀ a, a ∈ p.names ↔ a ∈ (classNames R)) ∧ p.names.Nodup ∧
    (p.consistent = true ↔ ConsistentAtR (owl2MapP pat) bi R) ∧
    ∀ row ∈ p.rows, RowExactAt (owl2MapP pat) bi R row := by
  obtain ⟨hs, hc, hr⟩ := (checkPublication_exact pat bi h).1 rfl
  obtain ⟨hsub, hsup, hn⟩ := (signatureB_exact R p).1 hs
  exact ⟨fun a => ⟨hsub a, hsup a⟩, hn, hc, hr⟩

theorem checked_inclusion_iff (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {p : Publication} {hints : Hints}
    (h : checkPublication R p hints = some true) {row : PublicationRow} (hr : row ∈ p.rows)
    {supers : List IRI} (hs : row.supers = some supers) {b : IRI}
    (hb : b ∈ (classNames R)) (hne : b ≠ row.iri) :
    b ∈ supers ↔ EntailsSubAtR (owl2MapP pat) bi R row.iri b := by
  have he := (checkPublication_sound pat bi h).2.2.2 row hr
  simp only [RowExactAt, hs] at he
  exact (he.2.2 b hb).resolve_left hne

/-- Unsatisfiable rows also fix every inclusion bit, without querying
consequences of a known empty class individually. -/
theorem checked_unsatisfiable_inclusion (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {p : Publication} {hints : Hints}
    (h : checkPublication R p hints = some true) {row : PublicationRow} (hr : row ∈ p.rows)
    (hs : row.supers = none) (b : IRI) :
    EntailsSubAtR (owl2MapP pat) bi R row.iri b := by
  have he := (checkPublication_sound pat bi h).2.2.2 row hr
  simp only [RowExactAt, hs] at he
  intro D _ I hI x hx
  exact False.elim (he D I hI x hx)



def unsatisfiableAdmittedB (R : OntologyR) (a : IRI) : Bool :=
  (rulesOntoK R).any fun O => GeneralPublication.extensionAdmittedB O (GeneralPublication.unsatAxs O a)

theorem unsatisfiable_isSome_iff (R : OntologyR) (a : IRI) (hint : Option RawHint) :
    (unsatisfiable R a hint).isSome = true ↔ unsatisfiableAdmittedB R a = true := by
  unfold unsatisfiable unsatisfiableAdmittedB
  cases h : rulesOntoK R with
  | none => simp [h]
  | some O =>
    simpa [h, GeneralPublication.unsatisfiable] using
      GeneralPublication.rowG_isSome_iff O (GeneralPublication.unsatAxs O a) hint

def rowAdmittedB (R : OntologyR) (row : PublicationRow) : Bool :=
  unsatisfiableAdmittedB R row.iri && match row.supers with
    | none => true
    | some _ => (classNames R).all fun b =>
        (b == row.iri) || GeneralRules.queryAdmittedB R (.sub row.iri b)

private theorem isSome_combine (x y : Option Bool) (f : Bool → Bool → Bool) :
    (do let a ← x; let b ← y; pure (f a b) : Option Bool).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

private theorem pair_isSome (R : OntologyR) (hints : Hints)
    (row : PublicationRow) (supers : List IRI) (b : IRI) :
    (if b == row.iri then some true else
      (inclusion R row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)).isSome = true ↔
    ((b == row.iri) || GeneralRules.queryAdmittedB R (.sub row.iri b)) = true := by
  by_cases he : b = row.iri
  · simp [he]
  · simp [he, inclusion, GeneralRules.query_isSome_iff]

theorem rowCheck_isSome_iff (R : OntologyR) (hints : Hints) (row : PublicationRow) :
    (rowCheck R hints row).isSome = true ↔ rowAdmittedB R row = true := by
  cases hr : row.supers with
  | none => simpa [rowCheck, hr, rowAdmittedB] using
      unsatisfiable_isSome_iff R row.iri (hints.unsatisfiable row.iri)
  | some supers =>
    unfold rowCheck rowAdmittedB
    simp only [hr]
    rw [isSome_combine]
    simp only [Bool.and_eq_true, unsatisfiable_isSome_iff, allChecks_isSome,
      pair_isSome, List.all_eq_true]

def publicationAdmittedB (R : OntologyR) (p : Publication) : Bool :=
  GeneralRules.admittedB R && p.rows.all (rowAdmittedB R)

theorem checkPublication_isSome_iff (R : OntologyR) (p : Publication) (hints : Hints) :
    (checkPublication R p hints).isSome = true ↔ publicationAdmittedB R p = true := by
  unfold checkPublication publicationAdmittedB
  rw [isSome_combine]
  simp only [Bool.and_eq_true, GeneralRules.consistent_isSome_iff, allChecks_isSome,
    rowCheck_isSome_iff, List.all_eq_true]

/-- Every exact candidate within the actual source/query admission boundary
is accepted, independently of hints. No query names enter source grounding. -/
theorem checkPublication_complete (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {p : Publication} (hints : Hints)
    (ha : publicationAdmittedB R p = true)
    (he : PublicationExactAt (owl2MapP pat) bi R p) :
    checkPublication R p hints = some true := by
  have hs := (checkPublication_isSome_iff R p hints).2 ha
  cases hc : checkPublication R p hints with
  | none => simp [hc] at hs
  | some v =>
    have hv := (checkPublication_exact pat bi hc).2 he
    simpa [hv] using hc


end ContextCalculus.OWLFrontend.GeneralRulePublication

#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.signatureB_exact
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.unsatisfiable_transport
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.unsatisfiable_sound
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.rowCheck_exact
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checkPublication_exact
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checkPublication_sound
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checked_inclusion_iff
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checked_unsatisfiable_inclusion
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checkPublication_isSome_iff
#print axioms ContextCalculus.OWLFrontend.GeneralRulePublication.checkPublication_complete
