import ContextCalculus.OWLFrontend.StrongGeneralFallback
import ContextCalculus.OWLFrontend.FiniteCoverPublication
import ContextCalculus.OWLFrontend.ReadoutAt

/-! Whole-classification checking against the original typed OWL source.
Every candidate bit, including absent inclusions, is checked. Declined
source/query decisions propagate as `none`, never as a negative answer.
The schema is shared with the finite-cover publication checker. -/
namespace ContextCalculus.OWLFrontend.GeneralPublication
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open FiniteCover (Publication PublicationRow signatureB signatureB_exact)

/-- The frozen pre-ranked selection, retained to state answer preservation. -/
def legacyConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  if generalNominalAdmittedB O then owlGeneralNominalConsistent O hint
  else owlGeneralSelfConsistent O hint

theorem legacyConsistent_eq : legacyConsistent = RankedGeneral.legacy := by
  funext O hint
  cases h : owlGeneralNominalConsistent O hint with
  | none =>
    have hn : generalNominalAdmittedB O ≠ true := by
      intro hn
      have hs := (owlGeneralNominalConsistent_isSome_iff O hint).2
        ((generalNominalAdmittedB_iff O).1 hn)
      simp [h] at hs
    simp [legacyConsistent, RankedGeneral.legacy, RankedGeneral.first, h, hn]
  | some v =>
    have hn : generalNominalAdmittedB O = true :=
      (generalNominalAdmittedB_iff O).2
        ((owlGeneralNominalConsistent_isSome_iff O hint).1 (by simp [h]))
    simp [legacyConsistent, RankedGeneral.legacy, RankedGeneral.first, h, hn]

/-- Preserve the legacy/ranked union before automatic strong-order compilation.
An unsupported role language remains a refusal, not a negative answer. -/
def consistent := StrongGeneral.consistent

theorem consistent_sound : ConsSound consistent := StrongGeneral.consistent_sound

/-- Every previously returned Boolean is unchanged, including `false`. -/
theorem consistent_preserves_legacy {O : Ontology} {hint : Option RawHint} {v : Bool}
    (h : legacyConsistent O hint = some v) : consistent O hint = some v := by
  rw [legacyConsistent_eq] at h
  exact StrongGeneral.consistent_preserves_ranked (RankedGeneral.consistent_preserves_legacy h)

/-- Producer hints may accelerate positive consistency checks but cannot
change their meaning. Each query has its own hint slot. -/
structure Hints where
  consistency : Option RawHint := none
  unsatisfiable : IRI → Option RawHint := fun _ => none
  inclusion : IRI → IRI → Option RawHint := fun _ _ => none

def unsatAxs (O : Ontology) (a : IRI) : List Axiom :=
  [.classAssertion (.cls a) (.named (freshInd O))]

def unsatisfiable (O : Ontology) (a : IRI) (hint : Option RawHint) : Option Bool :=
  rowG consistent O (unsatAxs O a) hint

theorem unsatisfiable_sound (pat : String → String → Prop)
    {O : Ontology} {a : IRI} {hint : Option RawHint} {v : Bool}
    (h : unsatisfiable O a hint = some v) :
    v = true ↔ UnsatisfiableAt (owl2MapP pat) O a := by
  obtain ⟨hO,hL,hv⟩ := rowG_of consistent_sound pat h
  rw [hv, consistentAt_iff_not, not_not]
  constructor
  · intro hi D _ I hI x hx
    have hU := (model_upd_noKey hO (freshInd_not_mem O) x).2 hI
    apply hi D (updI I (freshInd O) x) ((model_addAxs_noKey hO hL _).2 ⟨hU, ?_⟩)
    simpa [unsatAxs, Interp.sat, Interp.ext, updI, Function.update_self] using hx
  · intro he D _ I hI
    obtain ⟨hI, hs⟩ := (model_addAxs_noKey hO hL I).1 hI
    exact he D I hI _ (by simpa [unsatAxs, Interp.sat, Interp.ext] using hs)

def inclusion (O : Ontology) (a b : IRI) (hint : Option RawHint) : Option Bool :=
  rowGSub consistent O a b hint

theorem inclusion_sound (pat : String → String → Prop)
    {O : Ontology} {a b : IRI} {hint : Option RawHint} {v : Bool}
    (h : inclusion O a b hint = some v) :
    v = true ↔ EntailsSubAt (owl2MapP pat) O a b :=
  rowGSub_sound consistent_sound pat h

/-- Evaluate all required checks, propagating a refusal even when another
check returned false. There is no search cap or candidate-controlled skip. -/
def allChecks {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: xs => do
      let x ← f a
      let y ← allChecks f xs
      pure (x && y)

theorem allChecks_true_iff {α : Type} (f : α → Option Bool) (xs : List α) :
    allChecks f xs = some true ↔ ∀ a ∈ xs, f a = some true := by
  induction xs with
  | nil => simp [allChecks]
  | cons a xs ih =>
    cases ha : f a <;> cases ht : allChecks f xs <;>
      simp_all [allChecks, Bool.and_eq_true]

theorem allChecks_isSome {α : Type} (f : α → Option Bool) (xs : List α) :
    (allChecks f xs).isSome = true ↔ ∀ a ∈ xs, (f a).isSome = true := by
  induction xs with
  | nil => simp [allChecks]
  | cons a xs ih =>
    cases ha : f a <;> cases ht : allChecks f xs <;> simp_all [allChecks]

theorem allChecks_exact {α : Type} (f : α → Option Bool) (xs : List α)
    (P : α → Prop) (hf : ∀ a ∈ xs, ∀ v, f a = some v → (v = true ↔ P a))
    {v : Bool} (h : allChecks f xs = some v) :
    v = true ↔ ∀ a ∈ xs, P a := by
  have hall := (allChecks_isSome f xs).1 (by simp [h])
  rw [← Option.some.injEq, ← h, allChecks_true_iff]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro ha
  cases he : f a with
  | none => have hh := hall a ha; simp [he] at hh
  | some w => simpa only [he, Option.some.injEq] using hf a ha w he

def RowExactAt (DM : DatatypeMap) (O : Ontology) (row : PublicationRow) : Prop :=
  match row.supers with
  | none => UnsatisfiableAt DM O row.iri
  | some supers =>
      ¬ UnsatisfiableAt DM O row.iri ∧
      (∀ b ∈ supers, b ∈ O.classNames ∧ b ≠ row.iri) ∧
      ∀ b ∈ O.classNames, b = row.iri ∨ (b ∈ supers ↔ EntailsSubAt DM O row.iri b)

def rowCheck (O : Ontology) (hints : Hints) (row : PublicationRow) : Option Bool := do
  let u ← unsatisfiable O row.iri (hints.unsatisfiable row.iri)
  match row.supers with
  | none => pure u
  | some supers =>
      let pairs ← allChecks (fun b => if b == row.iri then some true else
        (inclusion O row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)) O.classNames
      pure (!u && (supers.all (fun b => O.classNames.contains b && !(b == row.iri)) && pairs))

private theorem bool_eq_truth (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

private theorem bool_not_truth (a : Bool) : (!a) = true ↔ ¬ a = true := by
  cases a <;> decide

private theorem pair_exact (pat : String → String → Prop) (O : Ontology)
    (hints : Hints) (row : PublicationRow) (supers : List IRI) (b : IRI)
    {v : Bool}
    (h : (if b == row.iri then some true else
      (inclusion O row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)) = some v) :
    v = true ↔ b = row.iri ∨ (b ∈ supers ↔ EntailsSubAt (owl2MapP pat) O row.iri b) := by
  by_cases he : b = row.iri
  · simp [he] at h ⊢
    exact h
  · simp only [beq_iff_eq, he, ↓reduceIte] at h
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.1 h
    rw [bool_eq_truth, inclusion_sound pat hw]
    simp [he]

theorem rowCheck_exact (pat : String → String → Prop)
    {O : Ontology} {hints : Hints} {row : PublicationRow} {v : Bool}
    (h : rowCheck O hints row = some v) :
    v = true ↔ RowExactAt (owl2MapP pat) O row := by
  unfold rowCheck at h
  cases hu : unsatisfiable O row.iri (hints.unsatisfiable row.iri) with
  | none => simp [hu] at h
  | some u =>
    have hs := unsatisfiable_sound pat hu
    cases hr : row.supers with
    | none =>
      have huv : u = v := by simpa [hu, hr] using h
      simpa [RowExactAt, hr, ← huv] using hs
    | some supers =>
      simp only [hu, hr] at h
      let f := fun b => if b == row.iri then some true else
        (inclusion O row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)
      change (allChecks f O.classNames).bind (fun pairs =>
        some (!u && (supers.all (fun b => O.classNames.contains b && !(b == row.iri)) && pairs))) = some v at h
      cases hp : allChecks f O.classNames with
      | none => rw [hp] at h; contradiction
      | some pairs =>
        rw [hp] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        rw [← h]
        simp only [Bool.and_eq_true, bool_not_truth, hs, RowExactAt, hr, List.all_eq_true]
        have hall := (allChecks_isSome f O.classNames).1 (by simp [hp])
        have he : pairs = true ↔ ∀ b ∈ O.classNames,
            b = row.iri ∨ (b ∈ supers ↔ EntailsSubAt (owl2MapP pat) O row.iri b) := by
          rw [← Option.some.injEq, ← hp, allChecks_true_iff]
          apply forall_congr'
          intro b
          apply imp_congr_right
          intro hb
          cases hf : f b with
          | none => have hh := hall b hb; simp [hf] at hh
          | some w => simpa only [hf, Option.some.injEq] using pair_exact pat O hints row supers b hf
        rw [he]
        simp

def checkPublication (O : Ontology) (p : Publication) (hints : Hints := {}) : Option Bool := do
  let c ← consistent O hints.consistency
  let rows ← allChecks (rowCheck O hints) p.rows
  pure (signatureB O p && ((p.consistent == c) && rows))

/-- The exact meaning of a complete classification candidate at one datatype
map. Unsatisfiable rows implicitly entail every inclusion, by emptiness. -/
def PublicationExactAt (DM : DatatypeMap) (O : Ontology) (p : Publication) : Prop :=
  signatureB O p = true ∧
    (p.consistent = true ↔ ConsistentAt DM O) ∧ ∀ row ∈ p.rows, RowExactAt DM O row

theorem checkPublication_exact (pat : String → String → Prop)
    {O : Ontology} {p : Publication} {hints : Hints} {v : Bool}
    (h : checkPublication O p hints = some v) :
    v = true ↔ PublicationExactAt (owl2MapP pat) O p := by
  unfold checkPublication at h
  cases hc : consistent O hints.consistency with
  | none => simp [hc] at h
  | some c =>
    cases hr : allChecks (rowCheck O hints) p.rows with
    | none => simp [hc, hr] at h
    | some rows =>
      have hv : (signatureB O p && ((p.consistent == c) && rows)) = v := by
        simpa [hc, hr] using h
      have he := allChecks_exact (rowCheck O hints) p.rows
        (RowExactAt (owl2MapP pat) O) (fun row _ w hw => rowCheck_exact pat hw) hr
      rw [← hv]
      simp only [PublicationExactAt, Bool.and_eq_true, bool_eq_truth,
        consistent_sound pat O hints.consistency c hc, he]

theorem checkPublication_sound (pat : String → String → Prop)
    {O : Ontology} {p : Publication} {hints : Hints}
    (h : checkPublication O p hints = some true) :
    (∀ a, a ∈ p.names ↔ a ∈ O.classNames) ∧ p.names.Nodup ∧
    (p.consistent = true ↔ ConsistentAt (owl2MapP pat) O) ∧
    ∀ row ∈ p.rows, RowExactAt (owl2MapP pat) O row := by
  obtain ⟨hs, hc, hr⟩ := (checkPublication_exact pat h).1 rfl
  obtain ⟨hsub, hsup, hn⟩ := (signatureB_exact O p).1 hs
  exact ⟨fun a => ⟨hsub a, hsup a⟩, hn, hc, hr⟩

theorem checked_inclusion_iff (pat : String → String → Prop)
    {O : Ontology} {p : Publication} {hints : Hints}
    (h : checkPublication O p hints = some true) {row : PublicationRow} (hr : row ∈ p.rows)
    {supers : List IRI} (hs : row.supers = some supers) {b : IRI}
    (hb : b ∈ O.classNames) (hne : b ≠ row.iri) :
    b ∈ supers ↔ EntailsSubAt (owl2MapP pat) O row.iri b := by
  have he := (checkPublication_sound pat h).2.2.2 row hr
  simp only [RowExactAt, hs] at he
  exact (he.2.2 b hb).resolve_left hne

/-- Unsatisfiable rows also fix every inclusion bit, without querying
consequences of a known empty class individually. -/
theorem checked_unsatisfiable_inclusion (pat : String → String → Prop)
    {O : Ontology} {p : Publication} {hints : Hints}
    (h : checkPublication O p hints = some true) {row : PublicationRow} (hr : row ∈ p.rows)
    (hs : row.supers = none) (b : IRI) :
    EntailsSubAt (owl2MapP pat) O row.iri b := by
  have he := (checkPublication_sound pat h).2.2.2 row hr
  simp only [RowExactAt, hs] at he
  intro D _ I hI x hx
  exact False.elim (he D I hI x hx)


/-- Search-free source admission for the fixed ordinary/Self fallback. -/
def consistentAdmittedB (O : Ontology) : Bool := StrongGeneral.admittedB O

theorem consistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (consistent O hint).isSome = true ↔ consistentAdmittedB O = true :=
  (StrongGeneral.consistent_isSome_iff O hint).trans (StrongGeneral.admittedB_iff O).symm

def extensionAdmittedB (O : Ontology) (L : List Axiom) : Bool :=
  (addAxs O L).noKey && consistentAdmittedB (addAxs O L)

theorem rowG_isSome_iff (O : Ontology) (L : List Axiom) (hint : Option RawHint) :
    (rowG consistent O L hint).isSome = true ↔ extensionAdmittedB O L = true := by
  unfold rowG extensionAdmittedB
  split_ifs with h
  · simp only [Option.isSome_map, consistent_isSome_iff, h, Bool.true_and]
  · simp [h]

def rowAdmittedB (O : Ontology) (row : PublicationRow) : Bool :=
  extensionAdmittedB O (unsatAxs O row.iri) && match row.supers with
    | none => true
    | some _ => O.classNames.all fun b => (b == row.iri) || extensionAdmittedB O (subAxs O row.iri b)

private theorem isSome_combine (x y : Option Bool) (f : Bool → Bool → Bool) :
    (do let a ← x; let b ← y; pure (f a b) : Option Bool).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

private theorem pair_isSome (O : Ontology) (hints : Hints)
    (row : PublicationRow) (supers : List IRI) (b : IRI) :
    (if b == row.iri then some true else
      (inclusion O row.iri b (hints.inclusion row.iri b)).map (supers.contains b == ·)).isSome = true ↔
    ((b == row.iri) || extensionAdmittedB O (subAxs O row.iri b)) = true := by
  by_cases he : b = row.iri
  · simp [he]
  · simp [he, inclusion, rowGSub, rowG_isSome_iff]

theorem rowCheck_isSome_iff (O : Ontology) (hints : Hints) (row : PublicationRow) :
    (rowCheck O hints row).isSome = true ↔ rowAdmittedB O row = true := by
  cases hr : row.supers with
  | none => simpa [rowCheck, hr, rowAdmittedB, unsatisfiable] using
      rowG_isSome_iff O (unsatAxs O row.iri) (hints.unsatisfiable row.iri)
  | some supers =>
    unfold rowCheck rowAdmittedB
    simp only [hr]
    rw [isSome_combine]
    simp only [Bool.and_eq_true, unsatisfiable, rowG_isSome_iff, allChecks_isSome,
      pair_isSome, List.all_eq_true]

def publicationAdmittedB (O : Ontology) (p : Publication) : Bool :=
  consistentAdmittedB O && p.rows.all (rowAdmittedB O)

/-- Exact candidate-query admission, evaluated without exhaustive search.
It deliberately does not depend on any hint. -/
theorem checkPublication_isSome_iff (O : Ontology) (p : Publication) (hints : Hints) :
    (checkPublication O p hints).isSome = true ↔ publicationAdmittedB O p = true := by
  unfold checkPublication publicationAdmittedB
  rw [isSome_combine]
  simp only [Bool.and_eq_true, consistent_isSome_iff, allChecks_isSome,
    rowCheck_isSome_iff, List.all_eq_true]

/-- Any exact candidate whose actual source and queries are admitted is
accepted, for every hint. No consistency oracle or solver correctness
assumption occurs in this statement. -/
theorem checkPublication_complete (pat : String → String → Prop)
    {O : Ontology} {p : Publication} (hints : Hints)
    (ha : publicationAdmittedB O p = true)
    (he : PublicationExactAt (owl2MapP pat) O p) :
    checkPublication O p hints = some true := by
  have hs := (checkPublication_isSome_iff O p hints).2 ha
  cases hc : checkPublication O p hints with
  | none => simp [hc] at hs
  | some v =>
    have hv := (checkPublication_exact pat hc).2 he
    simpa [hv] using hc


end ContextCalculus.OWLFrontend.GeneralPublication

#print axioms ContextCalculus.OWLFrontend.GeneralPublication.unsatisfiable_sound
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.rowCheck_exact
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checkPublication_exact
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checkPublication_sound
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checked_inclusion_iff
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checked_unsatisfiable_inclusion
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checkPublication_isSome_iff
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.checkPublication_complete

#print axioms ContextCalculus.OWLFrontend.GeneralPublication.legacyConsistent_eq
#print axioms ContextCalculus.OWLFrontend.GeneralPublication.consistent_preserves_legacy
