import ContextCalculus.ELRoleMarkers

/-!
# Default frontend passes on the EL route that change the clause set

`top_role.rs::elide_vacuous_inclusions` removes every `R ⊑ U` and
`R1 ∘ R2 ⊑ U` for the builtin `U = owl:topObjectProperty`, but only when `U`
occurs nowhere else (`TopRoleScan::eliminable`). KM clausifies `U` as an
ordinary role, so at the normal-form level the pass deletes the inclusions
into a role that no other axiom mentions. `elideWriteOnly_entailsSub_iff`:
this preserves every subsumption and the consistency verdict (read `U` as the
full relation; under OWL semantics the inclusions are tautologies anyway).

The other default passes are listed in `docs/EL-ALGORITHM-PROOF.md`,
section 2.12, with the reason each is covered elsewhere or cannot change an
EL answer.
-/

namespace ContextCalculus.ELFrontendPasses

open ContextCalculus.ELCompletion ContextCalculus.ELRoleMarkers

variable {Con Rol : Type} [DecidableEq Rol]

/-- Every role an axiom mentions. -/
def rolesOf : Clause Con Rol → List Rol
  | .nf3 _ r _ => [r]
  | .nf4 r _ _ => [r]
  | .nf6 r s => [r, s]
  | .nf7 r s t => [r, s, t]
  | .reflexive r => [r]
  | _ => []

/-- An inclusion into `U` (the axioms `elide_vacuous_inclusions` removes). -/
def intoRole (U : Rol) : Clause Con Rol → Bool
  | .nf6 _ s => s = U
  | .nf7 _ _ t => t = U
  | _ => false

/-- `U` occurs only as the super-role of inclusions and chains. -/
def WriteOnly (O : Ontology Con Rol) (U : Rol) : Prop :=
  ∀ cl ∈ O, U ∈ rolesOf cl → intoRole U cl = true

variable {D : Type} {top bot : Con}

/-- Read `U` as the full relation. -/
def fullRole (U : Rol) (I : Interp D Con Rol top bot) : Interp D Con Rol top bot where
  concept := I.concept
  role r x y := r = U ∨ I.role r x y
  top_true := I.top_true
  bottom_false := I.bottom_false

theorem elide_models {O : Ontology Con Rol} {U : Rol} (hU : WriteOnly O U)
    {I : Interp D Con Rol top bot} (hI : models I (O.filter fun cl => !intoRole U cl)) :
    models (fullRole U I) O := by
  intro cl hcl
  by_cases hin : intoRole U cl = true
  · cases cl <;> simp_all [intoRole, satClause, fullRole]
  · have hkept : cl ∈ O.filter (fun cl => !intoRole U cl) := List.mem_filter.mpr ⟨hcl, by simpa using hin⟩
    have hsat := hI cl hkept
    have hno : ∀ r ∈ rolesOf cl, r ≠ U := fun r hr h => hin (hU cl hcl (h ▸ hr))
    cases cl with
    | nf1 a b => exact hsat
    | nf2 a b c => exact hsat
    | nf5 a => exact hsat
    | nf3 a r b =>
        intro x hx
        obtain ⟨y, hy, hb⟩ := hsat x hx
        exact ⟨y, Or.inr hy, hb⟩
    | nf4 r c d =>
        rintro x ⟨y, hy | hy, hc⟩
        · exact absurd hy (hno r (by simp [rolesOf]))
        · exact hsat x ⟨y, hy, hc⟩
    | nf6 r s =>
        rintro x y (h | h)
        · exact absurd h (hno r (by simp [rolesOf]))
        · exact Or.inr (hsat x y h)
    | nf7 r s t =>
        rintro x y z (h1 | h1) (h2 | h2)
        · exact absurd h1 (hno r (by simp [rolesOf]))
        · exact absurd h1 (hno r (by simp [rolesOf]))
        · exact absurd h2 (hno s (by simp [rolesOf]))
        · exact Or.inr (hsat x y z h1 h2)
    | reflexive r =>
        intro x
        exact Or.inr (hsat x)

/-- **Top-role elision preserves the classification**: deleting every
inclusion into a role that occurs nowhere else changes no subsumption. -/
theorem elideWriteOnly_entailsSub_iff {O : Ontology Con Rol} {U : Rol} (hU : WriteOnly O U)
    (a b : Con) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot) (O.filter fun cl => !intoRole U cl) a b := by
  constructor
  · intro h D I hI x hx
    exact h (fullRole U I) (elide_models hU hI) x hx
  · intro h D I hI x hx
    exact h I (fun cl hcl => hI cl (List.mem_filter.mp hcl).1) x hx

theorem elideWriteOnly_unsat_iff {O : Ontology Con Rol} {U : Rol} (hU : WriteOnly O U) :
    Unsatisfiable (top := top) (bottom := bot) O ↔
      Unsatisfiable (top := top) (bottom := bot) (O.filter fun cl => !intoRole U cl) := by
  constructor
  · intro h D _ I hI
    exact h (fullRole U I) (elide_models hU hI)
  · intro h D _ I hI
    exact h I (fun cl hcl => hI cl (List.mem_filter.mp hcl).1)

#print axioms elideWriteOnly_entailsSub_iff
#print axioms elideWriteOnly_unsat_iff

end ContextCalculus.ELFrontendPasses
