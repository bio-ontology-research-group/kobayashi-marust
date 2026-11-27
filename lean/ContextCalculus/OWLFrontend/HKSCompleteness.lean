import ContextCalculus.OWLFrontend.StrongGeneralReference
import ContextCalculus.SROIQ.HKSRegularity

/-!
# Completeness of the general OWL procedure on SROIQ-regular role hierarchies

The role admission of the complete route is the SROIQ regularity condition of
Horrocks, Kutz and Sattler (KR 2006, Definition 2, with equivalent roles
identified as in its footnote 2), stated by `SROIQ.HKSRegularity.HKSRegular`
on the translated role axioms. Under this admission, together with the standard
simple-role restriction on number restrictions and the supported datatype
facets, the general nominal procedure with automatically compiled role
automata **always returns an answer, and the answer is exactly OWL 2
consistency** under the OWL 2 datatype map (for every reading of
`xsd:pattern`). No fuel, state list, hint, finite-model or C2a premise is used.

Hierarchies admitted only by the printed OWL 2 property-order bullets but not by
this condition are outside the guarantee; `HKSRegularity.nonregular_not_hks`
shows that the nonregular six-role example is among them.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

/-- Checks of the SROIQ-regular route on the translated ontology: HKS role
regularity, simple counting roles, and supported datatype atoms. -/
def HKSChecks (O : OWL.Ontology) : Prop :=
  ∀ T, translateSHOIQD (roleOff O) [] = some T →
    ∃ E, roleCls T O = some E ∧
      SROIQ.HKSRegularity.HKSRegular (objC T (nomNames (roleOff O) []) E) ∧
      SROIQ.Ranked.countingSimpleB (objC T (nomNames (roleOff O) []) E) = true ∧
      ∀ p, drSupported (spec T.tab p) = true

/-- The admitted input domain of the completeness theorem. -/
def HKSAdmitted (O : Ontology) : Prop :=
  (strongNominalPrep O).isSROIQDKB = true ∧ HKSChecks (strongNominalPrep O)

theorem strongChecks_of_hks {O : Ontology} (h : HKSChecks O) : StrongNominalChecks O := by
  intro T hT
  obtain ⟨E, hE, hreg, hcount, hdata⟩ := h T hT
  refine ⟨E, hE, ?_⟩
  simp only [sroiqStrongOK, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨SROIQ.HKSRegularity.admittedB_of_hks hreg, hcount⟩, fun p _ => hdata p⟩

theorem strongAdmitted_of_hks {O : Ontology} (h : HKSAdmitted O) : StrongNominalAdmitted O :=
  ⟨h.1, strongChecks_of_hks h.2⟩

/-- **Completeness and termination.** On every SROIQ-regular input with simple
counting roles and supported datatypes, the procedure returns an answer, for
every hint. -/
theorem owlStrongNominalConsistent_total_of_hks {O : Ontology} (h : HKSAdmitted O)
    (hint : Option RawHint) : (owlStrongNominalConsistent O hint).isSome = true :=
  (owlStrongNominalConsistent_isSome_iff O hint).2 (strongAdmitted_of_hks h)

/-- **Decision.** On the same domain, the returned answer is exactly OWL 2
consistency under the OWL 2 datatype map, for every reading of `xsd:pattern`. -/
theorem owlStrongNominalConsistent_decides_of_hks (pat : String → String → Prop)
    {O : Ontology} (h : HKSAdmitted O) (hint : Option RawHint) :
    ∃ v, owlStrongNominalConsistent O hint = some v ∧ (v = true ↔ ConsistentAt (owl2MapP pat) O) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (owlStrongNominalConsistent_total_of_hks h hint)
  exact ⟨v, hv, owlStrongNominalConsistent_sound pat hv⟩

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.strongChecks_of_hks
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalConsistent_total_of_hks
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalConsistent_decides_of_hks
