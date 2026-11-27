import ContextCalculus.SRIQN.Procedure
import ContextCalculus.SRIQN.ModelGuidedReindex
import ContextCalculus.SRIQN.GeneralBoundCheck
import ContextCalculus.SRIQN.GeneralStreaming

/-!
# Exhaustive search and certificate completeness for general nominals

This separate procedure reuses the existing record elimination, candidate
enumeration, and core checks with the proved general nominal core bound.
The existing C2a procedure and its smaller bound remain unchanged.

Exactness is for normalized ALCHOIQ ontologies. It is not a theorem about
OWL parsing or the production reasoner's default routing. The search is
finite and computable, but its worst-case bound is intentionally large.
-/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Closed StarOK flipL)
open ContextCalculus.SRIQ.Proc (listsUpTo mem_listsUpTo mkLab mkLab_symm mkLab_half)

variable {n m : Nat}

/-- Existing core/type checks, with an explicit maximum core cardinality. -/
def SearchPropUpTo (bound : Nat) (B : SRIQ.Ontology (Fin n) (Fin m))
    (N : List (Fin n)) : Prop :=
  ∃ j ∈ List.range bound,
    ∃ ty ∈ funsL ((allTypesN n).filter fun t => decide (Closed B t)) (j + 1),
      tyCheck B N ty = true

instance (bound : Nat) (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n)) :
    Decidable (SearchPropUpTo bound B N) := by
  unfold SearchPropUpTo
  infer_instance

def searchUpTo (bound : Nat) (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n)) : Bool :=
  decide (SearchPropUpTo bound B N)

/-- Exactness is parameterized by the actual semantic model-to-core bound;
the general instance below discharges it with the completed construction. -/
theorem searchUpTo_iff_of {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O) (bound : Nat)
    (hcomp : ConsistentN O → ∃ k, 0 < k ∧ k ≤ bound ∧
      Nonempty (RealisationN (basePart O) (noms O) (Fin k))) :
    searchUpTo bound (basePart O) (noms O) = true ↔ ConsistentN O := by
  unfold searchUpTo
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, _, ty, _, hchk⟩
    simp only [tyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnom, half, hd, hs⟩ := hchk
    have hc : coreOKN (noms O) ty (mkLab half) := ⟨mkLab_symm hd, hnom⟩
    haveI : Nonempty (Fin (j + 1)) := ⟨0⟩
    refine realisation_sound hA (realOfCoreN hc fun b => ?_)
    obtain ⟨C, hCm, hok⟩ := hs b
    refine ⟨C, hok, fun e he => (good_iff_mem_aliveN _).2 ?_⟩
    exact (mem_candsA.1 ((mem_listsUpTo _ _).1 hCm |>.2 e he)).1
  · intro hc
    obtain ⟨k, hk, hle, ⟨r⟩⟩ := hcomp hc
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨j, List.mem_range.2 (by omega), r.ty, mem_funsL _ fun b => List.mem_filter.2
      ⟨mem_allTypesN _, decide_eq_true (r.kids b).choose_spec.1.closed⟩, ?_⟩
    simp only [tyCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨r.nom, fun p => r.lab p.1.1 p.1.2, ?_, ?_⟩
    · intro b
      rw [mkLab_half r.symm]
      exact r.symm b b
    · intro b
      rw [mkLab_half r.symm]
      exact supBlkN_of_real r b

/-- One core size, streaming assignments instead of constructing all
functions on the core. Individual concept types reuse the legacy list. -/
def coreSizeCheck (O : Ontology (Fin n) (Fin m)) (j : Nat) : Bool :=
  funsAny ((allTypesN n).filter fun t => decide (Closed (basePart O) t)) (j + 1)
    (tyCheck (basePart O) (noms O))

/-- Core sizes are streamed and the geometric upper-bound comparison is
capped by the candidate size. The full bound appears only in an erased
termination proof; no list of all possible core sizes is constructed. -/
def searchGeneralN (O : Ontology (Fin n) (Fin m)) : Bool :=
  streamSearch (fun j => coreBoundAtLeast O (j + 1)) (coreSizeCheck O)
    ⟨nominalCoreBound O, fun j => by rw [coreBoundAtLeast_iff]; omega⟩ 0

theorem searchGeneralN_spec (O : Ontology (Fin n) (Fin m)) :
    searchGeneralN O = true ↔ SearchPropUpTo (nominalCoreBound O) (basePart O) (noms O) := by
  rw [searchGeneralN, streamSearch_iff]
  simp only [Nat.zero_le, true_and, coreBoundAtLeast_iff, coreSizeCheck,
    funsAny_eq, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, ty, ht, hc⟩
    exact ⟨j, List.mem_range.2 (by omega), ty, ht, hc⟩
  · rintro ⟨j, hj, ty, ht, hc⟩
    exact ⟨j, by have := List.mem_range.1 hj; omega, ty, ht, hc⟩

/-- General nominal exhaustive search is exact on normalized ALCHOIQ. -/
theorem searchGeneralN_iff {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O) :
    searchGeneralN O = true ↔ ConsistentN O := by
  rw [searchGeneralN_spec]
  simpa only [searchUpTo, decide_eq_true_eq] using
    searchUpTo_iff_of hA (nominalCoreBound O) general_nominal_complete

def consistentGeneralN (O : Ontology (Fin n) (Fin m)) (hint : Option (HintN n m)) : Bool :=
  hint.any (checkRealisationN (basePart O) (noms O)) || searchGeneralN O

theorem consistentGeneralN_iff {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O)
    (hint : Option (HintN n m)) : consistentGeneralN O hint = true ↔ ConsistentN O := by
  unfold consistentGeneralN
  rw [Bool.or_eq_true, searchGeneralN_iff hA]
  constructor
  · rintro (h | h)
    · cases hint with
      | none => simp at h
      | some h' => exact checkRealisationN_sound hA h' (by simpa using h)
    · exact h
  · exact Or.inr

/-- Every semantic nominal model has a bounded certificate accepted by
the existing mandatory hint checker, including non-C2a models. -/
theorem cert_complete_general {O : Ontology (Fin n) (Fin m)} (hc : ConsistentN O) :
    ∃ h : HintN n m, 0 < h.k ∧ h.k ≤ nominalCoreBound O ∧
      CertOK (basePart O) (noms O) h ∧ checkRealisationN (basePart O) (noms O) h = true := by
  obtain ⟨k, hk, hb, ⟨r⟩⟩ := general_nominal_complete hc
  obtain ⟨h, heq, hcert, hcheck⟩ := cert_complete hk r
  exact ⟨h, heq.symm ▸ hk, heq.symm ▸ hb, hcert, hcheck⟩

/-- The old C2a Boolean is exactly the old small-bound specialization. -/
theorem searchUpTo_c2a (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n)) :
    searchUpTo (max 1 N.toFinset.card) B N = searchN B N := rfl

end ContextCalculus.SRIQN.Proc

#print axioms ContextCalculus.SRIQN.Proc.searchGeneralN_iff
#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralN_iff
#print axioms ContextCalculus.SRIQN.Proc.cert_complete_general
#print axioms ContextCalculus.SRIQN.Proc.searchUpTo_c2a
