import ContextCalculus.SRIQN.GeneralProcedure
import ContextCalculus.SRIQN.ModelGuidedLoopFree

/-!
# General nominal search with forbidden diagonal roles

Both enumerated cores and externally supplied hints check the selected
role exclusions on every core diagonal, including anonymous promoted
roots. The semantic theorem is loop-free consistency, not unrestricted
consistency. This is the additional bridge required by Self elimination.
-/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Closed flipL)
open ContextCalculus.SRIQ.Proc (mkLab mkLab_half mkLab_symm mem_listsUpTo nbrs_perm_nbrsL)

variable {n m : Nat}

def LabPropLoopFree (B : SRIQ.Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    {k : Nat} (G : Finset (NRec n m (k + 1))) (ty : Fin (k + 1) → Finset (Fin n)) : Prop :=
  ∃ half : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} → Finset (RoleT (Fin m)),
    (∀ b, mkLab half b b = flipL (mkLab half b b)) ∧
    (∀ b, ∀ R ∈ lam, R ∉ mkLab half b b) ∧ ∀ b, supBlkN B G ty (mkLab half) b

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
instance (B : SRIQ.Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    {k : Nat} (G : Finset (NRec n m (k + 1))) (ty : Fin (k + 1) → Finset (Fin n)) :
    Decidable (LabPropLoopFree B lam G ty) := by
  unfold LabPropLoopFree
  infer_instance

def tyCheckLoopFree (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (lam : List (RoleT (Fin m))) {k : Nat} (ty : Fin (k + 1) → Finset (Fin n)) : Bool :=
  decide (NomOK N ty) &&
    (let G := aliveN B N ty; decide (LabPropLoopFree B lam G ty))

def SearchPropLoopFree (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Prop :=
  ∃ j ∈ List.range (nominalCoreBound O),
    ∃ ty ∈ funsL ((allTypesN n).filter fun t => decide (Closed (basePart O) t)) (j + 1),
      tyCheckLoopFree (basePart O) (noms O) lam ty = true

def coreSizeLoopFree (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) (j : Nat) : Bool :=
  funsAny ((allTypesN n).filter fun t => decide (Closed (basePart O) t)) (j + 1)
    (tyCheckLoopFree (basePart O) (noms O) lam)

def searchLoopFreeGeneralN (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) : Bool :=
  streamSearch (fun j => coreBoundAtLeast O (j + 1)) (coreSizeLoopFree O lam)
    ⟨nominalCoreBound O, fun j => by rw [coreBoundAtLeast_iff]; omega⟩ 0

theorem searchLoopFreeGeneralN_spec (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m))) :
    searchLoopFreeGeneralN O lam = true ↔ SearchPropLoopFree O lam := by
  rw [searchLoopFreeGeneralN, streamSearch_iff]
  simp only [Nat.zero_le, true_and, coreBoundAtLeast_iff, coreSizeLoopFree,
    funsAny_eq, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, ty, ht, hc⟩
    exact ⟨j, List.mem_range.2 (by omega), ty, ht, hc⟩
  · rintro ⟨j, hj, ty, ht, hc⟩
    exact ⟨j, by have := List.mem_range.1 hj; omega, ty, ht, hc⟩

theorem searchLoopFreeGeneralN_iff {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O)
    (lam : List (RoleT (Fin m))) :
    searchLoopFreeGeneralN O lam = true ↔ LoopFreeConsistentN O lam := by
  rw [searchLoopFreeGeneralN_spec]
  constructor
  · rintro ⟨j, _, ty, _, hchk⟩
    simp only [tyCheckLoopFree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnom, half, hd, hfree, hs⟩ := hchk
    have hc : coreOKN (noms O) ty (mkLab half) := ⟨mkLab_symm hd, hnom⟩
    haveI : Nonempty (Fin (j + 1)) := ⟨0⟩
    let r := realOfCoreN hc fun b => by
      obtain ⟨C, hCm, hok⟩ := hs b
      refine ⟨C, hok, fun e he => (good_iff_mem_aliveN _).2 ?_⟩
      exact (mem_candsA.1 ((mem_listsUpTo _ _).1 hCm |>.2 e he)).1
    exact loopFree_consistent_of_realisation hA r hfree
  · intro hc
    obtain ⟨k, hk, hb, r, hfree⟩ := loopFree_nominal_complete hc
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨j, List.mem_range.2 (by omega), r.ty, mem_funsL _ fun b => List.mem_filter.2
      ⟨mem_allTypesN _, decide_eq_true (r.kids b).choose_spec.1.closed⟩, ?_⟩
    simp only [tyCheckLoopFree, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨r.nom, fun p => r.lab p.1.1 p.1.2, ?_, ?_, ?_⟩
    · intro b
      rw [mkLab_half r.symm]
      exact r.symm b b
    · intro b R hR
      rw [mkLab_half r.symm]
      exact hfree b R hR
    · intro b
      rw [mkLab_half r.symm]
      exact supBlkN_of_real r b

def hintDiagonalFree (lam : List (RoleT (Fin m))) (h : HintN n m) : Bool :=
  decide (∀ b, ∀ R ∈ lam, R ∉ h.lab b b)

def checkLoopFreeHint (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (h : HintN n m) : Bool :=
  hintDiagonalFree lam h && checkRealisationN (basePart O) (noms O) h

theorem checkLoopFreeHint_sound {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O)
    (lam : List (RoleT (Fin m))) (h : HintN n m) (hc : checkLoopFreeHint O lam h = true) :
    LoopFreeConsistentN O lam := by
  simp only [checkLoopFreeHint, Bool.and_eq_true, hintDiagonalFree, decide_eq_true_eq] at hc
  obtain ⟨hfree, hc⟩ := hc
  simp only [checkRealisationN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies, List.isEmpty_iff] at hc
  obtain ⟨⟨hpos, hcore, hstar⟩, hkids⟩ := hc
  haveI : Nonempty (Fin h.k) := ⟨⟨0, hpos⟩⟩
  let r := realOfCoreN hcore fun b => ⟨h.kids b, hstar b, fun e he => by
    rcases hkids with (hk | hk) | hk
    · rw [hk b] at he
      simp at he
    · exact cert_good hk b e he
    · exact (good_iff_mem_aliveN _).2 (hk b e he)⟩
  exact loopFree_consistent_of_realisation hA r hfree

theorem checkLoopFreeHint_complete {O : Ontology (Fin n) (Fin m)}
    {lam : List (RoleT (Fin m))} (hc : LoopFreeConsistentN O lam) :
    ∃ h : HintN n m, checkLoopFreeHint O lam h = true := by
  classical
  obtain ⟨k, hk, _, r, hfree⟩ := loopFree_nominal_complete hc
  let C : Fin k → List (SRIQ.Proc.QNbr n m) := fun b => (r.kids b).choose
  let h : HintN n m := ⟨k, r.ty, r.lab, C, []⟩
  refine ⟨h, ?_⟩
  simp only [checkLoopFreeHint, hintDiagonalFree, checkRealisationN, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hfree, ⟨hk, ⟨r.symm, r.nom⟩, ?_⟩, Or.inr ?_⟩
  · intro b
    exact starOK_perm' ((nbrs_perm_nbrsL r.ty r.lab b).append_right _) (r.kids b).choose_spec.1
  · intro b e he
    exact (good_iff_mem_aliveN _).1 ((r.kids b).choose_spec.2 e he)

def consistentLoopFreeGeneralN (O : Ontology (Fin n) (Fin m)) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  hint.any (checkLoopFreeHint O lam) || searchLoopFreeGeneralN O lam

theorem consistentLoopFreeGeneralN_iff {O : Ontology (Fin n) (Fin m)} (hA : IsALCHOIQ O)
    (lam : List (RoleT (Fin m))) (hint : Option (HintN n m)) :
    consistentLoopFreeGeneralN O lam hint = true ↔ LoopFreeConsistentN O lam := by
  unfold consistentLoopFreeGeneralN
  rw [Bool.or_eq_true, searchLoopFreeGeneralN_iff hA lam]
  constructor
  · rintro (h | h)
    · cases hint with
      | none => simp at h
      | some h' => exact checkLoopFreeHint_sound hA lam h' (by simpa using h)
    · exact h
  · exact Or.inr

end ContextCalculus.SRIQN.Proc

#print axioms ContextCalculus.SRIQN.Proc.searchLoopFreeGeneralN_iff
#print axioms ContextCalculus.SRIQN.Proc.checkLoopFreeHint_sound
#print axioms ContextCalculus.SRIQN.Proc.checkLoopFreeHint_complete
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralN_iff
