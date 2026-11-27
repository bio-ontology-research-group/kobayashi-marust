import ContextCalculus.SRIQN.SelfLoopFree
import ContextCalculus.SRIQN.GeneralLoopFreeSearchFast

/-! Datatype reduction for the loop-free encoded Self model. The object
part is already ALCHIQ, so no transitive-closure operation can introduce
new loops between the diagonal check and source reconstruction. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQD (DataTheory OracleSpecB DataSat dbnd)
variable {n m p q : Nat}

/-- Datatype completion preserves the object interpretation and therefore
preserves the selected loop exclusions in both directions. -/
theorem loopFree_reduceNB {Θ : DataTheory (Fin q)}
    {card : Finset (Fin q) → Option Nat} {B : Nat} (hspec : OracleSpecB Θ card B)
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)} (hB : dbnd (dbase O) ≤ B)
    {toL : Finset (Fin n) → List (Fin n)} (htoL : ∀ t a, a ∈ toL t ↔ a ∈ t)
    {bad : List (Finset (Fin n))} (hbad : ∀ t, t ∈ bad ↔ ¬ DataSat (dbase O) card t)
    (lam : List (RoleT (Fin m))) :
    LoopFreeConsistentN (reduceN O toL bad) lam ↔ ConsistentDLF Θ O lam := by
  constructor
  · rintro ⟨D, hD, I, hI, hl⟩
    obtain ⟨hb, hn⟩ := models_iff.1 hI
    rw [basePart_reduceN] at hb
    rw [noms_reduceN] at hn
    obtain ⟨hIo, hds⟩ := (SRIQD.models_reduceWith_iff htoL hbad).1 hb
    obtain ⟨V, atom, hΘ, d, hm⟩ := SRIQD.exists_dmodel_types (card := SRIQD.capCard card B)
      hspec.lowCap I hIo (SRIQ.typeOf I) (fun a x => (SRIQ.mem_typeOf I).symm)
      (fun x => (SRIQD.dataSat_cap_iff hB _).2 (hds x))
    exact ⟨D, V, hD, atom, hΘ, _, hm, hn, hl⟩
  · rintro ⟨D, V, hD, atom, hΘ, I, hI, hn, hl⟩
    refine ⟨D, hD, I.toInterp, models_iff.2 ⟨?_, ?_⟩, hl⟩
    · rw [basePart_reduceN]
      exact (SRIQD.models_reduceWith_iff htoL hbad).2
        ⟨(SRIQD.models_iff.1 hI).1, SRIQD.dataSat_of_model hspec.upper hΘ hI⟩
    · rw [noms_reduceN]; exact hn

namespace Proc

def consistentLoopFreeGeneralD (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (lam : List (RoleT (Fin m)))
    (hint : Option (HintN n m)) : Bool :=
  consistentLoopFreeGeneralN (reduceNQ O card) lam hint

theorem consistentLoopFreeGeneralD_iffB {Θ : DataTheory (Fin q)}
    {card : Finset (Fin q) → Option Nat} {B : Nat} (hspec : OracleSpecB Θ card B)
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (hA : SRIQD.IsALCHIQ (dbase O)) (hB : dbnd (dbase O) ≤ B)
    (lam : List (RoleT (Fin m))) (hint : Option (HintN n m)) :
    consistentLoopFreeGeneralD O card lam hint = true ↔ ConsistentDLF Θ O lam := by
  have hAR : IsALCHOIQ (reduceNQ O card) := by
    unfold IsALCHOIQ reduceNQ
    rw [basePart_reduceN]
    exact SRIQD.isALCHIQ_reduceWith hA _ _
  rw [consistentLoopFreeGeneralD, consistentLoopFreeGeneralN_iff hAR lam hint,
    reduceNQ, loopFree_reduceNB hspec hB SRIQD.Proc.mem_toLFin SRIQD.Proc.mem_badQ]
end Proc

open ContextCalculus.SRIQD (CellSpec cellTheory partsOf toPart partCard small allG vtc
  oracleSpecB_part cellTheory_of_part part_of_cellTheory partTheory countsOf mem_partsOf
  mem_comps validPart_of_mem small_size lookup_map getD_idxOf_map)
variable {Val K : Type} [DecidableEq K] {s : Nat}
  {key : Val → K} {cells : List K} {size : K → Option Nat}
  {E : Fin q → K → (Fin s → Bool) → Bool}

/-- Enumerate datatype-cell parts, checking the same selected diagonals in
all candidate realisations. -/
def consistentPartsLoopFreeGeneralN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (cells : List K) (size : K → Option Nat) (sp : K → Bool)
    (E : Fin q → K → (Fin s → Bool) → Bool) (lam : List (RoleT (Fin m)))
    (hint : Option (Proc.HintN n m)) : Bool :=
  (partsOf size s (cells.filter sp)).any fun x =>
    Proc.consistentLoopFreeGeneralD O (partCard cells size sp E (toPart s x)) lam hint

theorem consistentPartsLoopFreeGeneralN_iff (hc : CellSpec key cells size) {B L : Nat}
    (hL : B * (allG s).length ≤ L) {sp : K → Bool}
    (hsp : ∀ c ∈ cells, sp c = true → small size L c = true)
    (hcov : ∀ c ∈ cells, sp c = false → small size L c = true → ∀ g,
      ∃ c' ∈ cells, ∃ g', small size L c' = false ∧ vtc E c' g' = vtc E c g)
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (hA : SRIQD.IsALCHIQ (dbase O)) (hB : dbnd (dbase O) ≤ B)
    (lam : List (RoleT (Fin m))) (hint : Option (Proc.HintN n m)) :
    consistentPartsLoopFreeGeneralN O cells size sp E lam hint = true ↔
      ConsistentDLF (cellTheory key E) O lam := by
  classical
  have hfin : ∀ c ∈ cells, sp c = true → ∃ k, size c = some k := fun c hc hs => by
    obtain ⟨k, hk, -⟩ := small_size (hsp c hc hs); exact ⟨k, hk⟩
  unfold consistentPartsLoopFreeGeneralN
  rw [List.any_eq_true]
  constructor
  · rintro ⟨xa, hxa, h⟩
    obtain ⟨D, V, hD, atom, hΘ, I, hI, hn, hl⟩ := (Proc.consistentLoopFreeGeneralD_iffB
      (oracleSpecB_part hc hL hsp hcov (validPart_of_mem hfin hxa)) hA hB lam hint).1 h
    exact ⟨D, V, hD, atom, cellTheory_of_part hΘ, I, hI, hn, hl⟩
  · rintro ⟨D, V, hD, atom, hΘ, I, hI, hn, hl⟩
    obtain ⟨fr, hval, hpart⟩ := part_of_cellTheory hc hfin hΘ
    let sc := cells.filter sp
    let xa : List (K × List Nat) := sc.map fun c => (c, (allG s).map (countsOf key fr c))
    have hxa : xa ∈ partsOf size s sc := by
      refine mem_partsOf.2 ⟨by simp [xa, Function.comp_def], fun pr hpr => ?_⟩
      obtain ⟨c, hcs, rfl⟩ := List.mem_map.1 hpr
      obtain ⟨hcc, hs⟩ := List.mem_filter.1 hcs
      refine mem_comps.2 ⟨by simp, ?_⟩
      have := hval c hcc hs
      simp [this]
    have hagree : ∀ c ∈ cells, sp c = true → ∀ g, toPart s xa c g = countsOf key fr c g := by
      intro c hcc hs g
      unfold toPart
      rw [lookup_map sc _ (List.mem_filter.2 ⟨hcc, hs⟩), Option.getD_some, getD_idxOf_map]
    have hpart' : partTheory key cells sp E (toPart s xa) V atom := by
      obtain ⟨e, fr', hin, hat⟩ := hpart
      refine ⟨e, fr', fun c hcc hs g => ?_, hat⟩
      rw [hin c hcc hs g, hagree c hcc hs g]
    exact ⟨xa, hxa, (Proc.consistentLoopFreeGeneralD_iffB
      (oracleSpecB_part hc hL hsp hcov (validPart_of_mem hfin hxa)) hA hB lam hint).2
      ⟨D, V, hD, atom, hpart', I, hI, hn, hl⟩⟩
end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.loopFree_reduceNB
#print axioms ContextCalculus.SRIQN.Proc.consistentLoopFreeGeneralD_iffB
#print axioms ContextCalculus.SRIQN.consistentPartsLoopFreeGeneralN_iff
