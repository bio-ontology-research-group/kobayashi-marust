import ContextCalculus.SRIQN.DataParts
import ContextCalculus.SRIQN.GeneralSearchFast

/-! Datatype-cell and transitivity reductions with the proved general
nominal solver. Existing C2a procedures remain unchanged. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRIQD (DataTheory OracleSpecB dbnd)
namespace Proc
variable {n m p q : Nat}

def consistentGeneralDNS (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (card : Finset (Fin q) → Option Nat) (hint : Option (HintN (n + encKD O) m)) : Bool :=
  consistentGeneralN (reduceS O card) hint

theorem consistentGeneralDNS_iffB {Θ : DataTheory (Fin q)}
    {card : Finset (Fin q) → Option Nat} {B : Nat} (hspec : OracleSpecB Θ card B)
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (h : SRIQD.Proc.IsSHIQD (dbase O)) (hB : dbnd (dbase (encTransDN O)) ≤ B)
    (hint : Option (HintN (n + encKD O) m)) :
    consistentGeneralDNS O card hint = true ↔ ConsistentDN Θ O := by
  have hA : IsALCHOIQ (reduceS O card) := by
    unfold IsALCHOIQ reduceS reduceNQ
    rw [basePart_reduceN]
    refine SRIQD.isALCHIQ_reduceWith ?_ _ _
    rw [dbase_encTransDN]
    exact SRIQD.Proc.encTransQD_isALCHIQ _
  rw [consistentGeneralDNS, consistentGeneralN_iff hA, reduceS, reduceNQ,
    consistentN_reduceNB hspec hB SRIQD.Proc.mem_toLFin SRIQD.Proc.mem_badQ,
    ← consistentDN_encTransDN h]
end Proc

open ContextCalculus.SRIQD (CellSpec cellTheory partsOf toPart partCard small allG vtc
  oracleSpecB_part cellTheory_of_part part_of_cellTheory partTheory countsOf mem_partsOf
  mem_comps validPart_of_mem small_size lookup_map getD_idxOf_map)
variable {Val K : Type} [DecidableEq K] {q s : Nat}
  {key : Val → K} {cells : List K} {size : K → Option Nat}
  {E : Fin q → K → (Fin s → Bool) → Bool}
variable {n m p : Nat}

/-- Some part accepts the ontology. -/
def consistentPartsGeneralN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (cells : List K)
    (size : K → Option Nat) (sp : K → Bool) (E : Fin q → K → (Fin s → Bool) → Bool)
    (hint : Option (Proc.HintN (n + Proc.encKD O) m)) : Bool :=
  (partsOf size s (cells.filter sp)).any fun x =>
    Proc.consistentGeneralDNS O (partCard cells size sp E (toPart s x)) hint

/-- **Consistency over the parts**, for every hint. -/
theorem consistentPartsGeneralN_iff (hc : CellSpec key cells size) {B L : Nat}
    (hL : B * (allG s).length ≤ L) {sp : K → Bool}
    (hsp : ∀ c ∈ cells, sp c = true → small size L c = true)
    (hcov : ∀ c ∈ cells, sp c = false → small size L c = true → ∀ g,
      ∃ c' ∈ cells, ∃ g', small size L c' = false ∧ vtc E c' g' = vtc E c g)
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)} (hS : SRIQD.Proc.IsSHIQD (dbase O))
    (hB : dbnd (dbase (Proc.encTransDN O)) ≤ B)
    (hint : Option (Proc.HintN (n + Proc.encKD O) m)) :
    consistentPartsGeneralN O cells size sp E hint = true ↔ ConsistentDN (cellTheory key E) O := by
  classical
  have hfin : ∀ c ∈ cells, sp c = true → ∃ k, size c = some k := fun c hc hs => by
    obtain ⟨k, hk, -⟩ := small_size (hsp c hc hs); exact ⟨k, hk⟩
  unfold consistentPartsGeneralN
  rw [List.any_eq_true]
  constructor
  · rintro ⟨xa, hxa, h⟩
    obtain ⟨D, V, hD, atom, hΘ, I, hI, hn⟩ := (Proc.consistentGeneralDNS_iffB
      (oracleSpecB_part hc hL hsp hcov (validPart_of_mem hfin hxa)) hS hB hint).1 h
    exact ⟨D, V, hD, atom, cellTheory_of_part hΘ, I, hI, hn⟩
  · rintro ⟨D, V, hD, atom, hΘ, I, hI, hn⟩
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
    refine ⟨xa, hxa, (Proc.consistentGeneralDNS_iffB
      (oracleSpecB_part hc hL hsp hcov (validPart_of_mem hfin hxa)) hS hB hint).2
      ⟨D, V, hD, atom, hpart', I, hI, hn⟩⟩

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.Proc.consistentGeneralDNS_iffB
#print axioms ContextCalculus.SRIQN.consistentPartsGeneralN_iff
