import FlatCore.SparseLink
import ContextCalculus.ELSparseHornUnion

/-!
# The sparse-Horn reader's union rounds, as conjunctive rounds on the reversed graph

With a union definition present, the reader has no conjunctive, mixed or
existential-left rule (it declines otherwise), and each round adds `D ⊑ X` for
every class `X` that every alternative `Ai` of `D ≡ A1 ⊔ … ⊔ An` reaches and
`D` does not (`ELSparseHornUnion.unionAdds`). On the reversed graph that is
exactly the conjunctive rule `A1 ⊓ … ⊓ An ⊑ D` of `ELSparseHorn.additions`:
`X` reaches every `Ai` and not `D` there. So the reader runs the proved
`sparsecore::sh_saturate` on the swapped adjacency (`pred` = the forward
lists) with those conjunctive rules and nothing else.

`union_rows_exact`: if that call answers `true` (`SatPost`), then on the
forward graph (the swap of the final edge list) the published reading
`a = b ∨ (b ≠ a ∧ a →⁺ b)` is exactly `ELSparseHornUnion.Entails` of the union
fragment. Soundness goes through the complement model (`¬ M.c X x`), which
turns every union model into a model of the reversed conjunctive rules;
completeness is the model's own `counter_sat`.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {G : Type}

theorem mem_swap {E : List (Nat × Nat)} {x y : Nat} :
    (x, y) ∈ E.map Prod.swap ↔ (y, x) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hp, he⟩ := List.mem_map.mp h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hp
  · intro h
    exact List.mem_map.mpr ⟨(y, x), h, rfl⟩

theorem reach_of_swap {E : List (Nat × Nat)} {a b : Nat}
    (h : FlatReach (E.map Prod.swap) a b) : FlatReach E b a := by
  induction h with
  | refl => exact .refl _
  | step _ he ih => exact FlatReach.trans' (.step (.refl _) (mem_swap.mp he)) ih

theorem swap_of_reach {E : List (Nat × Nat)} {a b : Nat}
    (h : FlatReach E b a) : FlatReach (E.map Prod.swap) a b := by
  induction h with
  | refl => exact .refl _
  | step _ he ih => exact FlatReach.trans' (.step (.refl _) (mem_swap.mpr he)) ih

theorem reachB_swap {E : List (Nat × Nat)} {a b : Nat} :
    reachB (E.map Prod.swap) a b = reachB E b a := by
  cases h1 : reachB (E.map Prod.swap) a b <;> cases h2 : reachB E b a <;> try rfl
  · exact absurd (reachB_iff.mpr (swap_of_reach (reachB_iff.mp h2))) (by simp [h1])
  · exact absurd (reachB_iff.mpr (reach_of_swap (reachB_iff.mp h1))) (by simp [h2])

/-- **The union rounds.** `sh` is the conjunctive rule set the reader hands
to `sh_saturate` for the union fragment `shu`: the same classes, the start
graph reversed, one rule `(alternatives, some defined)` per union, nothing
else. If `sh_saturate` answers `true`, the forward graph `G` (the swap of the
final edge list) has rows whose reading is exactly union entailment. -/
theorem union_rows_exact {IS : sparsecore.SparseGraph G} {n K : Nat} {sh : SH}
    {shu : ContextCalculus.ELSparseHornUnion.SHU} {g : G}
    (hwf : ContextCalculus.ELSparseHornUnion.WF shu) (hV : sh.V = List.range n)
    (hVu : shu.V = sh.V)
    (hE0 : ∀ e, e ∈ sh.E ↔ (e.2, e.1) ∈ ContextCalculus.ELSparseHornUnion.baseGraph shu)
    (hhorn : sh.horn = shu.unions.map fun u => (u.2, some u.1))
    (hex : sh.ex = []) (hexr : sh.exr = []) (hmixed : sh.mixed = []) (htrans : sh.trans = [])
    (hpost : SatPost IS n K sh sh.E true g) :
    ∃ G' : List (Nat × Nat), (∀ e ∈ G', e.1 < n ∧ e.2 < n) ∧
      ∀ S : Nat → List Nat, (∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ G') →
        ∀ a b, a < n → b < n →
          ((a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ ContextCalculus.ELSparseHornUnion.Entails shu a b) := by
  obtain ⟨E, P, hS, hsub, hsound, hadd, -⟩ := hpost rfl
  refine ⟨E.map Prod.swap, fun e he => ?_, fun S hSG a b ha hb => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact ⟨(hS.pok.bnd p hp).2, (hS.pok.bnd p hp).1⟩
  have hbG : ∀ e ∈ E.map Prod.swap, e.1 < n ∧ e.2 < n := fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact ⟨(hS.pok.bnd p hp).2, (hS.pok.bnd p hp).1⟩
  -- the start graph is contained in the final forward graph
  have hbase : ∀ e ∈ ContextCalculus.ELSparseHornUnion.baseGraph shu, e ∈ E.map Prod.swap := by
    rintro ⟨u, v⟩ he
    exact mem_swap.mpr (hsub _ ((hE0 (v, u)).mpr he))
  -- the forward graph is a fixpoint of the common-super rule
  have hfix : ContextCalculus.ELSparseHornUnion.unionAdds shu (E.map Prod.swap) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    simp only [ContextCalculus.ELSparseHornUnion.unionAdds, List.mem_flatMap, List.mem_map,
      List.mem_filter, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨u, hu, X, ⟨hX, hall, hnot⟩, rfl⟩ := hp
    have hmem : (X, u.1) ∈ additions sh E := by
      unfold additions
      rw [hhorn]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      refine List.mem_flatMap.mpr ⟨(u.2, some u.1), List.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
      refine List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hVu ▸ hX, ?_⟩, rfl⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [← reachB_swap]; exact hall a ha
      · rw [← reachB_swap]; exact hnot
    rw [hadd] at hmem
    cases hmem
  -- every union model makes the forward graph sound (complement model)
  have hsoundG : ∀ (D : Type) (M : Model D), ContextCalculus.ELSparseHornUnion.Sat shu M →
      SoundG M (E.map Prod.swap) := by
    intro D M hs
    let M' : Model D := ⟨fun X x => ¬ M.c X x, M.r⟩
    have hM' : Sat sh M' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he x hx hx2
        exact hx (ContextCalculus.ELSparseHornUnion.base_sound hs _ ((hE0 e).mp he) x hx2)
      · rw [hex]; intro e he; cases he
      · rw [hhorn]
        intro h hh x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
        show ¬ M.c u.1 x
        intro hd
        obtain ⟨a, ha, hax⟩ := (hs.union u hu x).mp hd
        exact hx a ha hax
      · rw [hexr]; intro e he; cases he
      · rw [hmixed]; intro e he; cases he
      · rw [htrans]; intro e he; cases he
    intro e he x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact Classical.byContradiction fun hn => hsound D M' hM' p hp x hn hx
  have hread : (a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ FlatReach (E.map Prod.swap) a b := by
    rw [← reach0_succ hSG hbG ha]
    unfold Reach0
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · by_cases hab : b = a
        · exact Or.inl hab.symm
        · exact Or.inr ⟨hab, h⟩
  rw [hread]
  have hbV : b ∈ shu.V := by rw [hVu, hV]; exact List.mem_range.mpr hb
  constructor
  · intro hr D M hM x hx
    exact reach_sound (hsoundG D M hM) hr x hx
  · intro hent
    refine Classical.byContradiction fun hr => ?_
    have := hent Bool (ContextCalculus.ELSparseHornUnion.counter (E.map Prod.swap) b)
      (ContextCalculus.ELSparseHornUnion.counter_sat hwf hbase hfix hbV) false (Or.inr hr)
    rcases this with h | h
    · cases h
    · exact h (.refl b)

end FlatCore
