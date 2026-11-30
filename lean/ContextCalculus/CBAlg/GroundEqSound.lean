import ContextCalculus.CBAlg.GroundEqModel

/-!
# H5, step 5: soundness of KM's ground rules with equality and the readout

KM's ground clauses (`KC`, over ground atoms and equations `KA`) are read in
a model of the ontology with equality and the ABox: `holdsK` (a ground atom by
`Ground.holdsG`, an equation by identity of the values).  `ValidK O A c`: `c`
holds in every such model.

* **Rule soundness**: Eq into an equation (`supPK_valid`), into an inequation
  (`supNK_valid`), Factor (`factK_valid`), Eq into an atom (`supRK_valid`),
  Hyper with equality at an individual (`hypResK_valid`), Pred from a
  successor context whose clauses are valid in the sense of
  `EqGlobal.ValidG` (`predK_valid`), the ABox units (`aboxK_valid`).
* **The readout** (`km_eq_consistent_iff`): for a KM ground state that is
  sound (every clause valid), contains the ABox as units, and meets the
  hypotheses of `km_eq_model` whenever it has no empty clause, the ontology
  and the ABox are consistent iff the state has no empty clause.
-/

namespace ContextCalculus.CBAlg.GroundEqSound

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

section Sem

variable {D : Type} (I : Interp F Con Rol D) (ind : Ind → D)

/-- Truth of a KM atom. -/
def holdsK : KA F Con Rol Ind → Prop
  | .a x => Ground.holdsG I ind x
  | .e s t => evG I ind s = evG I ind t

/-- A model of the ontology with equality and of the ABox. -/
def ModelK (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) : Prop :=
  ModelE I O ∧ ∀ a ∈ A, Ground.holdsG I ind a

end Sem

def ConsistentK (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelK I ind O A

/-- A KM clause holds in every model of the ontology and the ABox. -/
def ValidK (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) (c : KC F Con Rol Ind) :
    Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelK I ind O A → c.sat (holdsK I ind)

section Lemmas

variable {D : Type} (I : Interp F Con Rol D) (ind : Ind → D)

theorem holdsK_oriK (tr : GT F Ind → ℕ) (s t : GT F Ind) :
    holdsK (Con := Con) (Rol := Rol) I ind (oriK tr s t) ↔ evG I ind s = evG I ind t := by
  simp only [oriK, holdsK, EqFlat.ori]
  split_ifs
  · exact Iff.rfl
  · exact eq_comm

theorem evG_rw {s t : GT F Ind} (hst : evG I ind s = evG I ind t) (u : GT F Ind) :
    evG I ind (if u = s then t else u) = evG I ind u := by
  split_ifs with h
  · rw [h, hst]
  · rfl

theorem holdsG_rwG {s t : GT F Ind} (hst : evG I ind s = evG I ind t) (x : GA F Con Rol Ind) :
    Ground.holdsG I ind (rwG s t x) ↔ Ground.holdsG I ind x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · show I.conc B (evG I ind (if u = s then t else u)) ↔ I.conc B (evG I ind u)
    rw [evG_rw I ind hst]
  · show I.role R (evG I ind (if u = s then t else u)) (evG I ind (if v = s then t else v)) ↔
      I.role R (evG I ind u) (evG I ind v)
    rw [evG_rw I ind hst, evG_rw I ind hst]

/-- An interface atom of a successor of `(o, k)` holds at `f_k(o)` with
predecessor `o` iff its substitution `upE o k` holds. -/
theorem holdsK_upE (o : Ind) (k : F) {a : GroundEqForest.LA F Con Rol} (ha : IfaceA a) :
    holdsK I ind (upE o k a) ↔ EqGlobal.holdsG I (ind o) (I.fn k (ind o)) a := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s, t⟩ | ⟨q, t⟩
  · exact hI.elim
  · rcases t with _ | _ | j
    · cases q with
      | c B => exact Iff.rfl
      | o R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
      | i R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
    · cases q <;> exact Iff.rfl
    · exact hI.elim

end Lemmas

/-! ## Rule soundness -/

section Sound

variable {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} (tr : GT F Ind → ℕ)

theorem validK_of_sub {c d : KC F Con Rol Ind} (hd : ValidK O A d) (hn : d.neg ⊆ c.neg)
    (hp : d.pos ⊆ c.pos) : ValidK O A c := by
  intro D I ind hM hneg
  obtain ⟨x, hx, hxt⟩ := hd D I ind hM (fun b hb => hneg b (hn hb))
  exact ⟨x, hp hx, hxt⟩

theorem aboxK_valid {a : GA F Con Rol Ind} (ha : a ∈ A) : ValidK O A ⟨∅, {.a a}⟩ :=
  fun _ _ _ hM _ => ⟨.a a, by simp, hM.2 a ha⟩

/-- Eq of `s ≈ t` into the equation `s ≈ u`. -/
theorem supPK_valid {c₀ c : KC F Con Rol Ind} {s t u : GT F Ind} (h₀ : ValidK O A c₀)
    (h : ValidK O A c) (hst : KA.e s t ∈ c₀.pos) (hsu : KA.e s u ∈ c.pos) :
    ValidK O A (supPK tr c₀ c s t u) := by
  classical
  intro D I ind hM hneg
  obtain ⟨x, hx, hxt⟩ := h₀ D I ind hM (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    obtain ⟨y, hy, hyt⟩ := h D I ind hM (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hye : y = .e s u
    · subst hye
      refine ⟨oriK tr t u, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      rw [holdsK_oriK]
      exact (hxt : evG I ind s = evG I ind t).symm.trans hyt
    · exact ⟨y, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hye, hy⟩)),
        hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

/-- Eq of `s ≈ t` into the inequation `s ≉ u`. -/
theorem supNK_valid {c₀ c : KC F Con Rol Ind} {s t u : GT F Ind} (h₀ : ValidK O A c₀)
    (h : ValidK O A c) (hst : KA.e s t ∈ c₀.pos) :
    ValidK O A (supNK tr c₀ c s t u) := by
  classical
  intro D I ind hM hneg
  obtain ⟨x, hx, hxt⟩ := h₀ D I ind hM (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hxe : x = .e s t
  · subst hxe
    have hst' : evG I ind s = evG I ind t := hxt
    obtain ⟨y, hy, hyt⟩ := h D I ind hM (fun b hb => by
      by_cases hbe : b = .e s u
      · subst hbe
        show evG I ind s = evG I ind u
        by_cases hut : u = t
        · rw [hut]; exact hst'
        · have := hneg (oriK tr t u) (Finset.mem_union_right _ (by
            simp only [if_neg hut]; exact Finset.mem_insert_self _ _))
          rw [holdsK_oriK] at this
          exact hst'.trans this
      · refine hneg b (Finset.mem_union_right _ ?_)
        split_ifs
        · exact Finset.mem_erase.2 ⟨hbe, hb⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbe, hb⟩))
    exact ⟨y, Finset.mem_union_right _ hy, hyt⟩
  · exact ⟨x, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxe, hx⟩), hxt⟩

/-- Factor. -/
theorem factK_valid {c : KC F Con Rol Ind} {s t t' : GT F Ind} (h : ValidK O A c)
    (ht' : KA.e s t' ∈ c.pos) (hne : t' ≠ t) : ValidK O A (factK tr c s t t') := by
  classical
  intro D I ind hM hneg
  have htt : evG I ind t = evG I ind t' := by
    have := hneg (oriK tr t t') (Finset.mem_insert_self _ _)
    rwa [holdsK_oriK] at this
  obtain ⟨x, hx, hxt⟩ := h D I ind hM (fun b hb => hneg b (Finset.mem_insert_of_mem hb))
  by_cases hxe : x = .e s t
  · subst hxe
    refine ⟨.e s t', Finset.mem_erase.2 ⟨fun he => hne (by cases he; rfl), ht'⟩, ?_⟩
    exact (hxt : evG I ind s = evG I ind t).trans htt
  · exact ⟨x, Finset.mem_erase.2 ⟨hxe, hx⟩, hxt⟩

/-- Eq of `s ≈ t` into an atom. -/
theorem supRK_valid {c₀ c : KC F Con Rol Ind} {s t : GT F Ind} {x : GA F Con Rol Ind}
    (h₀ : ValidK O A c₀) (h : ValidK O A c) (hx : KA.a x ∈ c.pos) :
    ValidK O A (supRK c₀ c s t x) := by
  classical
  intro D I ind hM hneg
  obtain ⟨y, hy, hyt⟩ := h₀ D I ind hM (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hye : y = .e s t
  · subst hye
    have hst : evG I ind s = evG I ind t := hyt
    obtain ⟨z, hz, hzt⟩ := h D I ind hM (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hze : z = .a x
    · subst hze
      exact ⟨.a (rwG s t x), Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        (holdsG_rwG I ind hst x).2 hzt⟩
    · exact ⟨z, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hze, hz⟩)),
        hzt⟩
  · exact ⟨y, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hye, hy⟩), hyt⟩

/-- **Hyper with equality at an individual is sound.** -/
theorem hypResK_valid {oc : OClauseE F Con Rol} (hoc : oc ∈ O) (o : Ind) (σ : ℕ → GT F Ind)
    (prem : OA F Con Rol → KC F Con Rol Ind) (hprem : ∀ a ∈ oc.body, ValidK O A (prem a)) :
    ValidK O A (hypResK tr o σ oc prem) := by
  classical
  intro D I ind hM hneg
  set e : ℕ → D := fun j => evG I ind (σ j)
  have hev : ∀ t, evalO I (ind o) e t = evG I ind (instTG o σ t) := by
    intro t; cases t <;> rfl
  by_cases hex : ∃ a ∈ oc.body, ∃ x ∈ (prem a).pos, x ≠ .a (instG o σ a) ∧ holdsK I ind x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)), hxt⟩
  push Not at hex
  have hbody : ∀ a ∈ oc.body, holdsO I (ind o) e a := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha D I ind hM (fun b hb =>
      hneg b (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, hb⟩)))
    by_cases hxa : x = .a (instG o σ a)
    · subst hxa; exact (holdsG_inst I ind o σ a).1 hxt
    · exact absurd hxt (hex a ha x hx hxa)
  rcases hM.1 oc hoc (ind o) e hbody with ⟨b, hb, hbt⟩ | ⟨q, hq, hqt⟩ | ⟨q, hq, hqt⟩
  · exact ⟨.a (instG o σ b), Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩))), (holdsG_inst I ind o σ b).2 hbt⟩
  · refine ⟨oriK tr (instTG o σ q.1) (instTG o σ q.2), Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)), ?_⟩
    rw [holdsK_oriK, ← hev, ← hev]; exact hqt
  · exfalso
    apply hqt
    have := hneg (oriK tr (instTG o σ q.1) (instTG o σ q.2)) (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)))
    rw [holdsK_oriK, ← hev, ← hev] at this
    exact this

/-- **Pred from a successor of `(o, k)` is sound**: the successor's clause is
valid for its core in the sense of `EqGlobal.ValidG`, all its atoms and the
core are interface atoms, and the premises are valid. -/
theorem predK_valid (o : Ind) (k : F) {c : EqGlobal.GC F Con Rol} {K : Finset (GroundEqForest.LA F Con Rol)}
    (prem : GroundEqForest.LA F Con Rol → KC F Con Rol Ind) (hc : EqGlobal.ValidG O K c)
    (hI : ∀ a ∈ c.neg ∪ c.pos, IfaceA a) (hK : ∀ a ∈ K, IfaceA a)
    (hprem : ∀ a ∈ c.neg ∪ K, ValidK O A (prem a)) : ValidK O A (predK o k c K prem) := by
  classical
  intro D I ind hM hneg
  by_cases hex : ∃ a ∈ c.neg ∪ K, ∃ x ∈ (prem a).pos, x ≠ upE o k a ∧ holdsK I ind x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha,
      Finset.mem_erase.2 ⟨hxa, hx⟩⟩), hxt⟩
  push Not at hex
  have hup : ∀ a ∈ c.neg ∪ K, holdsK I ind (upE o k a) := by
    intro a ha
    obtain ⟨x, hx, hxt⟩ := hprem a ha D I ind hM (fun b hb =>
      hneg b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
    by_cases hxa : x = upE o k a
    · rw [← hxa]; exact hxt
    · exact absurd hxt (hex a ha x hx hxa)
  obtain ⟨y, hy, hyt⟩ := hc D I hM.1 (ind o) (I.fn k (ind o))
    (fun a ha => (holdsK_upE I ind o k (hK a ha)).1 (hup a (Finset.mem_union_right _ ha)))
    (fun a ha => (holdsK_upE I ind o k (hI a (Finset.mem_union_left _ ha))).1
      (hup a (Finset.mem_union_left _ ha)))
  exact ⟨upE o k y, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),
    (holdsK_upE I ind o k (hI y (Finset.mem_union_right _ hy))).2 hyt⟩

/-- A core fact of a successor of `(o, k)`, pushed up, is sound when the
core holds at every `f_k(o)` of every model (KM's cores are among the facts
pushed by Succ). -/
theorem coreK_valid (o : Ind) (k : F) {K : Finset (GroundEqForest.LA F Con Rol)} {a : GroundEqForest.LA F Con Rol} (ha : a ∈ K)
    (hK : ∀ b ∈ K, ValidK O A ⟨∅, {upE o k b}⟩) : ValidK O A ⟨∅, {upE o k a}⟩ := hK a ha

end Sound

/-! ## The readout -/

section Readout

variable [Fintype F] [Fintype Ind] {Ctx : Type} {O : List (OClauseE F Con Rol)}
  {A : List (GA F Con Rol Ind)} {KS : Finset (KC F Con Rol Ind)}

/-- **H5 readout on KM's ground state with equality**: for a sound KM ground
state that holds the ABox as units and, when it has no empty clause, meets
the hypotheses of `km_eq_model`, the ontology and the ABox are consistent iff
the state has no empty clause. -/
theorem km_eq_consistent_iff {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hK : KClosedC tr lr KS)
    (hH : KHypClosed tr lr O KS) (hsh : PClause.bot ∉ KS → KShape tr KS) (hloc : KLocal KS)
    (hF : KForestClosed tr lr st gsucc KS) (hshF : EqGlobal.ShapeF st fr lrC)
    (hcl : EqGlobal.ClosedE O st fr lrC) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) (hvalid : ∀ c ∈ KS, ValidK O A c)
    (hA : ∀ a ∈ A, IndFact a ∧ SubsumedK ⟨∅, {.a a}⟩ KS) :
    ConsistentK O A ↔ PClause.bot ∉ KS := by
  constructor
  · rintro ⟨D, I, ind, hM⟩ hb
    exact PClause.not_sat_bot _ (hvalid _ hb D I ind hM)
  · intro hb
    obtain ⟨D, I, ind, hM, hfact⟩ := km_eq_model hord hlow hK hH (hsh hb) hloc hF hshF hcl hg hineq
    exact ⟨D, I, ind, hM, fun a ha => hfact a (hA a ha).1 (hA a ha).2⟩

end Readout

end ContextCalculus.CBAlg.GroundEqSound
