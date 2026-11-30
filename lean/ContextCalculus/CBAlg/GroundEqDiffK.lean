import ContextCalculus.CBAlg.GroundEqDiff
import ContextCalculus.CBAlg.GroundEqDiffRun

/-!
# H5 with `DifferentIndividuals` on KM's run *with* its ground clauses

`GroundEqDiff` reads the `.eqD` answers off KM's run without the clauses
`a ≈ b → ⊥` of the `DifferentIndividuals` pairs and argued, outside Lean,
that these clauses never fire.  `GroundEqDiffRun` proves that step for any
run; here it is applied to the route's run:

* `diffC t ds`: KM's ground clauses of the pairs `ds`, each equation
  oriented by the tune's term rank (larger side first); `diffC_shape`.
* **`km_eqDK_consistent_iff`**, **`km_eqDK_entails_iff`**: the answers of
  the source with its `DifferentIndividuals` assertions are read off KM's
  saturated state *with* these clauses (`ksatD`), under the run condition
  `NoIndK` of the run without them, which the theorems of `GroundEqDiff`
  already take.
-/

namespace ContextCalculus.CBAlg.GroundEqDiffK

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEqKM GroundEqRun GroundEqRoute
  GroundEqDiffRun GroundEqDiff

set_option linter.unusedSectionVars false

section Clauses

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]

/-- The ground clause of one `DifferentIndividuals` pair. -/
def diffCl (tr : GT F Ind → ℕ) (p : Ind × Ind) : KC F Con Rol Ind :=
  if tr (.i p.2) < tr (.i p.1) then ⟨{KA.e (.i p.1) (.i p.2)}, ∅⟩ else ⟨{KA.e (.i p.2) (.i p.1)}, ∅⟩

/-- KM's ground clauses of the pairs. -/
def diffC (t : TuneE F Con Rol Ind) (ds : List (Ind × Ind)) : Finset (KC F Con Rol Ind) :=
  (ds.map (diffCl t.tr)).toFinset

/-- The individuals of the pairs. -/
def dInd (ds : List (Ind × Ind)) (o : Ind) : Prop := ∃ p ∈ ds, o = p.1 ∨ o = p.2

theorem diffC_shape (t : TuneE F Con Rol Ind) (ds : List (Ind × Ind)) :
    ∀ d ∈ diffC (Con := Con) (Rol := Rol) t ds, DcShape (dInd ds) d := by
  intro d hd
  simp only [diffC, List.mem_toFinset, List.mem_map] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  unfold diffCl
  split
  · refine ⟨rfl, ⟨_, Finset.mem_singleton_self _⟩, fun l hl => ?_⟩
    rw [Finset.mem_singleton] at hl
    exact ⟨p.1, _, ⟨p, hp, Or.inl rfl⟩, hl⟩
  · refine ⟨rfl, ⟨_, Finset.mem_singleton_self _⟩, fun l hl => ?_⟩
    rw [Finset.mem_singleton] at hl
    exact ⟨p.2, _, ⟨p, hp, Or.inr rfl⟩, hl⟩

theorem noPosOn_of_noInd {KS : Finset (KC F Con Rol Ind)} (h : GroundEqRole.NoIndK KS)
    (Ds : Ind → Prop) : NoPosOn Ds KS :=
  fun c hc o t _ => h c hc o t

end Clauses

section Source

open Front FrontQ FrontQG FrontSRIQ FrontRIA FrontSRIQG FrontABox AboxSep AtLeastGround GroundSRI
  AtLeastSRI GroundEqSRI

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

/-- KM's saturated state on the route, with the `DifferentIndividuals`
clauses in the ground context. -/
noncomputable abbrev ksatDS (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)
    (t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind)
    (ds : List (Ind × Ind)) :=
  ksatD (kmS intro rs encs O X Ab t) (diffC t ds)

/-- **H5 with an RBox and `DifferentIndividuals`, consistency, on KM's run
with the `a ≈ b → ⊥` clauses**, under the run condition `NoIndK`. -/
theorem km_eqDK_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 := by
  rw [km_eqD_consistent_iff h hd ht hnoind, ksatD_bot_iff _ (diffC_shape t ds)
    (noPosOn_of_noInd hnoind _)]

/-- **H5 with an RBox and `DifferentIndividuals`, subsumption, on KM's run
with the `a ≈ b → ⊥` clauses**, under the run condition `NoIndK`. -/
theorem km_eqDK_entails_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 ∨
        PClause.bot ∈ (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
          (.inl (some (sname intro rs encs O X Ab A))) ∨
        EqGlobal.unitG (.p (.c (sname intro rs encs O X Ab B)) none) ∈
          (ksatDS (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
            (.inl (some (sname intro rs encs O X Ab A)))) := by
  rw [km_eqD_entails_iff h hd ht hnoind A B, ksatD_bot_iff _ (diffC_shape t ds)
    (noPosOn_of_noInd hnoind _), ksatD_ctx _ (diffC_shape t ds) (noPosOn_of_noInd hnoind _)]

end Source

end ContextCalculus.CBAlg.GroundEqDiffK
