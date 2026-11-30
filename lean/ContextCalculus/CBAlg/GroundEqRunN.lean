import ContextCalculus.CBAlg.GroundEqModelN
import ContextCalculus.CBAlg.GroundEqNRankO
import ContextCalculus.CBAlg.GroundEqRole

/-!
# H5 end to end with merged individuals: no `NoIndK`

`GroundEqRole.km_eq_run_noind_consistent_iff` and the route theorems of
`GroundEqRoute` ask that KM's saturated ground state merges no two
individuals (`NoIndK`) as soon as the ABox has a role assertion.  With the
joined model on the merged ground model (`GroundEqModelN.km_eq_modelN`) this
hypothesis goes; in its place the order conditions of the merged model:
`SymMono` (role symbols over one term ordered by their individual) and
`OwnerMajor` (Skolem terms ordered by their owner first), both met by KM's
owner-major order `glrO` over `gtrO` (`GroundEqNRankO`).

* `km_eq_consistent_iffN`: the readout on a sound KM ground state;
* **`km_eq_run_consistent_iffN`**, **`km_eq_run_entails_iffN`**: KM's run
  with equality decides consistency and class-assertion entailment, for any
  ABox of facts between individuals, with no hypothesis on the run;
* `TuneOKN` (`TuneOK` plus the two order conditions), `nv_tuneOKN`-style
  realisation `tuneO_ok` (`gtrO`, `glrO`), **`kmK_consistent_iffN`**,
  **`eq_route_consistent_iffN`**, **`eq_route_entails_iffN`**, `EqHypN`
  (`EqHyp` without `run`), **`km_composedXEN_entails`**,
  **`km_composedXEN_consistent`**: the route and router theorems without
  the run hypothesis.
-/

namespace ContextCalculus.CBAlg.GroundEqRunN

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqRun GroundEqSound GroundEqN GroundEqNK
  GroundEqNBody GroundEqJust GroundEqNOwner GroundEqModelN

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-! ## The readout on a sound ground state -/

section Readout

variable [Fintype F] [Fintype Ind] {O : List (OClauseE F Con Rol)}
  {A : List (GA F Con Rol Ind)} {KS : Finset (KC F Con Rol Ind)}

/-- **H5 readout with merged individuals**: for a sound KM ground state that
holds the ABox as units and, when it has no empty clause, meets the
hypotheses of `km_eq_modelN`, the ontology and the ABox are consistent iff
the state has no empty clause. -/
theorem km_eq_consistent_iffN {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hinj : Function.Injective tr) (hom : OwnerMajor tr)
    (hK : KClosedC tr lr (noBody KS)) (hH : KHypClosed tr lr O (noBody KS))
    (hsh : PClause.bot ∉ KS → KShapeH tr KS) (hJ : JInv tr KS)
    (hF : KForestClosed tr lr st gsucc (noBody KS)) (hshF : EqGlobal.ShapeF st fr lrC)
    (hcl : EqGlobal.ClosedE O st fr lrC) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) (hvalid : ∀ c ∈ KS, ValidK O A c)
    (hA : ∀ a ∈ A, GroundEqModel.IndFact a ∧ SubsumedK ⟨∅, {.a a}⟩ KS) :
    ConsistentK O A ↔ PClause.bot ∉ KS := by
  constructor
  · rintro ⟨D, I, ind, hM⟩ hb
    exact PClause.not_sat_bot _ (hvalid _ hb D I ind hM)
  · intro hb
    obtain ⟨D, I, ind, hM, hfact, -⟩ := km_eq_modelN hord hlow hsym hinj hom hK hH (hsh hb) hJ hF
      hshF hcl hg hineq
    exact ⟨D, I, ind, hM, fun a ha => hfact a (hA a ha).1 (hA a ha).2⟩

end Readout

/-! ## KM's run -/

section Run

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {K : KSetup F Con Rol Ind Ctx}

/-- The run's invariant gives the shape with hypothesis clauses. -/
theorem kshapeH_of (hX : KInv K.tr (ksat K).1) (hb : PClause.bot ∉ (ksat K).1) :
    KShapeH K.tr (ksat K).1 := by
  refine ⟨fun c hc x hx => ?_, fun c hc s t hx => ?_, hb⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact ((hX c hc).1 _ h).elim
    · exact (hX c hc).2 _ h
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hX c hc).1 _ h
    · exact (hX c hc).2 _ h

/-- **H5 end to end with merged individuals: KM's run with equality decides
consistency.**  For a guarded ontology with equality meeting `IneqOK` and
any ABox of facts between individuals (concept and role assertions), with
KM's ground order an `OrdOK` rank that orders role symbols over one term by
their individual (`SymMono`) and Skolem terms by their owner first
(`OwnerMajor`), and the successor contexts' maximality compatible with an
`OrdOK` rank: the ontology and the ABox are consistent iff the saturated
ground state has no empty clause.  No hypothesis on the run (`NoIndK`,
`KLocal` are gone). -/
theorem km_eq_run_consistent_iffN (hwf : K.WF) (hord : OrdOK K.tr K.lr) (hsym : SymMono K.tr K.lr)
    (hom : OwnerMajor K.tr) {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ}
    (hc : EqProc.Compat K.P lrC) (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v))
    (hineq : EqGlobal.IneqOK K.P.O) :
    ConsistentK K.P.O K.A ↔ PClause.bot ∉ (ksat K).1 := by
  have hfix := ksat_fixed K
  have hS := shInv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hV := vinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hX := kinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  exact km_eq_consistent_iffN (st := EqProc.stateE K.P (ksat K).2) (fr := K.P.fr) (lrC := lrC)
    (gsucc := gsuccK K (ksat K).1) hord hwf.low hsym hwf.trInj hom
    (kclosedC_noBody (kclosed_of_fixed hfix)) (khyp_noBody (khyp_of_fixed hfix))
    (kshapeH_of hX) (jinv_ksat hwf hord) (kforest_noBody (kforest_of_fixed hfix))
    (shapeF_of hwf hS hordC) (EqProc.closedE_of_fixed hwf.P hc (roundE_fix hfix)) hwf.P.guarded
    hineq hV.1 (fun a ha => ⟨hwf.abox a ha, subK_self (stepK_mem hfix (Or.inl ⟨a, ha, rfl⟩))⟩)

open GroundEqEntail in
/-- **H5 end to end with merged individuals, class-assertion entailment**:
for a run on `O` with `B(x) ∧ N(x) → ⊥` and any ABox of facts between
individuals with `N(a)`, `N` fresh, `O, A ⊨ B(a)` iff the saturated ground
state has the empty clause.  No hypothesis on the run. -/
theorem km_eq_run_entails_iffN (hwf : K.WF) (hord : EqPred.OrdOK K.tr K.lr)
    (hsym : SymMono K.tr K.lr) (hom : OwnerMajor K.tr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, EqPred.OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {B N : Con} {a : Ind}
    (hKO : K.P.O = O ++ [qCl B N]) (hKA : K.A = A ++ [.c N (.i a)])
    (hO : ∀ oc ∈ O, ∀ x ∈ oc.body ++ oc.head, GroundEqEntail.conOf x ≠ some N)
    (hA : ∀ x ∈ A, ∀ t, x ≠ .c N t) (hBN : B ≠ N) :
    EntailsK O A B a ↔ PClause.bot ∈ (ksat K).1 := by
  rw [entailsK_iff hO hA hBN, ← hKO, ← hKA,
    km_eq_run_consistent_iffN hwf hord hsym hom hc hordC hineq, not_not]

end Run

end ContextCalculus.CBAlg.GroundEqRunN
