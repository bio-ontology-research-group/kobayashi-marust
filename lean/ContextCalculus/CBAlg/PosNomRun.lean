import ContextCalculus.CBAlg.PosNomForest
import ContextCalculus.CBAlg.GroundProc

/-!
# Positive nominals: the readout of one ground run

`GroundProc.gsat_consistent_iff` reads consistency of the DL8-free clauses
from one run of the combined procedure (ground context and ordinary
contexts, saturated to a fixed point; termination is `gsaturate_fixed`,
which holds for every finite set of individuals, so in particular for the
input individuals together with a finite block of additional nominals such
as KM's `KM_NOM_BUDGET`).  With positive nominals the answer is read over
**name-uniform** models (`ConsistentAU`), which by `PosNomForest` and
`PosNomShallow` are the source's nominal models.

* `gsat_consistentU_iff`: if the saturated state's candidate models are
  synchronised on the nominals (`SyncOK`), the clauses and facts have a
  name-uniform model iff the saturated ground context does not hold the
  empty clause.
* `consistentAU_iff_N`: for KM's clauses of a shallow source,
  `ConsistentAU` is consistency with the nominal semantics.
-/

namespace ContextCalculus.CBAlg.PosNomRun

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange Ground PosNomForest

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The clauses and facts have a name-uniform model. -/
def ConsistentAU (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind)) (nom : Ind → Con)
    (S : List Ind) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelA I ind O A ∧ AUniC nom S I

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {G : GSetup F Con Rol Ind Ctx}

/-- **Positive nominals from one run.** -/
theorem gsat_consistentU_iff (hwf : G.WF) (ho : OrdSpec G.P)
    {rkG : GA F Con Rol Ind → ℕ} (hirr : ∀ a, ¬ G.ordG a a) (hinj : Function.Injective rkG)
    (hext : ∀ a b, G.ordG a b → rkG a < rkG b) (hA : ∀ a ∈ G.A, IndAtom a)
    {nom : Ind → Con} {S : List Ind}
    (hs : SyncOK (stateOf G.P (gsaturate G).2) G.P.ord
      (viewG (Jr ⟨(gsaturate G).1, gsucc G (gsaturate G).1⟩ rkG)) (fun v => ¬ G.P.isRoot v)
      nom S) :
    ConsistentAU G.P.O G.A nom S ↔ PClause.bot ∉ (gsaturate G).1 := by
  constructor
  · rintro ⟨D, I, ind, hM, -⟩
    exact (gsat_consistent_iff hwf ho hirr hinj hext hA).1 ⟨D, I, ind, hM⟩
  · intro hnb
    have hfix := gsaturate_fixed G
    have hinv := ginv_run hwf (G := G) (gbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
      (Ctx := Ctx))
    exact ground_complete_uni (closedGr_of_fixed hwf hfix)
      ⟨hinv.2, hnb, hirr, hinj, fun _ _ a _ b _ hab => hext a b hab⟩ (closedG_of_fixed hwf hfix)
      (gsat_shapeT hwf ho) (fun o i v hs => gsucc_not_root hwf hs) hwf.wf.guarded hA hs

/-! ## The source -/

section Source

open Front FrontABox NomNeg PosNomMerge PosNomShallow

variable {CN RN Ind' : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind']
  {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {Ab : ABox CN RN Ind'} {nom : Ind' → CN} {S : List Ind'}

/-- **The clause-level readout is the nominal semantics** (shallow source,
`UpC` class assertions, no negative role assertions). -/
theorem consistentAU_iff_N (hcov : Covers O rs) (hneg : NegCover intro O) (hab : ABoxOK rs Ab)
    (hsh : ∀ ax ∈ O, ShallowAx ax) (hup : ∀ p ∈ Ab.cas, UpC p.1) :
    DConsistentN nom S O Ab [] ↔
      ConsistentAU (trT intro O rs Ab) (trAN nom S Ab) (fun o => (Sum.inl (nom o) : CSym CN RN))
        S := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    refine ⟨D, sk I, ind, clauses_of_N hI, fun o ho d e hd he B => ?_⟩
    have h1 : d = ind o := (hI.2.1 o ho d).1 hd
    have h2 : e = ind o := (hI.2.1 o ho e).1 he
    rw [h1, h2]
  · rintro ⟨D, J, ind, hM, hu⟩
    obtain ⟨h8, hu8⟩ := model8A_of_clauses hcov hneg hab hM hu
    exact (posnomS_consistent_iff hsh hup (by simp)).2 ⟨D, red J, ind, h8, hu8⟩

end Source

end ContextCalculus.CBAlg.PosNomRun
