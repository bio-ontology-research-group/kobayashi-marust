import ContextCalculus.CBAlg.CertHistE
import ContextCalculus.CBAlg.FrontCheckE
import ContextCalculus.CBAlg.FrontCheckT

/-!
# Non-vacuity of the checker with equality without r-Succ and of `CertHistE`

* `nvS`: one root with core `{A(x)}` and the clauses `→ A(x)`, `→ R(x,f(x))`
  (ontology `A(x) → R(x,f(x))`), and its successor along `f` with the Succ
  hypothesis `R(y,x) → R(y,x)`.  The successor lacks the r-Succ hypothesis
  `A(y) → A(y)` (`nv_rsucc_fails`), so the r-Succ branch of `checkE` fails
  and the snapshot is accepted through `noOfferB` (`nv_checkE`).  The
  hypotheses of `EqNoOffer.completenessE0` hold for it
  (`nv_completenessE0_hyps`), and the readout applies (`nv_consistent`).
* `nvH`: ontology `A(x) → B(f₁(x))`, `A(x) → f₁(x) ≈ f₀(x)`,
  `A(x) → C(x)`; a root with core `{A(x)}` and the history core, Hyper,
  Hyper (equality head), Eq into `B(f₁(x))`, Hyper.  `histOKE` and
  `finalOKE` accept it (`nv_histE`); `histE_entails` gives `A ⊑ C`
  (`nv_histE_entails`), `histE_valid` the Eq conclusion `A(x) → B(f₀(x))`
  (`nv_histE_eq`).
* `nvF`: the frontend check with a functional role: source `Functional(R)`,
  `A ⊑ ∃R.⊤`, clause set `R(x,z₀) ∧ R(x,z₁) → z₀ ≈ z₁`, `A(x) → Q(x)`,
  `Q(x) → R(x,f(x))` with the definer `Q = ∃R.⊤`
* `nvT`: the frontend check with a transitive role `T`: clauses
  `C(z₀) ∧ T(x,z₀) → P(x)` and `P(z₀) ∧ T(x,z₀) → P(x)` (KM's atom order)
  with the marker `P = ∃T.C` (`nv_frontOKT`); the closure of every clause
  model is a model with `T` transitive (`nv_admX`), and `front_entailsT`
  applies (`nv_front_entailsT`).
  (`nv_frontOKE`), so `front_entailsE` applies (`nv_front_entailsE`).
-/

namespace ContextCalculus.CBAlg.CheckE.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.EqPred
  ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqRustT ContextCalculus.CBAlg.EqProc

abbrev A0 : Fin 2 := 0
abbrev B0 : Fin 2 := 1
abbrev R0 : Fin 1 := 0
abbrev f0 : Fin 1 := 0

def ax : GA (Fin 1) (Fin 2) (Fin 1) := .p (.c A0) none
def rf : GA (Fin 1) (Fin 2) (Fin 1) := .p (.o R0) (some (.f f0))
def ry : GA (Fin 1) (Fin 2) (Fin 1) := .p (.i R0) (some .y)

def nvS : SnapE (Fin 1) (Fin 2) (Fin 1) where
  O := [⟨[.cx A0], [.out R0 (.f f0)], [], []⟩]
  ctxs := #[⟨[([], [ax]), ([], [rf])], [ax], [(f0, 1)], true⟩, ⟨[([ry], [ry])], [], [], false⟩]

def ct0 : Fin 2 → Fin 2 → Bool := fun _ _ => false

theorem nv_checkE : nvS.checkE Fin.val Fin.val ct0 = true := by decide +kernel

theorem nv_rsucc_fails : nvS.rsuccAll Fin.val Fin.val ct0 (nvS.ctx ⟨0, by decide⟩) = false := by
  decide +kernel

theorem nv_noOffer : nvS.noOfferB = true := by decide +kernel

theorem fin_inj : Function.Injective (Fin.val : Fin 1 → ℕ) := Fin.val_injective

theorem nv_completenessE0_hyps :
    ClosedE0 nvS.O nvS.st Fin.val (fun _ => rlrT Fin.val Fin.val ct0 none) ∧
    ShapeE nvS.st Fin.val (fun _ => rlrT Fin.val Fin.val ct0 none) ⟨0, by decide⟩ ∧
    (∀ oc ∈ nvS.O, GuardedE oc) ∧ IneqOK nvS.O ∧ NoInnE nvS.O ∧ NoOutY nvS.st := by
  have hf := nvS.facts_of Fin.val Fin.val ct0 nv_checkE
  refine ⟨nvS.closedE0_of Fin.val Fin.val ct0 nv_checkE Fin.val_injective (fun _ => rfl)
      (fun _ _ _ h _ => h) none bmin_none,
    nvS.shapeE_of Fin.val Fin.val ct0 nv_checkE Fin.val_injective Fin.val_injective none
      (by decide) (by decide +kernel), hf.guarded, hf.ineq,
    SnapE.noInnB_sound (by decide +kernel), nvS.noOutY_of nv_noOffer⟩

theorem nv_consistent : ConsistentE nvS.O :=
  nvS.checkE_consistent Fin.val Fin.val ct0 nv_checkE Fin.val_injective (fun _ => rfl)
    (fun _ _ _ h _ => h) Fin.val_injective (q := ⟨0, by decide⟩) (by decide) (by decide +kernel)

abbrev g0 : Fin 2 := 0
abbrev g1 : Fin 2 := 1

def hA : GA (Fin 2) (Fin 3) (Fin 1) := .p (.c 0) none
def hB1 : GA (Fin 2) (Fin 3) (Fin 1) := .p (.c 1) (some (.f g1))
def hB0 : GA (Fin 2) (Fin 3) (Fin 1) := .p (.c 1) (some (.f g0))
def hE : GA (Fin 2) (Fin 3) (Fin 1) := .e (some (.f g1)) (some (.f g0))
def hC : GA (Fin 2) (Fin 3) (Fin 1) := .p (.c 2) none

def nvH : SnapE (Fin 2) (Fin 3) (Fin 1) where
  O := [⟨[.cx 0], [.cn 1 (.f g1)], [], []⟩, ⟨[.cx 0], [], [(.f g1, .f g0)], []⟩, ⟨[.cx 0], [.cx 2], [], []⟩]
  ctxs := #[⟨[([], [hA]), ([], [hB1]), ([], [hE]), ([], [hB0]), ([], [hC])], [hA], [], true⟩]

def nvEvs : Array (EvE (Fin 2) (Fin 3) (Fin 1)) :=
  #[⟨0, ([], [hA]), .core⟩,
    ⟨0, ([], [hB1]), .hyper 0 [] [(hA, 0)]⟩,
    ⟨0, ([], [hE]), .hyper 1 [] [(hA, 0)]⟩,
    ⟨0, ([], [hB0]), .supR 2 1 (some (.f g1)) (some (.f g0)) (.c 1)⟩,
    ⟨0, ([], [hC]), .hyper 2 [] [(hA, 0)]⟩]

/-- History with Hyper (equality head) and Eq into a predicate atom accepted. -/
theorem nv_histE : nvH.histOKE Fin.val (fun _ => false) nvEvs = true ∧
    nvH.finalOKE nvEvs [[0, 1, 2, 3, 4]] = true := by
  constructor <;> decide +kernel

/-- The readout applies: `A ⊑ C` from the unit `→ C(x)` of the root. -/
theorem nv_histE_entails : EntailsE nvH.O 0 2 :=
  nvH.histE_entails Fin.val (fun _ => false) nvEvs [[0, 1, 2, 3, 4]] nv_histE.1 nv_histE.2
    (q := ⟨0, by decide⟩) (fun a ha => by
      simp only [SnapE.st, SnapE.ctx, nvH] at ha
      simpa [hA] using ha) (by decide +kernel)

/-- The Eq event is valid: `A(x) → B(f₀(x))`. -/
theorem nv_histE_eq : ValidG nvH.O {hA} (toMC ([], [hB0])) := by
  have := nvH.histE_valid Fin.val (fun _ => false) nvEvs nv_histE.1 3 _ rfl
  simpa [SnapE.coreAt, nvH] using this

open ContextCalculus.CBAlg.FrontCheck in
/-- Names: `A` (0); definer `Q` (1) for `∃R.⊤`. -/
def nvF : FInE (Fin 1) (Fin 2) (Fin 1) where
  fi := { S := #[.sub (.atom 0) (.ex (.nm 0) .top)]
          O := #[⟨[.cx 0], [.cx 1]⟩, ⟨[.cx 1], [.out 0 (.f 0)]⟩]
          psi := fun c => if c = 1 then some (.ex (.nm 0) .top) else none
          owner := fun _ => some (1, .nm 0, .top)
          shint := #[[0], []]
          chint := #[[.cl 0, .sk 1 []]]
          fuel := 4 }
  OE := [⟨[.out 0 (.z 0), .out 0 (.z 1)], [], [(.z 1, .z 0)], []⟩, ⟨[.cx 0], [.cx 1], [], []⟩,
    ⟨[.cx 1], [.out 0 (.f 0)], [], []⟩]
  Fs := [.nm 0]

open ContextCalculus.CBAlg.FrontCheck in
theorem nv_frontOKE : frontOKE nvF = true := by decide +kernel

open ContextCalculus.CBAlg.FrontCheck in
theorem nv_front_entailsE : EntailsE nvF.OE 0 0 ↔ DEntailsE nvF.fi.S.toList nvF.Fs 0 0 :=
  front_entailsE nv_frontOKE (by decide) (by decide)

open ContextCalculus.CBAlg.FrontCheck in
/-- `C` (0), the marker `P` (1) for `∃T.C`. -/
def nvT : FInT (Fin 1) (Fin 2) (Fin 1) where
  fi := { S := #[]
          O := #[⟨[.cn 0 (.z 0), .out 0 (.z 0)], [.cx 1]⟩]
          psi := fun c => if c = 1 then some (.ex (.nm 0) (.atom 0)) else none
          owner := fun _ => none
          shint := #[[]]
          chint := #[]
          fuel := 4 }
  OE := [⟨[.cn 0 (.z 0), .out 0 (.z 0)], [.cx 1], [], []⟩, ⟨[.cn 1 (.z 0), .out 0 (.z 0)], [.cx 1], [], []⟩]
  Fs := []
  Ts := [0]

open ContextCalculus.CBAlg.FrontCheck in
theorem nv_frontOKT : frontOKT nvT = true := by decide +kernel

open ContextCalculus.CBAlg.FrontCheck ContextCalculus.CBAlg.FrontTrans in
theorem nv_admX : ∀ oc ∈ efree nvT, AdmX (· ∈ nvT.Ts) (efree nvT) oc :=
  fun oc hoc => by
    obtain ⟨L, hL, ha⟩ := (okT_of nvT nv_frontOKT).adm oc hoc
    refine admX_mono (L := oc :: L) ?_ (admB_sound List.mem_cons_self ha)
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hoc
    · exact hL c hc

open ContextCalculus.CBAlg.FrontCheck in
theorem nv_front_entailsT : EntailsE nvT.OE 0 0 ↔ DEntailsT nvT.fi.S.toList nvT.Fs nvT.Ts 0 0 :=
  front_entailsT nv_frontOKT (by decide) (by decide)

end ContextCalculus.CBAlg.CheckE.NV
