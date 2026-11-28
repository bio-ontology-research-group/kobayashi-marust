import ContextCalculus.CBAlg.PosNomForest
import ContextCalculus.CBAlg.GroundProc

/-!
# Non-vacuity of `PosNomForest`

`nv_ground_uni`: a closed ground state in which **two** roots carry the
nominal name `0` of individual `0` (facts `0(o₀)`, `0(o₁)`, the pattern of
`ClassAssertion({o₀}, o₁)`): every hypothesis of `ground_complete_uni`
holds, `SyncOK.root` with a second element in the nominal (`o₁`), and the
theorem yields a name-uniform model in which both roots are in `nom 0`.

`nv_sync_fails`: with the extra fact `1(o₁)` the same state shape violates
`SyncOK.root` (the roots disagree on name `1`), so the hypothesis is not
implied by the closure conditions; the engine repairs this case with Eq in
the ground context (`o₁ ≈ o₀`), which this Lean model does not have.
-/

namespace ContextCalculus.CBAlg.NVPosNomForest

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Ground ContextCalculus.CBAlg.PosNomForest
  ContextCalculus.PropRes

abbrev GAx := GA Unit (Fin 2) Unit (Fin 2)

/-- The facts `0(o₀)`, `0(o₁)` (and optionally `1(o₁)`). -/
abbrev facts (extra : Bool) : List GAx :=
  [.c 0 (.i 0), .c 0 (.i 1)] ++ (if extra then [.c 1 (.i 1)] else [])

abbrev gst (extra : Bool) : GState Unit (Fin 2) Unit (Fin 2) Empty :=
  ⟨((facts extra).map unitG).toFinset, fun _ _ => none⟩

abbrev stE : CState Unit (Fin 2) Unit Empty := ⟨fun e => e.elim, fun e => e.elim, fun e => e.elim⟩

noncomputable abbrev rkG : GAx → ℕ := fun a => (Fintype.equivFin GAx a).val

theorem rkG_inj : Function.Injective rkG :=
  fun a b h => (Fintype.equivFin GAx).injective (Fin.val_injective h)

abbrev ordG : GAx → GAx → Prop := fun _ _ => False

theorem closedGr (extra : Bool) :
    ClosedGr ([] : List (OClause Unit (Fin 2) Unit)) (facts extra) stE (fun e => e.elim)
      (gst extra) ordG where
  abox _ ha := subG_self (List.mem_toFinset.2 (List.mem_map.2 ⟨_, ha, rfl⟩))
  hyper o oc hoc := by simp at hoc
  succ c hc o i a ha hmax := by
    have hc' : c ∈ ((facts extra).map unitG) := by simpa using hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc'
    have : a = b := by simpa [unitG] using hmax.1
    subst this
    have hF : ∀ x ∈ facts extra, isFG o i x = false := by cases extra <;> simp [isFG]
    rw [hF a hb] at ha
    cases ha
  offer c hc o B hmax i v hs := by simp at hs
  pred o i v hs := by simp at hs
  coreFact o i v hs := by simp at hs

theorem shapeGr : ShapeGr (gst false) ordG rkG where
  body c hc := by
    have hc' : c ∈ ((facts false).map unitG) := by simpa using hc
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc'
    rfl
  noBot := by simp [unitG, PClause.bot]
  irrefl _ h := h
  rkInj := rkG_inj
  ordOK _ _ _ _ _ _ h := h.elim

theorem closedG : ClosedG ([] : List (OClause Unit (Fin 2) Unit)) stE (fun e => e.elim) where
  core v := v.elim
  hyper v := v.elim
  succ u := u.elim
  rsucc u := u.elim
  pred u := u.elim
  coreFact u := u.elim

theorem shapeT : ShapeT stE (fun e => e.elim) (fun e => e.elim) (fun _ => False) where
  tgt u := u.elim
  bodyV v := v.elim
  coreV v := v.elim
  irrefl v := v.elim
  rkInj v := v.elim
  ordOK v := v.elim
  lower v := v.elim

/-- The true atoms of the candidate model are the facts. -/
theorem jr_iff (a : GAx) : Jr (gst false) rkG a ↔ a ∈ facts false := by
  constructor
  · intro h
    obtain ⟨c, hc, hmax, -, -⟩ := jr_supp shapeGr h
    have hc' : c ∈ ((facts false).map unitG) := by simpa using hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc'
    have : a = b := by simpa [unitG] using hmax.1
    subst this; exact hb
  · intro h
    exact jr_unit shapeGr (subG_self (List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩)))

theorem syncOK : SyncOK stE (fun e => e.elim) (viewG (Jr (gst false) rkG)) (fun _ => False)
    (fun _ : Fin 2 => (0 : Fin 2)) [0] where
  root o ho o' _ B := by
    simp only [List.mem_singleton] at ho
    subst ho
    show Jr _ _ _ ↔ Jr _ _ _
    rw [jr_iff, jr_iff]
    fin_cases o' <;> fin_cases B <;> simp
  rootSucc o _ o' i h := by
    exfalso
    have := (jr_iff _).1 h
    simp at this
  ctx _ _ _ u := u.elim

/-- **`ground_complete_uni` applies with two roots in one nominal.** -/
theorem nv_ground_uni :
    ∃ (D : Type) (I : Interp Unit (Fin 2) Unit D) (ind : Fin 2 → D),
      ModelA I ind [] (facts false) ∧ AUniC (fun _ : Fin 2 => (0 : Fin 2)) [0] I ∧
      I.conc 0 (ind 0) ∧ I.conc 0 (ind 1) := by
  obtain ⟨D, I, ind, hM, hu⟩ := ground_complete_uni (closedGr false) shapeGr closedG shapeT
    (fun _ _ _ h => by simp at h) (by simp) (by simp [IndAtom]) syncOK
  exact ⟨D, I, ind, hM, hu, hM.2 (.c 0 (.i 0)) (by simp), hM.2 (.c 0 (.i 1)) (by simp)⟩

/-- **`SyncOK` is not implied by closure**: with `1(o₁)` the roots `o₀`,
`o₁` share the nominal name but not name `1`. -/
theorem nv_sync_fails {rk' : GAx → ℕ} (hsh : ShapeGr (gst true) ordG rk') :
    ¬ SyncOK stE (fun e => e.elim) (viewG (Jr (gst true) rk')) (fun _ => False)
      (fun _ : Fin 2 => (0 : Fin 2)) [0] := by
  intro hs
  have h0 : Jr (gst true) rk' (.c 0 (.i 1)) := jr_unit hsh (subG_self (by simp))
  have h1 : Jr (gst true) rk' (.c 1 (.i 1)) := jr_unit hsh (subG_self (by simp))
  have h2 := (hs.root 0 (by simp) 1 h0 1).1 h1
  obtain ⟨c, hc, hmax, -, -⟩ := jr_supp hsh h2
  have hc' : c ∈ ((facts true).map unitG) := by simpa using hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc'
  have : (GA.c 1 (GT.i 0) : GAx) = b := by simpa [unitG] using hmax.1
  subst this
  simp at hb

end ContextCalculus.CBAlg.NVPosNomForest
