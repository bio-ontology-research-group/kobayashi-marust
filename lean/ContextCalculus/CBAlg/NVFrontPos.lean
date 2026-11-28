import ContextCalculus.CBAlg.FrontPos
import ContextCalculus.CBAlg.NVPredK
import ContextCalculus.CBAlg.NVSoundB

/-!
# Non-vacuity of the bundled positive route (`PredK.PosRunOK`, `FrontPos`)

* `nv_posRunOK`: the instance of `NVPredK` (two roots, the ground fact
  `→ {o}(o)` in both elements and the ground context) as a bundled run state
  meeting every field of `PosRunOK`.
* `nv_posRun_entails`: `posRun_entails_iff` on it: the query context reads
  `A ⊑ D` off `→ D(x)`, and the subsumption is entailed.
* `nv_pos_entails`: the source-level frontend on a source with a positive
  nominal: `A ⊑ ∃r.{o}`, `∃r.{o} ⊑ B` entails `A ⊑ B` (through
  `pos_entails_iff`, the clause side being `EntailsNom`).
-/

namespace ContextCalculus.CBAlg.NVFrontPos

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.SoundB ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.NVGroundReal ContextCalculus.CBAlg.NVPredK

def nvR : PosRun Unit (Fin 3) Unit Unit Bool :=
  ⟨r, VB, fun _ => 0, fun _ => none, SE2, Sr2, fun _ => ∅, NVGroundReal.lt, NVGroundReal.lt,
    fun _ _ => 0, fun _ => False, fun B _ => B = 0⟩

theorem nv_posRunOK : PosRunOK O (fun _ => (0 : Fin 3)) nvR := by
  have h := nv_realOK
  exact
  { hVr := fun _ _ => Iff.rfl
    hdep := fun _ _ _ h => by simp [nvR] at h
    hirr := fun _ _ h => h
    hirrr := fun _ _ h => h
    hroot := fun e _ => ⟨good2 e, fun B o => by cases e <;> simp [nvR, VB]⟩
    hV := fun _ _ _ h => by simp [nvR] at h
    hinj := fun _ _ _ h => by simp [nvR] at h
    htm := fun _ _ _ h => by simp [nvR] at h
    hord := fun _ _ _ _ _ _ _ h => False.elim h
    hbody := fun _ _ _ h => by simp [nvR] at h
    hcl := fun _ _ _ h => by simp [nvR] at h
    hps := nv_hps
    hcore := fun _ _ _ h => by simp [nvR] at h
    hdel := fun _ _ _ h => by simp [nvR] at h
    hpar := fun e i _ hF => absurd hF (by
      rintro ⟨a, ha, hV⟩
      cases e <;> simp only [nvR, r, VB] at hV <;> (try rcases hV with h | h | h) <;>
        simp_all [LA.isF])
    hgc := fun _ _ => Iff.rfl
    hrootC := h.rootC
    hrootRo := h.rootRo
    hrootRi := h.rootRi
    hindInj := h.indInj
    hchildNR := h.childNR
    hnomExact := h.nomExact
    hnonRoot := h.nonRoot
    hloc := nv_hloc
    hrs := nv_hrs
    hhy := nv_hhy
    hrp := nv_hrp
    hneq := fun _ _ h => h.elim
    hgs := nv_hgs }

theorem sound2 : ∀ c ∈ SE2 false, ValidB O (fun _ => (0 : Fin 3)) {x1} c := by
  intro c hc
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact nomSelf_validB (O := O) (nom := fun _ => (0 : Fin 3)) ()
  · exact NVSoundB.sound_false c hc

/-- `posRun_entails_iff` on the bundled instance: `A ⊑ D` is read off and
entailed. -/
theorem nv_posRun_entails :
    ((∃ c ∈ SE2 false, c.neg ⊆ {x1} ∧ c.pos ⊆ {x2}) ↔
      EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 2) ∧
      EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 2 := by
  have hO : ∀ oc ∈ O, RShape oc := fun c hc => by
    simp only [O, List.mem_singleton] at hc; subst hc; exact rshape_oc
  have hh := posRun_entails_iff (R := nvR) (e0 := false) (Q := 1) (B := 2) hO nv_posRunOK rfl
    (show VB false x1 from Or.inl rfl) sound2 (by
      intro c hc hm
      simp only [nvR, SE2, NVGroundReal.SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp_all [MaxA])
  exact ⟨hh, hh.1 ⟨⟨∅, {x2}⟩, by show (⟨∅, {x2}⟩ : PClause XBr) ∈ SE2 false; simp [SE2, NVGroundReal.SE], by simp, by simp⟩⟩

/-! ## The source-level frontend on a positive nominal -/

open Front FrontPos

/-- `A ⊑ ∃r.{o}`, `∃r.{o} ⊑ B` (class names `0 = A`, `1 = B`, `2 = {o}`). -/
def Opos : List (Axiom (Fin 3) Unit) :=
  [.sub (.atom 0) (.ex (.name ()) (.atom 2)), .sub (.ex (.name ()) (.atom 2)) (.atom 1)]

theorem nv_pos_entails : SEntailsP (fun _ : Unit => (2 : Fin 3)) Opos 0 1 := by
  intro D I ind hI d hA
  have h1 := hI.1 _ (List.mem_cons_self ..) d hA
  have h2 := hI.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d
  simp only [gext] at h1 h2
  exact h2 h1

end ContextCalculus.CBAlg.NVFrontPos
