import ContextCalculus.KoncludeHT.KPrio

/-!
# Non-vacuity of the priority theorems

* `oB1_shiq`: the paper example `C ⊑ ≥2 R.C ⊓ ∃Q.C`, `Q ⊑ R` is in the SHIQ
  fragment, so `kprio_subsumption_owl` applies to it (`kprio_b1`).
* On the absorbed form `tK` of the same TBox (the terminology of
  `KLoop.lean`), the priority search terminates from `{C}` (`kprio_tK_acc`),
  while the test-only search without priorities does not (`kNext_not_acc`);
  and the guarded generating step is enabled at the root once its label is
  saturated (`kprio_tK_gen`), so the guards do not make the relation empty.
-/

namespace ContextCalculus.KoncludeHT

open QS KLoopEx

/-- `C ⊑ ≥2 R.C ⊓ ∃Q.C`, `Q ⊑ R`. -/
def oB1 : XTBox := ⟨[⟨.atom 0, .and (.atLeast 2 rR (.atom 0)) (.some rQ (.atom 0))⟩], [⟨rQ, rR⟩], [], []⟩

theorem oB1_shiq : oB1.ShiqFrag := by
  refine ⟨rfl, ?_⟩
  intro g hg d _
  simp only [oB1, List.mem_singleton] at hg
  subst hg
  refine ⟨?_, fun n r c _ R hR => by simp [xtop, oB1] at hR⟩
  rcases d <;> simp_all [XS.Shiq, XC.xsubs, XC.variants, oB1]

theorem kprio_b1 {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) (a b : Nat) :
    WellFounded (fun S' S => QAll (xtop oB1) (xcl (xtop oB1) [.atom a, .atom b]) S ∧
      KPNext (kB (xtop oB1)) (xtop oB1) (xcl (xtop oB1) [.atom a, .atom b]) S S') ∧
    (KPCloses (kB (xtop oB1)) (xtop oB1) (xcl (xtop oB1) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (oB1.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) :=
  kprio_subsumption_owl hcn hrn hinm oB1_shiq a b

/-- The closure of `tK`. -/
def clK : List XS := [sC, sGe, sEx]

theorem clK_closed : XClosed tK clK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro s hs; simp only [clK, List.mem_cons, List.not_mem_nil, or_false] at hs
       rcases hs with rfl | rfl | rfl <;>
         simp [sC, sGe, sEx, XS.notPart, XS.andParts, XS.orParts, XS.allFiller, XS.atMostPart,
           XS.genPart, XS.exFiller, XS.atLeastPart, clK, tK, rR, rQ])
    | (intro ρ hρ; simp [tK] at hρ; rcases hρ with rfl | rfl <;> simp [clK])

/-- **The priority search terminates on the paper example** (contrast:
`kNext_not_acc`). -/
theorem kprio_tK_acc : Acc (fun S' S => QAll tK clK S ∧ KPNext (kB tK) tK clK S S') (QS.init {sC}) :=
  (pnext_wellFounded (kB_anc _) clK_closed).apply _

/-- The root after the two terminology rules. -/
def sRoot : QS := ((QS.init {sC}).addLabel [] sGe).addLabel [] sEx

theorem sRoot_label (v : QNode) : sRoot.label v = if v = [] then {sEx, sGe, sC} else ∅ := by
  by_cases h : v = [] <;> simp [sRoot, QS.addLabel, QS.init, h]

theorem sRoot_alive : sRoot.alive = {[]} := rfl

theorem sRoot_mem {x : QNode} {s : XS} (hx : x ∈ sRoot.alive) (hs : s ∈ sRoot.label x) :
    s = sEx ∨ s = sGe ∨ s = sC := by
  simp only [sRoot_alive, Finset.mem_singleton] at hx; subst hx
  simpa [sRoot_label] using hs

theorem sRoot_noPL : ¬ ∃ Gs, PLStep (kB tK) tK clK sRoot Gs := by
  rintro ⟨Gs, h⟩
  cases h with
  | not hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.notPart, sEx, sGe, sC] at hp
  | and hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.andParts, sEx, sGe, sC] at hp
  | and₂ hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.andParts, sEx, sGe, sC] at hp
  | or hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.orParts, sEx, sGe, sC] at hp
  | all hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.allFiller, sEx, sGe, sC] at hp
  | allTrans hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.allFiller, sEx, sGe, sC] at hp
  | choose hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.atMostPart, sEx, sGe, sC] at hp
  | merge hx _ hs hp =>
      rcases sRoot_mem hx hs with rfl | rfl | rfl <;> simp [XS.atMostPart, sEx, sGe, sC] at hp
  | domain _ _ hδ => simp [tK] at hδ
  | rule hx _ hρ _ hn =>
      simp only [sRoot_alive, Finset.mem_singleton] at hx; subst hx
      simp only [tK, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> simp [sRoot_label] at hn

theorem sRoot_noClash : ¬ sRoot.Clash tK.rias := by
  rintro ⟨x, hx, h⟩
  simp only [sRoot_alive, Finset.mem_singleton] at hx; subst hx
  simp [sRoot_label, sC, sGe, sEx, XS.atMostPart, QS.Neq, sRoot, QS.addLabel, QS.init] at h

/-- **The guarded generating step is enabled**: `≥2 R.C` at the saturated
root. -/
theorem kprio_tK_gen : ∃ Gs, KPStep (kB tK) tK clK sRoot Gs := by
  refine ⟨_, KPStep.gen_old (x := []) (s := sGe) (n := 2) (r := rR) (f := sC) sRoot_noClash sRoot_noPL ?_ ?_ ?_ ?_
    (by rfl) ?_ ?_⟩
  · intro v hv hne; exact absurd (List.prefix_nil.1 hv) hne
  · simp [sRoot_alive]
  · rintro ⟨z, hz, w, -, -, hz0, -⟩; exact hz0 (List.prefix_nil.1 hz)
  · simp [sRoot_label]
  · rintro ⟨zs, -, hlen, hall, -⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∈ zs := List.exists_mem_of_length_pos (by omega)
    obtain ⟨-, hza, ⟨k, rfl, -⟩ | ⟨k, he, -⟩⟩ := (hall z hz).1
    · simp [sRoot_alive] at hza
    · simp at he
  · intro v hv
    obtain ⟨i, _, rfl⟩ := QS.genPos_mem.1 hv
    simp [sRoot, QS.addLabel, QS.init]

/-- The root after the first terminology rule only (`C → ∃Q.C` pending). -/
def sPend : QS := (QS.init {sC}).addLabel [] sGe

theorem sPend_label (v : QNode) : sPend.label v = if v = [] then {sGe, sC} else ∅ := by
  by_cases h : v = [] <;> simp [sPend, QS.addLabel, QS.init, h]

theorem sPend_alive : sPend.alive = {[]} := rfl

/-- **The scheduler guard is weaker than the eighth pass's guard**: at the
root of `sPend` a non-generating rule (`C → ∃Q.C`) is still pending, and the
generating step for `≥2 R.C` is a step of the priority search all the same
(the root has no ancestors, so its guard holds). -/
theorem kprio_pending_gen :
    (∃ Gs, PLStep (kB tK) tK clK sPend Gs) ∧ ∃ Gs, KPStep (kB tK) tK clK sPend Gs := by
  refine ⟨⟨_, PLStep.rule (x := []) (ρ := ⟨[sC], sEx⟩) (by simp [sPend_alive]) ?_ (by simp [tK])
    (by simp [sPend_label]) (by simp [sPend_label, sEx, sGe, sC])⟩, ?_⟩
  · rintro ⟨z, hz, hne, -⟩; exact hne (List.prefix_nil.1 hz)
  refine ⟨_, KPStep.gen (x := []) (s := sGe) (n := 2) (r := rR) (f := sC) ?_ ?_ ?_ ?_
    (by simp [sPend_label]) (by rfl) ?_ ?_⟩
  · rintro ⟨x, hx, h⟩
    simp only [sPend_alive, Finset.mem_singleton] at hx; subst hx
    simp [sPend_label, sC, sGe, XS.atMostPart, QS.Neq, sPend, QS.addLabel, QS.init] at h
  · intro v hv hne; exact absurd (List.prefix_nil.1 hv) hne
  · simp [sPend_alive]
  · rintro ⟨z, hz, w, -, -, hz0, -⟩; exact hz0 (List.prefix_nil.1 hz)
  · rintro ⟨zs, -, hlen, hall, -⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∈ zs := List.exists_mem_of_length_pos (by omega)
    obtain ⟨-, hza, ⟨k, rfl, -⟩ | ⟨k, he, -⟩⟩ := (hall z hz).1
    · simp [sPend_alive] at hza
    · simp at he
  · intro v hv
    obtain ⟨i, _, rfl⟩ := QS.genPos_mem.1 hv
    simp [sPend, QS.addLabel, QS.init]

end ContextCalculus.KoncludeHT
