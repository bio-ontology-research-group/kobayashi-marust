import ContextCalculus.KoncludeHT.QModel
import ContextCalculus.KoncludeHT.XOWLLink

/-!
# SHIQ answers against OWL semantics

* `xtop_complete` — the TOP encoding of a TBox axiomatises it.
* `shiq_sat_of_final`, `shiq_nonsubsumption` — a finished clash-free SHIQ
  graph proves its root label satisfiable and refutes every named class
  absent from its root label.
* `owl_shiq_nonsubsumption` — the same against OWL 2 direct semantics.

Together with `owl_x_subsumption` this makes both directions of a published
SHIQ subsumption verdict correct: a pair is published only after a closed
`A ⊓ ¬B` test, and refuted only by a finished graph.
-/

namespace ContextCalculus.KoncludeHT

theorem xtop_complete (O : XTBox) :
    ∀ (D : Type) (I : XInterp D), I.modelsPosTerm (xtop O) → I.modelsTBox O := by
  intro D I hI
  refine ⟨?_, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩
  intro g hg x hx
  have := hI.1 _ (List.mem_map.2 ⟨g, hg, rfl⟩) (by intro t ht; simp at ht) x (by simp)
  simp only [XInterp.satS_pos, XInterp.sat] at this
  exact this.resolve_left (not_not.2 hx)

variable {G : QGraph}

theorem shiq_sat_of_final {O : XTBox} (hG : QFinal (xtop O) G) (hch : O.chains = []) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satS s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : XS) ∈ G.label []) :=
  qmodel_of_final hG (by simp [xtop, hch]) (xtop_complete O)

/-- **Non-subsumption read-off for SHIQ.** -/
theorem shiq_nonsubsumption {O : XTBox} (hG : QFinal (xtop O) G) (hch : O.chains = [])
    {a b : Nat} (ha : (⟨.atom a, false⟩ : XS) ∈ G.label [])
    (hb : (⟨.atom b, false⟩ : XS) ∉ G.label []) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, I.sat (.atom a) x ∧ ¬ I.sat (.atom b) x := by
  obtain ⟨D, I, hO, x, hx, hat⟩ := shiq_sat_of_final hG hch
  exact ⟨D, I, hO, x, by simpa using hx _ ha, fun h => hb ((hat b).1 h)⟩

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

open Classical in
noncomputable def xtoOWLInterp {D : Type} (I : XInterp D) (x₀ : D) :
    OWL.Interp OWL.DatatypeMap.trivial D where
  cls iri y := ∃ a, cn a = iri ∧ I.atom a y
  role iri y z := ∃ n, rn n = iri ∧ I.role n y z
  ind
    | .named iri => if h : ∃ i, inm i = iri then I.ind h.choose else x₀
    | .anon _ => x₀
  dprop _ _ _ := False
  dtype _ _ := False

include hcn hrn hinm in
theorem xtoOWLInterp_ofOWL {D : Type} (I : XInterp D) (x₀ : D) :
    xofOWL (cn := cn) (rn := rn) (inm := inm) (xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀)
      = I := by
  cases I with
  | mk atom role ind =>
    simp only [xofOWL, xtoOWLInterp, XInterp.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext a y; apply propext
      constructor
      · rintro ⟨a', h, hy⟩; rw [hcn h] at hy; exact hy
      · intro h; exact ⟨a, rfl, h⟩
    · funext n y z; apply propext
      constructor
      · rintro ⟨n', h, hy⟩; rw [hrn h] at hy; exact hy
      · intro h; exact ⟨n, rfl, h⟩
    · funext i
      have h : ∃ j, inm j = inm i := ⟨i, rfl⟩
      rw [dif_pos h, hinm h.choose_spec]

include hcn hrn hinm in
theorem xtoOWL_model {O : XTBox} {D : Type} (I : XInterp D) (x₀ : D) (hI : I.modelsTBox O) :
    OWL.Model (O.toOWL cn rn inm ⟨[], [], []⟩) (xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀) := by
  set J := xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀
  have hJ := xtoOWLInterp_ofOWL hcn hrn hinm I x₀
  have hsat := fun c y => xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J c y
  have hrel := fun r y z => xofOWL_rel (cn := cn) (rn := rn) (inm := inm) J r y z
  have hword := fun w y z => xofOWL_word (cn := cn) (rn := rn) (inm := inm) J w y z
  rw [hJ] at hsat hrel hword
  intro ax hax
  simp only [XTBox.toOWL, List.mem_append, List.mem_map, List.not_mem_nil, false_and,
    exists_false, or_false] at hax
  rcases hax with ((⟨g, hg, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨ch, hch, rfl⟩
  · simp only [OWL.Interp.sat]
    intro y hy; rw [← hsat] at hy ⊢; exact hI.1 g hg y hy
  · simp only [OWL.Interp.sat]
    rintro y z ⟨w, hyw, hwz⟩
    simp [OWL.Interp.chain] at hwz; subst hwz
    rw [← hrel] at hyw ⊢; exact hI.2.1 a ha y w hyw
  · simp only [OWL.Interp.sat, OWL.Interp.prop]
    rintro y z w ⟨n₁, h₁, hyz⟩ ⟨n₂, h₂, hzw⟩
    rw [hrn h₁] at hyz; rw [hrn h₂] at hzw
    exact ⟨n, rfl, hI.2.2.1 n hn y z w hyz hzw⟩
  · simp only [OWL.Interp.sat]
    intro y z hyz
    rw [← hword] at hyz; rw [← hrel]
    exact hI.2.2.2 ch hch y z hyz

include hcn hrn hinm in
/-- **Non-subsumption read-off for SHIQ against OWL semantics.** -/
theorem owl_shiq_nonsubsumption {O : XTBox} (hG : QFinal (xtop O) G) (hch : O.chains = [])
    {a b : Nat} (ha : (⟨.atom a, false⟩ : XS) ∈ G.label [])
    (hb : (⟨.atom b, false⟩ : XS) ∉ G.label []) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  intro hent
  obtain ⟨D, I, hO, x, hxa, hxb⟩ := shiq_nonsubsumption hG hch ha hb
  have hm := xtoOWL_model hcn hrn hinm I x hO
  have := @hent OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hxa⟩
  obtain ⟨b', hb', hxb'⟩ := this
  rw [hcn hb'] at hxb'
  exact hxb hxb'

end ToOWL

end ContextCalculus.KoncludeHT
