import ContextCalculus.KoncludeHT.NModel
import ContextCalculus.KoncludeHT.QClassify

/-!
# SHOIQ + Self with ABoxes against OWL semantics

A model of an `XTBox` and an `XABox` is an OWL model of their translation
(`xtoOWL_modelA`), so a finished SHOIQ + Self graph (`NFinal`) over the TOP
encoding certifies OWL consistency of TBox plus ABox
(`owl_shoiq_consistent`) and every non-subsumption it shows at an unblocked
node (`owl_shoiq_nonsubsumption`).
-/

namespace ContextCalculus.KoncludeHT

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem xtoOWL_modelA {O : XTBox} {A : XABox} {D : Type} (I : XInterp D) (x₀ : D)
    (hI : I.modelsTBox O) (hA : I.modelsABox A) :
    OWL.Model (O.toOWL cn rn inm A) (xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀) := by
  set J := xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀
  have hJ := xtoOWLInterp_ofOWL hcn hrn hinm I x₀
  have hsat := fun c y => xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J c y
  have hrel := fun r y z => xofOWL_rel (cn := cn) (rn := rn) (inm := inm) J r y z
  have hword := fun w y z => xofOWL_word (cn := cn) (rn := rn) (inm := inm) J w y z
  rw [hJ] at hsat hrel hword
  have hind : ∀ i, J.ind (.named (inm i)) = I.ind i := by
    intro i
    have := congrArg (fun K : XInterp D => K.ind i) hJ
    simpa [xofOWL] using this
  intro ax hax
  simp only [XTBox.toOWL, List.mem_append, List.mem_map] at hax
  rcases hax with (((((⟨g, hg, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨ch, hch, rfl⟩) |
    ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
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
  · simp only [OWL.Interp.sat]
    rw [← hsat, hind]; exact hA.1 p hp
  · simp only [OWL.Interp.sat]
    rw [← hrel, hind, hind]; exact hA.2.1 p hp
  · simp only [OWL.Interp.sat, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    rw [hind, hind]; exact hA.2.2 p hp

variable {T : XTerm} {G : NGraph}

include hcn hrn hinm in
/-- **Consistency of TBox plus ABox from a finished SHOIQ + Self graph.** -/
theorem owl_shoiq_consistent {O : XTBox} {A : XABox} (hG : NFinal (xtop O) G)
    (hch : O.chains = [])
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ G.label (G.ind p.1))
    (hroles : ∀ p ∈ A.roles, p.1 ∈ G.lat (G.ind p.2.1) (G.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, G.ind p.1 ≠ G.ind p.2) :
    ¬ OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro hinc
  obtain ⟨D, I, hO, hA, hx⟩ := nmodel_of_final hG hch (xtop_complete O) htypes hroles hdiff
  have hi := (hG.ind_node 0)
  obtain ⟨d, -⟩ := hx _ hi.1 (hG.nom_unb _ hi.1 hi.2)
  exact @hinc OWL.DatatypeMap.trivial D ⟨d⟩ _ (xtoOWL_modelA hcn hrn hinm I d hO hA)

include hcn hrn hinm in
/-- **Non-subsumption read off a finished SHOIQ + Self graph, against OWL.** -/
theorem owl_shoiq_nonsubsumption {O : XTBox} {A : XABox} (hG : NFinal (xtop O) G)
    (hch : O.chains = [])
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ G.label (G.ind p.1))
    (hroles : ∀ p ∈ A.roles, p.1 ∈ G.lat (G.ind p.2.1) (G.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, G.ind p.1 ≠ G.ind p.2)
    {x : QNode} (hx : x ∈ G.nodes) (hxb : ¬ G.blk x) {a b : Nat}
    (ha : (⟨.atom a, false⟩ : XS) ∈ G.label x) (hb : (⟨.atom b, false⟩ : XS) ∉ G.label x) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) := by
  intro hent
  obtain ⟨D, I, hO, hA, hmod⟩ := nmodel_of_final hG hch (xtop_complete O) htypes hroles hdiff
  obtain ⟨d, -, hat⟩ := hmod x hx hxb
  have hm := xtoOWL_modelA hcn hrn hinm I d hO hA
  obtain ⟨b', hb', hdb⟩ := @hent OWL.DatatypeMap.trivial D ⟨d⟩ _ hm d ⟨a, rfl, (hat a).2 ha⟩
  rw [hcn hb'] at hdb
  exact hb ((hat b).1 hdb)

end ToOWL

end ContextCalculus.KoncludeHT
