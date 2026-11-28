import ContextCalculus.KoncludeHT.Main
import ContextCalculus.OWL.Semantics

/-!
# Link to the OWL 2 direct semantics

The source TBoxes of the Konclude-port model translate into OWL ontologies
(`TBox.toOWL`) under injective naming functions for classes and roles.  The
translation preserves and reflects subsumption, unsatisfiability and
consistency with respect to `ContextCalculus.OWL.Semantics`
(`owl_entailsSub_iff`, `owl_unsat_iff`, `owl_inconsistent_iff`).  With it the
classification theorem of `Main` is stated against OWL semantics
(`owl_bridge_classification_exact`).
-/

namespace ContextCalculus.KoncludeHT

open ContextCalculus.OWL (IRI)

variable (cn rn : Nat → IRI)

def Role.toOWL (r : Role) : OWL.ObjProp :=
  if r.inv then .inv (rn r.name) else .named (rn r.name)

def Concept.toOWL : Concept → OWL.ClassExpr
  | .top => .thing
  | .bottom => .nothing
  | .atom a => .cls (cn a)
  | .not c => .not c.toOWL
  | .and c d => .and [c.toOWL, d.toOWL]
  | .or c d => .or [c.toOWL, d.toOWL]
  | .some r c => .some (r.toOWL rn) c.toOWL
  | .all r c => .all (r.toOWL rn) c.toOWL

def TBox.toOWL (O : TBox) : OWL.Ontology where
  axioms :=
    O.gcis.map (fun g => .subClassOf (g.lhs.toOWL cn rn) (g.rhs.toOWL cn rn)) ++
    O.rias.map (fun a => .subObjectPropertyOf [a.sub.toOWL rn] (a.sup.toOWL rn)) ++
    O.trans.map (fun n => .transitive (.named (rn n)))

section Agreement

variable {cn rn}
variable {Dm : OWL.DatatypeMap} {Domain : Type} (J : OWL.Interp Dm Domain)

/-- The Konclude-model interpretation read off an OWL interpretation. -/
def ofOWL : Interp Domain where
  atom a := J.cls (cn a)
  role n := J.role (rn n)

theorem ofOWL_rel (r : Role) (x y : Domain) :
    (ofOWL (cn := cn) (rn := rn) J).rel r x y ↔ J.prop (r.toOWL rn) x y := by
  rcases r with ⟨n, b⟩
  cases b <;> simp [Interp.rel, ofOWL, Role.toOWL, OWL.Interp.prop]

theorem ofOWL_sat (c : Concept) (x : Domain) :
    (ofOWL (cn := cn) (rn := rn) J).sat c x ↔ J.ext (c.toOWL cn rn) x := by
  induction c generalizing x with
  | top => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext]
  | bottom => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext]
  | atom a => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ofOWL]
  | not c ih => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ih]
  | and c d ihc ihd => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ihc, ihd]
  | or c d ihc ihd => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ihc, ihd]
  | some r c ih => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ih, ofOWL_rel]
  | all r c ih => simp [Interp.sat, Concept.toOWL, OWL.Interp.ext, ih, ofOWL_rel]

theorem ofOWL_models {O : TBox} (h : OWL.Model (O.toOWL cn rn) J) :
    (ofOWL (cn := cn) (rn := rn) J).modelsTBox O := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg x hx
    have := h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
    simp only [OWL.Interp.sat] at this
    rw [ofOWL_sat] at hx ⊢
    exact this x hx
  · intro a ha x y hxy
    have := h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
    simp only [OWL.Interp.sat] at this
    rw [ofOWL_rel] at hxy ⊢
    exact this x y ⟨y, hxy, by simp [OWL.Interp.chain]⟩
  · intro n hn x y z h1 h2
    have := h _ (List.mem_append_right _ (List.mem_map.2 ⟨n, hn, rfl⟩))
    simp only [OWL.Interp.sat, OWL.Interp.prop] at this
    exact this x y z h1 h2

end Agreement

section Converse

variable {cn rn}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn)

/-- The OWL interpretation of a Konclude-model interpretation (injective
names; every other IRI is empty). -/
def toOWLInterp {D : Type} (I : Interp D) (x₀ : D) : OWL.Interp OWL.DatatypeMap.trivial D where
  cls iri y := ∃ a, cn a = iri ∧ I.atom a y
  role iri y z := ∃ n, rn n = iri ∧ I.role n y z
  ind _ := x₀
  dprop _ _ _ := False
  dtype _ _ := False

include hcn hrn in
theorem toOWLInterp_ofOWL {D : Type} (I : Interp D) (x₀ : D) :
    ofOWL (cn := cn) (rn := rn) (toOWLInterp (cn := cn) (rn := rn) I x₀) = I := by
  cases I with
  | mk atom role =>
    simp only [ofOWL, toOWLInterp, Interp.mk.injEq]
    constructor
    · funext a y
      apply propext
      constructor
      · rintro ⟨a', h, hy⟩; rw [hcn h] at hy; exact hy
      · intro h; exact ⟨a, rfl, h⟩
    · funext n y z
      apply propext
      constructor
      · rintro ⟨n', h, hy⟩; rw [hrn h] at hy; exact hy
      · intro h; exact ⟨n, rfl, h⟩

include hcn hrn in
theorem toOWLInterp_model {O : TBox} {D : Type} (I : Interp D) (x₀ : D) (hI : I.modelsTBox O) :
    OWL.Model (O.toOWL cn rn) (toOWLInterp (cn := cn) (rn := rn) I x₀) := by
  have hsat := fun c y => ofOWL_sat (cn := cn) (rn := rn) (toOWLInterp (cn := cn) (rn := rn) I x₀) c y
  have hrel := fun r y z => ofOWL_rel (cn := cn) (rn := rn) (toOWLInterp (cn := cn) (rn := rn) I x₀) r y z
  rw [toOWLInterp_ofOWL hcn hrn] at hsat hrel
  intro ax hax
  simp only [TBox.toOWL, List.mem_append, List.mem_map] at hax
  rcases hax with (⟨g, hg, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨n, hn, rfl⟩
  · simp only [OWL.Interp.sat]
    intro y hy
    rw [← hsat] at hy ⊢
    exact hI.1 g hg y hy
  · simp only [OWL.Interp.sat]
    rintro y z ⟨w, hyw, hwz⟩
    simp [OWL.Interp.chain] at hwz
    subst hwz
    rw [← hrel] at hyw ⊢
    exact hI.2.1 a ha y w hyw
  · simp only [OWL.Interp.sat, OWL.Interp.prop, toOWLInterp]
    rintro y z w ⟨n₁, h₁, hyz⟩ ⟨n₂, h₂, hzw⟩
    rw [hrn h₁] at hyz; rw [hrn h₂] at hzw
    exact ⟨n, rfl, hI.2.2 n hn y z w hyz hzw⟩

end Converse

variable {cn rn}

/-- **Subsumption is preserved and reflected by the OWL translation.** -/
theorem owl_entailsSub_iff (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (O : TBox) (a b : Nat) :
    OWL.EntailsSub (O.toOWL cn rn) (cn a) (cn b) ↔ EntailsSub O (.atom a) (.atom b) := by
  constructor
  · intro h D I hI x hx
    have hm := toOWLInterp_model hcn hrn I x hI
    have := @h OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hx⟩
    obtain ⟨b', hb', hxb⟩ := this
    rw [hcn hb'] at hxb
    exact hxb
  · intro h Dm Domain _ J hJ x hx
    have := h Domain (ofOWL (cn := cn) (rn := rn) J) (ofOWL_models J hJ) x hx
    exact this

/-- **Unsatisfiability is preserved and reflected.** -/
theorem owl_unsat_iff (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (O : TBox) (a : Nat) :
    OWL.Unsatisfiable (O.toOWL cn rn) (cn a) ↔ EntailsSub O (.atom a) .bottom := by
  constructor
  · intro h D I hI x hx
    have hm := toOWLInterp_model hcn hrn I x hI
    exact @h OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hx⟩
  · intro h Dm Domain _ J hJ x hx
    exact h Domain (ofOWL (cn := cn) (rn := rn) J) (ofOWL_models J hJ) x hx

/-- **Consistency is preserved and reflected.** -/
theorem owl_inconsistent_iff (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (O : TBox) : OWL.Inconsistent (O.toOWL cn rn) ↔ ¬ Consistent O := by
  constructor
  · rintro h ⟨D, ⟨x⟩, I, hI⟩
    exact @h OWL.DatatypeMap.trivial D ⟨x⟩ _ (toOWLInterp_model hcn hrn I x hI)
  · intro h Dm Domain hne J hJ
    exact h ⟨Domain, hne, ofOWL (cn := cn) (rn := rn) J, ofOWL_models J hJ⟩

/-- **Classification exactness against OWL semantics.**  For every SHI TBox
(given as source GCIs, role inclusions and transitive roles) and every list
of query classes, every answer of the KP-set classification is exact with
respect to OWL 2 direct-semantics entailment of the translated ontology. -/
theorem owl_bridge_classification_exact (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (O : TBox) (Q : List Nat) {a : Nat} (ha : a ∈ Q)
    {u : Bool} {subs : Nat → Prop}
    (h : SubjectAnswer (.anc .equal) (absorb O) (classCl O Q) Q a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn) (cn a) (cn b)) := by
  obtain ⟨h1, h2⟩ := bridge_classification_exact O Q ha h
  refine ⟨h1.trans (owl_unsat_iff hcn hrn O a).symm, fun hu b hb => ?_⟩
  rw [h2 hu b hb, owl_entailsSub_iff hcn hrn]

/-- **Consistency decision against OWL semantics.** -/
theorem owl_consistency_exact (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (O : TBox) :
    Closes (.anc .equal) (absorb O) (closure (absorb O) []) (Graph.init {⟨.top, false⟩}) ↔
      OWL.Inconsistent (O.toOWL cn rn) :=
  (ontology_consistency_exact O).trans (owl_inconsistent_iff hcn hrn O).symm

end ContextCalculus.KoncludeHT
