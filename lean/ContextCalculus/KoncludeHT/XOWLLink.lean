import ContextCalculus.KoncludeHT.XSoundness
import ContextCalculus.KoncludeHT.OWLLink

/-!
# The full object language against the OWL 2 direct semantics

Translation of `XC` concepts, TBoxes (GCIs, role inclusions, transitivity,
role chains) and ABoxes (class, role and different-individuals assertions)
into `OWL.Ontology`, and the soundness of every positive answer w.r.t. OWL
entailment: `owl_x_unsat`, `owl_x_subsumption`, `owl_x_inconsistent`.
-/

namespace ContextCalculus.KoncludeHT

open ContextCalculus.OWL (IRI)

variable (cn rn inm : Nat → IRI)

def XC.toOWL : XC → OWL.ClassExpr
  | .top => .thing
  | .bottom => .nothing
  | .atom a => .cls (cn a)
  | .nom i => .oneOf [.named (inm i)]
  | .not c => .not c.toOWL
  | .and c d => .and [c.toOWL, d.toOWL]
  | .or c d => .or [c.toOWL, d.toOWL]
  | .some r c => .some (r.toOWL rn) c.toOWL
  | .all r c => .all (r.toOWL rn) c.toOWL
  | .atLeast n r c => .min n (r.toOWL rn) c.toOWL
  | .atMost n r c => .max n (r.toOWL rn) c.toOWL
  | .self r => .hasSelf (r.toOWL rn)
  | .allw w c => w.foldr (fun r e => .all (r.toOWL rn) e) c.toOWL

def XTBox.toOWL (O : XTBox) (A : XABox) : OWL.Ontology where
  axioms :=
    O.gcis.map (fun g => .subClassOf (g.lhs.toOWL cn rn inm) (g.rhs.toOWL cn rn inm)) ++
    O.rias.map (fun a => .subObjectPropertyOf [a.sub.toOWL rn] (a.sup.toOWL rn)) ++
    O.trans.map (fun n => .transitive (.named (rn n))) ++
    O.chains.map (fun ch => .subObjectPropertyOf (ch.word.map (Role.toOWL rn)) (ch.sup.toOWL rn)) ++
    A.types.map (fun p => .classAssertion (p.2.toOWL cn rn inm) (.named (inm p.1))) ++
    A.roles.map (fun p => .objectPropertyAssertion (p.1.toOWL rn) (.named (inm p.2.1))
      (.named (inm p.2.2))) ++
    A.diff.map (fun p => .differentIndividuals [.named (inm p.1), .named (inm p.2)])

variable {cn rn inm}
variable {Dm : OWL.DatatypeMap} {Domain : Type} (J : OWL.Interp Dm Domain)

def xofOWL : XInterp Domain where
  atom a := J.cls (cn a)
  role n := J.role (rn n)
  ind i := J.ind (.named (inm i))

theorem xofOWL_rel (r : Role) (x y : Domain) :
    (xofOWL (cn := cn) (rn := rn) (inm := inm) J).rel r x y ↔ J.prop (r.toOWL rn) x y := by
  rcases r with ⟨n, b⟩
  cases b <;> simp [XInterp.rel, XInterp.toInterp, Interp.rel, xofOWL, Role.toOWL,
    OWL.Interp.prop]

theorem xofOWL_word (w : List Role) (x y : Domain) :
    (xofOWL (cn := cn) (rn := rn) (inm := inm) J).wordRel w x y ↔
      J.chain (w.map (Role.toOWL rn)) x y := by
  induction w generalizing x with
  | nil => simp [XInterp.wordRel, OWL.Interp.chain]
  | cons r w ih => simp [XInterp.wordRel, OWL.Interp.chain, xofOWL_rel, ih]

theorem xofOWL_sat (c : XC) (x : Domain) :
    (xofOWL (cn := cn) (rn := rn) (inm := inm) J).sat c x ↔ J.ext (c.toOWL cn rn inm) x := by
  induction c generalizing x with
  | top => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext]
  | bottom => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext]
  | atom a => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, xofOWL]
  | nom i => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, xofOWL]
  | not c ih => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, ih]
  | and c d ihc ihd => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, ihc, ihd]
  | or c d ihc ihd => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, ihc, ihd]
  | some r c ih => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, ih, xofOWL_rel]
  | all r c ih => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, ih, xofOWL_rel]
  | atLeast n r c ih =>
      simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, OWL.AtLeast, ih, xofOWL_rel]
  | atMost n r c ih =>
      simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, OWL.AtMost, ih, xofOWL_rel]
  | self r => simp [XInterp.sat, XC.toOWL, OWL.Interp.ext, xofOWL_rel]
  | allw w c ih =>
      simp only [XInterp.sat, XC.toOWL]
      induction w generalizing x with
      | nil => simp [XInterp.wordRel, ih]
      | cons r w ihw =>
          simp only [XInterp.wordRel, List.foldr_cons, OWL.Interp.ext, xofOWL_rel]
          constructor
          · intro h y hy
            exact (ihw y).1 fun z hz => h z ⟨y, hy, hz⟩
          · rintro h z ⟨y, hy, hz⟩
            exact (ihw y).2 (h y hy) z hz

theorem xofOWL_models {O : XTBox} {A : XABox} (h : OWL.Model (O.toOWL cn rn inm A) J) :
    (xofOWL (cn := cn) (rn := rn) (inm := inm) J).modelsTBox O ∧
      (xofOWL (cn := cn) (rn := rn) (inm := inm) J).modelsABox A := by
  have mem : ∀ ax, ax ∈ (O.toOWL cn rn inm A).axioms → J.sat (O.toOWL cn rn inm A).namedIndividuals ax :=
    fun ax hax => h ax hax
  simp only [XTBox.toOWL, List.mem_append, List.mem_map] at mem
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg x hx
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩))))))
    simp only [OWL.Interp.sat] at this
    rw [xofOWL_sat] at hx ⊢; exact this x hx
  · intro a ha x y hxy
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))))))
    simp only [OWL.Interp.sat] at this
    rw [xofOWL_rel] at hxy ⊢
    exact this x y ⟨y, hxy, by simp [OWL.Interp.chain]⟩
  · intro n hn x y z h1 h2
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨n, hn, rfl⟩)))))
    simp only [OWL.Interp.sat, OWL.Interp.prop] at this
    exact this x y z h1 h2
  · intro ch hch x y hxy
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨ch, hch, rfl⟩))))
    simp only [OWL.Interp.sat] at this
    rw [xofOWL_word] at hxy; rw [xofOWL_rel]
    exact this x y hxy
  · intro p hp
    have := mem _ (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
    simp only [OWL.Interp.sat] at this
    rw [xofOWL_sat]; exact this
  · intro p hp
    have := mem _ (Or.inl (Or.inr ⟨p, hp, rfl⟩))
    simp only [OWL.Interp.sat] at this
    rw [xofOWL_rel]; exact this
  · intro p hp
    have := mem _ (Or.inr ⟨p, hp, rfl⟩)
    simp [OWL.Interp.sat] at this
    exact this

variable {T : XTerm} {O : XTBox} {A : XABox} {root : Nat}

/-- **Published unsatisfiable classes are OWL-unsatisfiable.** -/
theorem owl_x_unsat (hT : XSound T O) (hfr : A.Fresh root) {a : Nat}
    (h : XCloses T (XGraph.initA A root {⟨.atom a, false⟩})) :
    OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a) := by
  intro Dm Domain _ J hJ x hx
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  exact xunsat_of_closes hT hfr h ⟨Domain, _, h1, h2, x, by
    intro s hs; simp at hs; subst hs; simpa [XInterp.sat, xofOWL] using hx⟩

/-- **Published subsumptions are OWL-entailed.** -/
theorem owl_x_subsumption (hT : XSound T O) (hfr : A.Fresh root) {a b : Nat}
    (h : XCloses T (XGraph.initA A root {⟨.atom a, false⟩, ⟨.atom b, true⟩})) :
    OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) := by
  intro Dm Domain _ J hJ x hx
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  by_contra hb
  exact xunsat_of_closes hT hfr h ⟨Domain, _, h1, h2, x, by
    intro s hs; simp at hs
    rcases hs with rfl | rfl
    · simpa [XInterp.sat, xofOWL] using hx
    · simpa [XInterp.sat, xofOWL] using hb⟩

/-- **Published inconsistency is OWL inconsistency.** -/
theorem owl_x_inconsistent (hT : XSound T O) (hfr : A.Fresh root)
    (h : XCloses T (XGraph.initA A root ∅)) : OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro Dm Domain hne J hJ
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  obtain ⟨x⟩ := hne
  exact xunsat_of_closes hT hfr h ⟨Domain, _, h1, h2, x, by simp⟩

end ContextCalculus.KoncludeHT
